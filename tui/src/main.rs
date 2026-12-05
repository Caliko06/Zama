// zama-tui: live terminal for the Zama pequalnp race pipeline. std only, zero crates.
// 1:1 visual and architectural parity with Shipping's Rust TUI:
// 90ms diff-rendered frame loop, zero blocking I/O on the render thread,
// live Mini + Air streaming `ps` process-tree walking, dual `top` panels,
// `./scoreboard --last 60m`, `./gaprace --last 60m`, staged HARD counter, and human event log.
// Keys: q quit · a start (the only way Zama starts) · k stop · s sleep/wake (runs/SLEEPING) · v show/hide noise · c calm.
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{mpsc, Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const PROBE: &str = "vm_stat; echo @@S; sysctl -n hw.ncpu hw.memsize vm.loadavg vm.swapusage; echo @@P; ps -Awwxo pid=,ppid=,pcpu=,rss=,etime=,command=";

// ---------- terminal (FFI to libSystem) ----------
#[repr(C)]
#[derive(Clone, Copy)]
struct Termios { iflag: u64, oflag: u64, cflag: u64, lflag: u64, cc: [u8; 20], ispeed: u64, ospeed: u64 }
#[repr(C)]
struct Winsize { row: u16, col: u16, x: u16, y: u16 }
extern "C" {
    fn tcgetattr(fd: i32, t: *mut Termios) -> i32;
    fn tcsetattr(fd: i32, act: i32, t: *const Termios) -> i32;
    fn ioctl(fd: i32, req: u64, ...) -> i32;
    fn kill(pid: i32, sig: i32) -> i32;
}
// ON = the supervisor `zama watch` holds runs/.supervisor.lock with a live pid.
fn supervisor_pid(runs: &Path) -> Option<i32> {
    let pid = std::fs::read_to_string(runs.join(".supervisor.lock")).ok()?.trim().parse::<i32>().ok()?;
    if pid > 0 && unsafe { kill(pid, 0) } == 0 { Some(pid) } else { None }
}
// a / k run `zama on` / `zama stop`; stdin stays the TUI's terminal, which `zama on` requires.
fn zama_cmd(arg: &str) {
    let py = std::env::var("ZAMA_PY").unwrap_or_else(|_| "python3".into());
    let root = std::env::var("ZAMA_ROOT").unwrap_or_else(|_| ".".into());
    let _ = Command::new(py).arg(format!("{root}/zama")).arg(arg).stdout(Stdio::null()).stderr(Stdio::null()).spawn();
}
fn term_size() -> (usize, usize) {
    let env = |k: &str| std::env::var(k).ok().and_then(|v| v.parse::<usize>().ok());
    let mut w = Winsize { row: 0, col: 0, x: 0, y: 0 };
    unsafe { ioctl(1, 0x40087468, &mut w as *mut Winsize) };
    (
        if w.col > 0 { w.col as usize } else { env("COLUMNS").unwrap_or(160) },
        if w.row > 0 { w.row as usize } else { env("LINES").unwrap_or(48) },
    )
}

// ---------- palette: black screen, grey structure, white data, one red accent, green only for a shipped PR ----------
const RST: &str = "\x1b[0m";
const BLD: &str = "\x1b[1m";
const W: &str = "\x1b[38;5;253m";
const G: &str = "\x1b[38;5;245m";
const D: &str = "\x1b[38;5;239m";
const R: &str = "\x1b[38;5;160m";
const RB: &str = "\x1b[38;5;196m";
const OK: &str = "\x1b[38;5;42m";
const AM: &str = "\x1b[38;5;214m";
const SPIN: [char; 10] = ['⠋', '⠙', '⠹', '⠸', '⠼', '⠴', '⠦', '⠧', '⠇', '⠏'];

// ---------- config loaded from env / .env ----------
struct Cfg {
    runs: PathBuf,
    air: String,
    key: String,
    handle: String,
}

fn load_env_file(p: &Path) -> HashMap<String, String> {
    let mut m = HashMap::new();
    let Ok(s) = std::fs::read_to_string(p) else { return m };
    for l in s.lines() {
        let l = l.trim();
        if l.is_empty() || l.starts_with('#') { continue }
        if let Some((k, v)) = l.split_once('=') {
            m.insert(k.trim().to_string(), v.trim().trim_matches('"').trim_matches('\'').to_string());
        }
    }
    m
}

fn load_cfg() -> Cfg {
    let root = std::env::var("ZAMA_ROOT")
        .map(PathBuf::from)
        .ok()
        .or_else(|| {
            std::env::current_exe().ok().and_then(|p| p.parent()?.parent().map(|x| x.to_path_buf()))
        })
        .unwrap_or_else(|| PathBuf::from("."));
    let runs = root.join("runs");
    let envf = load_env_file(&root.join(".env"));
    let get = |k: &str| std::env::var(k).ok().filter(|v| !v.is_empty()).or_else(|| envf.get(k).cloned()).unwrap_or_default();
    let home = std::env::var("HOME").unwrap_or_default();
    let fleet = get("ZAMA_FLEET");
    let air = fleet
        .split(',')
        .map(str::trim)
        .find(|t| !t.is_empty() && !t.starts_with("local"))
        .map(|t| t.split(':').next().unwrap_or("").to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_default(); // no remote node configured -> TUI skips the Air probe
    let mut key = get("ZAMA_SSH_KEY");
    if key.is_empty() { key = format!("{home}/.ssh/id_air"); }
    if key.starts_with("~/") { key = format!("{home}/{}", &key[2..]); }
    let handle = {
        let h = get("PNP_HANDLE");
        if h.is_empty() { "Caliko06".into() } else { h }
    };
    Cfg { runs, air, key, handle }
}

// ---------- host telemetry ----------
#[derive(Clone, Default)]
struct Proc { pid: u32, ppid: u32, cpu: f64, rss_kb: u64, et: u64, cmd: String }
#[derive(Clone, Default)]
struct Host {
    ok: bool,
    at: Option<Instant>,
    ncpu: f64,
    mem: u64,
    used: u64,
    compr: u64,
    swap_mb: f64,
    load: String,
    cpu: f64,
    procs: Vec<Proc>,
    hist: VecDeque<f64>,
}

fn etime(s: &str) -> u64 {
    let (d, rest) = match s.split_once('-') { Some((d, r)) => (d.parse().unwrap_or(0), r), None => (0u64, s) };
    let mut v: Vec<u64> = rest.split(':').map(|x| x.parse().unwrap_or(0)).collect();
    while v.len() < 3 { v.insert(0, 0) }
    d * 86400 + v[0] * 3600 + v[1] * 60 + v[2]
}

fn parse_block(b: &str, h: &mut Host) {
    let cut = |s: &str, m: &str| -> (String, String) {
        let pat = format!("\n{m}\n");
        match s.find(&pat) { Some(i) => (s[..i].to_string(), s[i + pat.len()..].to_string()), None => (s.to_string(), String::new()) }
    };
    let b = format!("\n{b}");
    let (vm, rest) = cut(&b, "@@S");
    let (sy, rest) = cut(&rest, "@@P");
    let (ps, _rest) = cut(&format!("\n{rest}"), "@@L");
    let mut page = 16384u64;
    let mut kv: HashMap<&str, u64> = HashMap::new();
    for l in vm.lines() {
        if let Some(i) = l.find("page size of ") { page = l[i + 13..].split(' ').next().unwrap_or("16384").parse().unwrap_or(16384) }
        if let Some((k, v)) = l.split_once(':') { kv.insert(k.trim().trim_matches('"'), v.trim().trim_end_matches('.').parse().unwrap_or(0)); }
    }
    let g = |k: &str| kv.get(k).copied().unwrap_or(0);
    h.compr = g("Pages occupied by compressor") * page;
    h.used = (g("Anonymous pages").saturating_sub(g("Pages purgeable")) + g("Pages wired down")) * page + h.compr;
    let sl: Vec<&str> = sy.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
    if sl.len() >= 4 {
        h.ncpu = sl[0].parse().unwrap_or(1.0);
        h.mem = sl[1].parse().unwrap_or(0);
        h.load = sl[2].trim_matches(|c| c == '{' || c == '}').split_whitespace().next().unwrap_or("").to_string();
        h.swap_mb = sl[3].split_whitespace().nth(5).map(|x| x.trim_end_matches('M').parse().unwrap_or(0.0)).unwrap_or(0.0);
    }
    h.procs.clear();
    for l in ps.lines() {
        let mut it = l.split_whitespace();
        let (Some(pid), Some(pp), Some(c), Some(r), Some(e)) = (it.next(), it.next(), it.next(), it.next(), it.next()) else { continue };
        let cmd: String = it.collect::<Vec<_>>().join(" ");
        if cmd.contains("@@END") { continue }
        h.procs.push(Proc { pid: pid.parse().unwrap_or(0), ppid: pp.parse().unwrap_or(0), cpu: c.parse().unwrap_or(0.0), rss_kb: r.parse().unwrap_or(0), et: etime(e), cmd });
    }
    h.cpu = (h.procs.iter().map(|p| p.cpu).sum::<f64>() / h.ncpu.max(1.0)).min(100.0);
    h.hist.push_back(h.cpu);
    while h.hist.len() > 120 { h.hist.pop_front(); }
    h.ok = true;
    h.at = Some(Instant::now());
}

fn watch(argv: Vec<String>, slot: Arc<Mutex<Host>>) {
    thread::spawn(move || loop {
        if let Ok(mut ch) = Command::new(&argv[0]).args(&argv[1..]).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn() {
            let mut buf = String::new();
            for l in BufReader::new(ch.stdout.take().unwrap()).lines() {
                let Ok(l) = l else { break };
                if l == "@@END" {
                    let mut h = slot.lock().unwrap();
                    parse_block(&buf, &mut h);
                    buf.clear();
                } else {
                    buf.push_str(&l);
                    buf.push('\n');
                }
            }
            let _ = ch.wait();
        }
        slot.lock().unwrap().ok = false;
        thread::sleep(Duration::from_secs(5));
    });
}

// ---------- what a process is doing, and for which unit ----------
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Role { Gen = 0, Check = 2, Submit = 3 }

fn unit_in(s: &str) -> Option<String> {
    let b = s.as_bytes();
    for i in 0..b.len().saturating_sub(4) {
        if !(b[i] == b'L' || b[i] == b'V') || !(b[i + 1] == b'-' || b[i + 1] == b'_') { continue }
        if i > 0 && b[i - 1].is_ascii_alphanumeric() { continue }
        let mut j = i + 2;
        while j < b.len() && b[j].is_ascii_lowercase() { j += 1 }
        if j == i + 2 || j >= b.len() || !(b[j] == b'-' || b[j] == b'_') { continue }
        let mut k = j + 1;
        while k < b.len() && b[k].is_ascii_digit() { k += 1 }
        if k == j + 1 { continue }
        return Some(format!("L-{}-{}", &s[i + 2..j], &s[j + 1..k]));
    }
    None
}
fn num_after(s: &str, key: &str) -> Option<u64> {
    let i = s.find(key)? + key.len();
    s[i..].chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse().ok()
}
fn k_in(s: &str) -> Option<u64> { num_after(s, "__k").or_else(|| num_after(s, "k=")) }

// (role, is a solver worker)
fn role_of(cmd: &str) -> Option<(Role, bool)> {
    let first = cmd.split_whitespace().next().unwrap_or("");
    if first == "ssh" || first.ends_with("/ssh") { return None }
    if cmd.contains("pnp.sh submit") { return Some((Role::Submit, false)) }
    if cmd.contains("pnp.sh check") || (first.ends_with("/lake") && (cmd.contains(" build ") || cmd.contains(" env lean "))) {
        return Some((Role::Check, false));
    }
    if first.ends_with("/bin/lean") || first == "lean" {
        if cmd.contains("--run") { return Some((Role::Gen, true)) }
        if cmd.contains("/Outside/") || cmd.contains("/Zama/runs/") { return Some((Role::Check, false)) }
    }
    // Native Zama C/C++ solvers
    let base = first.rsplit('/').next().unwrap_or(first);
    if matches!(base, "cgp6" | "cgp6_fast" | "cgp7" | "foud6" | "foud6nb" | "foud6split" | "minc" | "minc6p" | "one_livel" | "six_livel" | "lowu_gen" | "v6front" | "ko")
        || cmd.contains("/sol/orc/")
    {
        return Some((Role::Gen, true));
    }
    let py = first.contains("ython") || first.ends_with("/python3") || first == "python3";
    if py && (cmd.contains("solve.py") || cmd.contains("zama_r_")) {
        return Some((Role::Gen, false));
    }
    None
}

#[derive(Clone)]
struct Act { unit: String, role: Role, et: u64, rss_kb: u64, cpu: f64, workers: usize, slot: String, k: Option<u64>, host: &'static str }

fn activity(h: &Host, host: &'static str) -> Vec<Act> {
    let idx: HashMap<u32, usize> = h.procs.iter().enumerate().map(|(i, p)| (p.pid, i)).collect();
    let mut by: HashMap<String, Act> = HashMap::new();
    let mut et_role: HashMap<(String, Role), u64> = HashMap::new();
    for p in &h.procs {
        let own = role_of(&p.cmd);
        let (mut role, mut unit, mut k) = (own.map(|r| r.0), unit_in(&p.cmd), k_in(&p.cmd));
        let mut cur = p.ppid;
        for _ in 0..8 {
            if (role.is_some() && unit.is_some()) || cur <= 1 { break }
            let Some(&i) = idx.get(&cur) else { break };
            let q = &h.procs[i];
            if role.is_none() { role = role_of(&q.cmd).map(|r| r.0) }
            if unit.is_none() { unit = unit_in(&q.cmd) }
            if k.is_none() { k = k_in(&q.cmd) }
            cur = q.ppid;
        }
        let Some(role) = role else { continue };
        let unit = unit.unwrap_or_default();
        let a = by.entry(unit.clone()).or_insert(Act { unit: unit.clone(), role, et: 0, rss_kb: 0, cpu: 0.0, workers: 0, slot: String::new(), k: None, host });
        a.role = a.role.max(role);
        a.rss_kb += p.rss_kb;
        a.cpu += p.cpu;
        if own.map(|o| o.1).unwrap_or(false) { a.workers += 1 }
        if a.k.is_none() { a.k = k }
        if let Some(i) = p.cmd.find("/pnp-slots/") { a.slot = p.cmd[i + 11..].split('/').next().unwrap_or("").to_string() }
        if let Some(i) = p.cmd.find("/pnp-cal") { a.slot = format!("cal{}", p.cmd[i + 8..].split('/').next().unwrap_or("")) }
        if let Some((r, _)) = own {
            let e = et_role.entry((unit, r)).or_insert(0);
            *e = (*e).max(p.et);
        }
    }
    by.into_values().map(|mut a| { a.et = et_role.get(&(a.unit.clone(), a.role)).copied().unwrap_or(0); a }).collect()
}

// ---------- Zama JSONL event tailer (zero-crate parser) ----------
#[derive(Clone)]
struct Ev {
    at: i64,
    hms: String,
    src: String,
    unit: String,
    solver: String,
    kind: String,
    elapsed_s: u64,
    detail: String,
    born: Option<Instant>,
}

fn json_str(line: &str, key: &str) -> String {
    let pat = format!("\"{key}\": \"");
    let pat2 = format!("\"{key}\":\"");
    let start = match line.find(&pat) {
        Some(i) => i + pat.len(),
        None => match line.find(&pat2) { Some(i) => i + pat2.len(), None => return String::new() },
    };
    let mut out = String::new();
    let mut esc = false;
    for ch in line[start..].chars() {
        if esc {
            match ch {
                'n' => out.push(' '),
                't' => out.push(' '),
                '"' => out.push('"'),
                '\\' => out.push('\\'),
                _ => out.push(ch),
            }
            esc = false;
        } else if ch == '\\' {
            esc = true;
        } else if ch == '"' {
            break;
        } else {
            out.push(ch);
        }
    }
    out
}

fn json_num(line: &str, key: &str) -> f64 {
    let pat = format!("\"{key}\":");
    let Some(i) = line.find(&pat) else { return 0.0 };
    let rest = line[i + pat.len()..].trim_start();
    let num: String = rest.chars().take_while(|c| c.is_ascii_digit() || *c == '.' || *c == '-').collect();
    num.parse().unwrap_or(0.0)
}

fn parse_zama_ev(line: &str, tz: i64, born: Option<Instant>) -> Option<Ev> {
    if !line.trim_start().starts_with('{') { return None }
    let ep = json_num(line, "epoch") as i64;
    if ep <= 0 { return None }
    let at = ep + tz;
    let hms = {
        let t = json_str(line, "ts");
        if t.len() >= 8 { t[..8].to_string() } else {
            let loc = at.rem_euclid(86400);
            format!("{:02}:{:02}:{:02}", loc / 3600, loc / 60 % 60, loc % 60)
        }
    };
    let worker = json_str(line, "worker");
    let src = if worker.contains("100") || worker.contains("air") {
        "air".to_string()
    } else if worker.is_empty() {
        "zama".to_string()
    } else {
        worker.split('@').next().unwrap_or("zama").to_string()
    };
    let unit = json_str(line, "unit_id");
    let solver = json_str(line, "solver");
    let phase = json_str(line, "phase");
    let status = json_str(line, "status");
    let elapsed_s = json_num(line, "elapsed_s").round().max(0.0) as u64;
    let detail = json_str(line, "detail");

    let kind = match (phase.as_str(), status.as_str()) {
        (_, "submitted") => "SUBMITTED",
        (_, "staged") => "STAGED",
        (_, "pr_exists") => "NOT_SHIPPED",
        (_, "solver_fail") => "GEN_FAIL",
        (_, "lint_fail") => "LINT_FAIL",
        (_, "lean_fail") => "CHECK_FAIL",
        (_, "submit_fail") => "SHIP_FAIL",
        (_, "killed") => "KILLED",
        ("queue", "waiting") => "INBOX",
        ("check", "checking") => "CHECKING",
        ("submit", "submitting") => "SUBMITTING",
        ("gen", "running") => "RUNNING",
        (_, "verified") => "VERIFIED",
        _ => "OTHER",
    }.to_string();

    Some(Ev { at, hms, src, unit, solver, kind, elapsed_s, detail, born })
}

struct JsonTail { path: PathBuf, off: u64, part: String, tz: i64 }
impl JsonTail {
    fn new(p: PathBuf, back: u64, tz: i64) -> Self {
        let len = std::fs::metadata(&p).map(|m| m.len()).unwrap_or(0);
        Self { path: p, off: len.saturating_sub(back), part: String::new(), tz }
    }
    fn read(&mut self, born: Option<Instant>) -> Vec<Ev> {
        let Ok(mut f) = File::open(&self.path) else { return vec![] };
        let len = f.metadata().map(|m| m.len()).unwrap_or(0);
        if len < self.off { self.off = 0 }
        if len == self.off { return vec![] }
        let _ = f.seek(SeekFrom::Start(self.off));
        let mut b = Vec::new();
        let _ = f.read_to_end(&mut b);
        self.off += b.len() as u64;
        self.part.push_str(&String::from_utf8_lossy(&b));
        let mut lines: Vec<String> = self.part.split('\n').map(String::from).collect();
        self.part = lines.pop().unwrap_or_default();
        lines.iter().filter_map(|l| parse_zama_ev(l, self.tz, born)).collect()
    }
}

fn machine(author: &str) -> &'static str {
    match author { "Angel_Damian" => "mini", "Miranda" => "air", "Caliko06" => "pod", _ => "other" }
}

fn reason(d: &str) -> String {
    let l = d.to_lowercase();
    let r = if l.contains("pr_open") || l.contains("pr already exists") || l.contains("waits for review") { "rival PR already open" }
        else if l.contains("already proved") || l.contains("already exists on main") { "already proved on main" }
        else if l.contains("no value chosen") { "missing value k" }
        else if l.contains("paused") || l.contains("no unit right now") { "desk paused" }
        else if l.contains("not_open") || l.contains("no longer open") { "unit closed" }
        else if l.contains("not handed out to you") || l.contains("someone else") { "held by someone else" }
        else if l.contains("timeout") || l.contains("rc=124") { "timed out" }
        else if l.contains("oom") || l.contains("137") { "out of memory" }
        else if l.contains("terminated") && l.contains("git fetch") { "git fetch killed" }
        else if l.contains("stop notice") { "GitHub stop notice unreadable" }
        else { "" };
    if !r.is_empty() { return r.to_string() }
    let mut s = d.trim().replace(" | ", " ").replace('|', " ");
    if let Ok(h) = std::env::var("HOME") { if !h.is_empty() { s = s.replace(&format!("{h}/"), "~/"); } }
    s.split_whitespace().collect::<Vec<_>>().join(" ").chars().take(72).collect()
}

fn dur(s: u64) -> String {
    if s < 60 { format!("{s}s") }
    else if s < 3600 { format!("{}m{:02}s", s / 60, s % 60) }
    else { format!("{}h{:02}m", s / 3600, s % 3600 / 60) }
}

fn human(e: &Ev) -> Option<(&'static str, &'static str, String)> {
    let d = &e.detail;
    Some(match e.kind.as_str() {
        "SUBMITTED" => {
            let pr = d.split_whitespace().find(|w| w.starts_with('#')).unwrap_or("");
            (OK, "✓", format!("PR {pr} opened · {} · {}", e.solver, dur(e.elapsed_s)))
        }
        "STAGED" => (AM, "◆", format!("HARD staged locally ({}) · {}", e.solver, d)),
        "INBOX" => (W, "›", format!("proof found ({}) {}", e.solver, d)),
        "VERIFIED" => (W, "›", format!("verified ({}) · {}", e.solver, reason(d))),
        "NOT_SHIPPED" => (R, "✗", format!("lost: {}", reason(d))),
        "SHIP_FAIL" => (R, "✗", format!("submit failed: {}", reason(d))),
        "LINT_FAIL" => (R, "✗", format!("lint failed: {}", reason(d))),
        "CHECK_FAIL" => (R, "✗", format!("check failed: {}", reason(d))),
        "KILLED" => (AM, "!", format!("guard killed: {}", reason(d))),
        "GH_PR" => {
            let mut it = d.split_whitespace();
            (OK, "✓", format!("PR {} opened on {}", it.next().unwrap_or(""), it.next().unwrap_or("?")))
        }
        _ => return None,
    })
}

fn noise(e: &Ev) -> bool {
    matches!(e.kind.as_str(), "GEN_FAIL" | "RUNNING" | "CHECKING" | "SUBMITTING" | "OTHER") || human(e).is_none()
}

// ---------- rendering helpers (1:1 Shipping) ----------
fn vis(s: &str) -> usize {
    let (mut n, mut esc) = (0, false);
    for ch in s.chars() {
        if esc { if ch.is_ascii_alphabetic() { esc = false } }
        else if ch == '\x1b' { esc = true }
        else { n += 1 }
    }
    n
}
fn fit(s: &str, w: usize) -> String {
    let (mut out, mut n, mut esc) = (String::new(), 0usize, false);
    for ch in s.chars() {
        if esc { out.push(ch); if ch.is_ascii_alphabetic() { esc = false } continue }
        if ch == '\x1b' { esc = true; out.push(ch); continue }
        if n >= w { continue }
        out.push(ch); n += 1;
    }
    out.push_str(RST);
    out
}
fn pad(s: &str, w: usize) -> String { let f = fit(s, w); let n = vis(&f); f + &" ".repeat(w.saturating_sub(n)) }
fn heat(f: f64) -> &'static str { if f > 0.9 { R } else if f > 0.7 { AM } else { W } }
fn spark(v: &VecDeque<f64>, max: f64, w: usize) -> String {
    const B: [char; 8] = ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];
    let take: Vec<f64> = v.iter().rev().take(w).rev().copied().collect();
    let mut s = " ".repeat(w.saturating_sub(take.len()));
    for x in take { let f = (x / max).clamp(0.0, 1.0); s.push_str(heat(f)); s.push(B[((f * 7.0).round()) as usize]); }
    s + RST
}
fn bins_spark(v: &[f64]) -> String {
    let mx = v.iter().cloned().fold(1.0, f64::max);
    v.iter().map(|x| if *x == 0.0 { format!("{D}▁") } else { format!("{OK}{}", ['▂', '▃', '▄', '▅', '▆', '▇', '█'][((x / mx * 6.0).round()) as usize]) }).collect::<String>() + RST
}
fn bar(f: f64, w: usize) -> String {
    let n = ((w as f64) * f.clamp(0.0, 1.0)).round() as usize;
    format!("{}{}{D}{}{RST}", heat(f), "█".repeat(n), "░".repeat(w.saturating_sub(n)))
}
fn gb(b: u64) -> f64 { b as f64 / 1073741824.0 }
fn pctl(mut v: Vec<u64>, p: f64) -> Option<u64> {
    if v.is_empty() { return None }
    v.sort();
    Some(v[((v.len() as f64 - 1.0) * p).round() as usize])
}
fn rule(title: &str, cmd: &str, w: usize) -> String {
    let head = format!("{D}──{RST} {R}{title}{G}:~#{RST} {W}{cmd}{RST} ");
    let n = vis(&head);
    format!("{head}{D}{}{RST}", "─".repeat(w.saturating_sub(n)))
}
fn proc_name(cmd: &str) -> String {
    let first = cmd.split_whitespace().next().unwrap_or("");
    let base = first.rsplit('/').next().unwrap_or(first);
    if base.starts_with("Python") || base.starts_with("python") { return "python".into() }
    if first.contains("/sol/orc/") { return "oracle".into() }
    if base.starts_with("Google") || first.contains("Chrome") { return "chrome".into() }
    base.chars().take(14).collect()
}
fn decrypt(s: &str, p: f64, seed: u64) -> String {
    const GL: &[u8] = b"01<>/\\|#%&*+=?";
    let n = s.chars().count();
    let cut = (n as f64 * p) as usize;
    s.chars().enumerate().map(|(i, c)| {
        if i < cut || c == ' ' { c } else { GL[((seed.wrapping_mul(31).wrapping_add(i as u64 * 7919)) % GL.len() as u64) as usize] as char }
    }).collect()
}

fn host_panel(name: &str, h: &Host, w: usize) -> Vec<String> {
    let mut o = Vec::new();
    let stale = h.at.map(|a| a.elapsed().as_secs()).unwrap_or(999);
    if h.at.is_none() { return vec![format!(" {W}{BLD}{name}{RST}  {G}connecting…{RST}")] }
    let state = if !h.ok { format!("{RB}● offline{RST}") } else if stale > 8 { format!("{AM}● {stale}s stale{RST}") } else { format!("{OK}●{RST} {G}live{RST}") };
    let memf = if h.mem > 0 { h.used as f64 / h.mem as f64 } else { 0.0 };
    let mem_sfx = format!(" {W}{BLD}{:.1}{RST}{G}/{:.0}G{RST}", gb(h.used), gb(h.mem));
    let extra = format!("{G}compr {:.1}  swap {:.1}G{RST}", gb(h.compr), h.swap_mb / 1024.0);
    let wide = w >= 90;
    let sw = w.saturating_sub(7 + vis(&mem_sfx) + if wide { 2 + vis(&extra) } else { 0 }).clamp(8, 60);
    o.push(format!(" {W}{BLD}{name:<5}{RST}{state}   {G}load{RST} {W}{}{RST}  {G}{} cores{RST}{}", h.load, h.ncpu, if wide { String::new() } else { format!("  {extra}") }));
    o.push(format!(" {G}cpu  {RST}{} {W}{BLD}{:>3.0}%{RST}", spark(&h.hist, 100.0, sw), h.cpu));
    o.push(format!(" {G}mem  {RST}{}{mem_sfx}{}", bar(memf, sw), if wide { format!("  {extra}") } else { String::new() }));
    let mut grp: HashMap<String, (usize, u64, f64)> = HashMap::new();
    for p in &h.procs { let e = grp.entry(proc_name(&p.cmd)).or_insert((0, 0, 0.0)); e.0 += 1; e.1 += p.rss_kb; e.2 += p.cpu; }
    let mut g: Vec<(String, (usize, u64, f64))> = grp.into_iter().collect();
    g.sort_by(|a, b| (b.1 .2 + b.1 .1 as f64 / 1e5).partial_cmp(&(a.1 .2 + a.1 .1 as f64 / 1e5)).unwrap());
    let parts: Vec<String> = g.iter().take(6).map(|(n, (c, r, cpu))| {
        format!("{W}{n}{G}{}{RST} {:.1}G {G}{:.0}%{RST}", if *c > 1 { format!("×{c}") } else { String::new() }, *r as f64 / 1048576.0, cpu)
    }).collect();
    o.push(format!(" {G}top  {RST}{}", parts.join(&format!("{D} │ {RST}"))));
    o
}

fn count_staged(runs: &Path) -> usize {
    let dir = runs.join("staged");
    let Ok(rd) = std::fs::read_dir(&dir) else { return 0 };
    let mut n = 0usize;
    for ent in rd.flatten() {
        if let Ok(sub) = std::fs::read_dir(ent.path()) {
            for u in sub.flatten() {
                if u.path().join("meta.json").is_file() { n += 1; }
            }
        }
    }
    n
}

fn family_of(runs: &Path, unit: &str, solver: &str, k: Option<u64>, cache: &mut HashMap<String, String>) -> String {
    let kk = match k { Some(k) if k > 0 => format!(" k{k}"), _ => String::new() };
    if !solver.is_empty() {
        return format!("{}{kk}", solver.chars().take(10).collect::<String>());
    }
    let t = match cache.get(unit) {
        Some(t) => t.clone(),
        None => {
            let rp = runs.join(unit).join(format!("{unit}.row.json"));
            let found = File::open(&rp).ok().and_then(|mut f| {
                let mut b = vec![0u8; 1500];
                let n = f.read(&mut b).unwrap_or(0);
                let s = String::from_utf8_lossy(&b[..n]).to_string();
                s.find("\"title\": \"").map(|i| i + 10)
                    .or_else(|| s.find("\"title\":\"").map(|i| i + 9))
                    .map(|i| s[i..].split('"').next().unwrap_or("").to_string())
            }).unwrap_or_default();
            cache.insert(unit.to_string(), found.clone());
            found
        }
    };
    let name = if t.starts_with("Increasing seven-input") { "increasing".to_string() }
        else if t.starts_with("The six-input function") { "value6".to_string() }
        else if t.starts_with("The 7-input function") { "value7".to_string() }
        else if t.starts_with("Table 2") { "table2".to_string() }
        else if t.is_empty() { (if kk.is_empty() { "prove" } else { "value" }).to_string() }
        else { t.split(" with ").next().unwrap_or("").split(':').next().unwrap_or("").trim().chars().take(9).collect() };
    format!("{name}{kk}")
}

// ---------- pipeline board ----------
const STAGES: [&str; 5] = ["gen", "queue", "check", "submit", "pr"];
struct Row {
    unit: String,
    solver: String,
    k: Option<u64>,
    stage: usize,
    et: u64,
    host: &'static str,
    slot: String,
    mem_mb: u64,
    note: String,
    done: Option<(bool, String, i64)>,
    live: bool,
}

fn track(r: &Row, expect: f64, frame: u64) -> String {
    const SW: usize = 7;
    let mut s = String::new();
    for i in 0..STAGES.len() {
        let seg = |c: &str, n: usize, ch: &str| format!("{c}{}", ch.repeat(n));
        if let Some((ok, _, _)) = &r.done {
            if *ok { s += &seg(OK, SW, "━"); }
            else if i < r.stage { s += &seg(G, SW, "━"); }
            else if i == r.stage { s += &format!("{G}{}{RB}✗{D}{}", "━".repeat(2), "┄".repeat(SW - 3)); }
            else { s += &seg(D, SW, "┄"); }
        } else if i < r.stage { s += &seg(G, SW, "━"); }
        else if i == r.stage {
            let f = if expect > 0.0 { (r.et as f64 / expect).clamp(0.0, 0.92) } else { 0.5 };
            let n = ((SW - 1) as f64 * f).round() as usize;
            let head = if r.live { if frame % 6 < 3 { format!("{RB}●") } else { format!("{R}●") } } else { format!("{G}○") };
            s += &format!("{W}{}{head}{D}{}", "━".repeat(n), "┄".repeat(SW - 1 - n));
        } else { s += &seg(D, SW, "┄"); }
    }
    s + RST
}

fn main() {
    let cfg = load_cfg();
    let tz: i64 = Command::new("date").arg("+%z").output().ok().and_then(|o| {
        let s = String::from_utf8_lossy(&o.stdout).trim().to_string();
        let sign = if s.starts_with('-') { -1 } else { 1 };
        Some(sign * (s[1..3].parse::<i64>().ok()? * 3600 + s[3..5].parse::<i64>().ok()? * 60))
    }).unwrap_or(0);
    let once = std::env::args().any(|a| a == "--once" || a == "--snapshot");
    let mut calm = std::env::args().any(|a| a == "--calm") || std::env::var("ZAMA_CALM").is_ok();
    let mut verbose = false;

    let mini = Arc::new(Mutex::new(Host::default()));
    let air = Arc::new(Mutex::new(Host::default()));
    watch(vec!["/bin/sh".into(), "-c".into(), format!("while :; do {PROBE}; echo @@END; sleep 1; done")], mini.clone());
    if !cfg.air.is_empty() {
        watch(vec![
            "ssh".into(), "-o".into(), "BatchMode=yes".into(), "-o".into(), "ConnectTimeout=5".into(),
            "-o".into(), "ServerAliveInterval=10".into(), "-i".into(), cfg.key.clone(), cfg.air.clone(),
            format!("while :; do {PROBE}; echo @@END; sleep 2; done"),
        ], air.clone());
    }

    // desk status every 15s using curl (same as Shipping)
    let desk = Arc::new(Mutex::new(String::new()));
    {
        let d = desk.clone();
        thread::spawn(move || loop {
            let sh = "curl -s -m 15 https://pequalnp.com/desk/board | /usr/bin/python3 -c 'import json,sys\ntry: d=json.load(sys.stdin); print(d.get(\"issuing\") or \"open\", sum(g.get(\"offerable\") is True for g in d.get(\"gaps\",[])))\nexcept Exception: print(\"unreachable 0\")'";
            if let Ok(o) = Command::new("/bin/sh").arg("-c").arg(sh).output() {
                *d.lock().unwrap() = String::from_utf8_lossy(&o.stdout).to_string();
            }
            thread::sleep(Duration::from_secs(15));
        });
    }

    // last ACCEPTED (merged) PR of ours, every 60 s: "number mergedAt_epoch title" (OWNER 2026-12-03: side badge in the header)
    let mergedbox: Arc<Mutex<Option<(String, i64, String)>>> = Arc::new(Mutex::new(None));
    {
        let mb = mergedbox.clone();
        let handle = cfg.handle.clone();
        thread::spawn(move || loop {
            let q = format!(r#"query={{ search(query:"repo:open-goat/pequalnp-proofs is:pr is:merged author:{handle} sort:updated-desc", type:ISSUE, first:20){{ nodes{{ ... on PullRequest {{ number mergedAt title }} }} }} }}"#);
            let jq = r#".data.search.nodes[] | select(.mergedAt) | "\(.number) \(.mergedAt|fromdate) \(.title)""#;
            if let Ok(o) = Command::new("/opt/homebrew/bin/gh").args(["api", "graphql", "-f", &q, "--jq", jq]).stderr(Stdio::null()).output() {
                if o.status.success() {
                    let best = String::from_utf8_lossy(&o.stdout).lines().filter_map(|l| {
                        let mut it = l.splitn(3, ' ');
                        Some((format!("#{}", it.next()?), it.next()?.parse::<i64>().ok()?, it.next().unwrap_or("").to_string()))
                    }).max_by_key(|p| p.1);
                    if best.is_some() { *mb.lock().unwrap() = best; }
                }
            }
            thread::sleep(Duration::from_secs(60));
        });
    }

    // our PRs straight from GitHub every 15s
    let ghbox: Arc<Mutex<(String, bool)>> = Arc::new(Mutex::new((String::new(), false)));
    {
        let g = ghbox.clone();
        let handle = cfg.handle.clone();
        thread::spawn(move || loop {
            let q = format!(r#"query={{ search(query:"repo:open-goat/pequalnp-proofs is:pr author:{handle} sort:created-desc", type:ISSUE, first:100){{ nodes{{ ... on PullRequest {{ number createdAt state title commits(last:1){{nodes{{commit{{author{{name}}}}}}}} }} }} }} }}"#);
            let jq = r#".data.search.nodes[] | "\(.number) \(.createdAt|fromdate) \(.state) \(.commits.nodes[0].commit.author.name|gsub(" ";"_")) \(.title)""#;
            match Command::new("/opt/homebrew/bin/gh").args(["api", "graphql", "-f", &q, "--jq", jq]).stderr(Stdio::null()).output() {
                Ok(o) if o.status.success() => *g.lock().unwrap() = (String::from_utf8_lossy(&o.stdout).to_string(), true),
                _ => g.lock().unwrap().1 = false,
            }
            thread::sleep(Duration::from_secs(15));
        });
    }

    // rival first-PR timestamps from runs/claimed.txt (written by Zama's background claimed thread)
    let rivals: Arc<Mutex<HashMap<String, i64>>> = Arc::new(Mutex::new(HashMap::new()));
    {
        let r = rivals.clone();
        let claimed_path = cfg.runs.join("claimed.txt");
        thread::spawn(move || {
            let mut seen = None;
            loop {
                let mt = std::fs::metadata(&claimed_path).and_then(|m| m.modified()).ok();
                if mt != seen {
                    if let Ok(s) = std::fs::read_to_string(&claimed_path) {
                        let mut h: HashMap<String, i64> = HashMap::new();
                        for l in s.lines() {
                            let mut it = l.split_whitespace();
                            if let (Some(u), Some(t)) = (it.next(), it.next().and_then(|t| t.parse::<i64>().ok())) {
                                let e = h.entry(u.to_string()).or_insert(t);
                                if t < *e { *e = t }
                            }
                        }
                        *r.lock().unwrap() = h;
                        seen = mt;
                    }
                }
                thread::sleep(Duration::from_secs(3));
            }
        });
    }

    let mut tail = JsonTail::new(cfg.runs.join("events.jsonl"), 1 << 20, tz);
    let mut ev: Vec<Ev> = Vec::new();
    let (mut gh_seen, mut gh_first): (HashSet<String>, bool) = (HashSet::new(), true);
    let mut first = true;
    let mut nev = 0usize;
    let mut fam_cache: HashMap<String, String> = HashMap::new();

    let fd = 0;
    let mut old = Termios { iflag: 0, oflag: 0, cflag: 0, lflag: 0, cc: [0; 20], ispeed: 0, ospeed: 0 };
    let (tx, rx) = mpsc::channel::<u8>();
    if !once {
        unsafe { tcgetattr(fd, &mut old) };
        let mut raw = old;
        raw.lflag &= !(0x100 | 0x8 | 0x80); // ICANON | ECHO | ISIG
        unsafe { tcsetattr(fd, 0, &raw) };
        thread::spawn(move || {
            let mut b = [0u8; 1];
            while std::io::stdin().read(&mut b).map(|n| n > 0).unwrap_or(false) {
                if tx.send(b[0]).is_err() { break }
            }
        });
        print!("\x1b[?1049h\x1b[?25l\x1b[2J");
    } else {
        thread::sleep(Duration::from_secs(3));
    }

    let mut out = std::io::stdout().lock();
    let mut prev: Vec<String> = Vec::new();
    let mut prev_size = (0, 0);
    let mut frame: u64 = 0;
    let sleep_file = cfg.runs.join("SLEEPING");

    loop {
        frame += 1;
        let born = if first || calm { None } else { Some(Instant::now()) };
        for e in tail.read(born) { ev.push(e); }

        let now_loc = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs() as i64 + tz;
        let a = air.lock().unwrap().clone();
        let (ghs, gh_ok) = ghbox.lock().unwrap().clone();
        let mut gh: Vec<(String, i64, String, &'static str, String)> = ghs.lines().filter_map(|l| {
            let mut it = l.split_whitespace();
            Some((format!("#{}", it.next()?), it.next()?.parse::<i64>().ok()? + tz, it.next()?.to_string(), machine(it.next()?), it.next().unwrap_or("").to_string()))
        }).collect();
        let mut gh_nums: HashSet<String> = gh.iter().map(|p| p.0.clone()).collect();
        for e in &ev {
            if e.kind == "SUBMITTED" {
                if let Some(pr) = e.detail.split_whitespace().find(|w| w.starts_with('#')) {
                    if gh_nums.insert(pr.to_string()) {
                        let mach = if e.src == "air" { "air" } else { "mini" };
                        gh.push((pr.to_string(), e.at, "OPEN".into(), mach, e.unit.clone()));
                    }
                }
            }
        }
        gh.sort_by(|a, b| b.1.cmp(&a.1));
        if !gh.is_empty() {
            let gb = if gh_first || calm { None } else { Some(Instant::now()) };
            for (n, at, _, mach, unit) in &gh {
                if gh_seen.insert(n.clone()) {
                    let t = at.rem_euclid(86400);
                    ev.push(Ev {
                        at: *at,
                        hms: format!("{:02}:{:02}:{:02}", t / 3600, t / 60 % 60, t % 60),
                        src: "gh".into(),
                        unit: if unit.starts_with("L-") { unit.clone() } else { String::new() },
                        solver: String::new(),
                        kind: "GH_PR".into(),
                        elapsed_s: 0,
                        detail: format!("{n} {mach}"),
                        born: gb,
                    });
                }
            }
            gh_first = false;
        }
        if ev.len() != nev { ev.sort_by_key(|e| e.at); nev = ev.len(); }
        if ev.len() > 40000 { ev.drain(..15000); }
        first = false;
        let m = mini.lock().unwrap().clone();

        let loc = now_loc.rem_euclid(86400) as u32;
        let age = |at: i64| (now_loc - at).max(0) as u64;
        let (w, hgt) = term_size();
        let mut o: Vec<String> = Vec::with_capacity(hgt);

        // ---- live activity on both machines ----
        let mut acts: Vec<Act> = activity(&m, "mini");
        acts.extend(activity(&a, "air"));
        let solvers: usize = acts.iter().map(|x| x.workers).sum();
        let count = |r: Role| acts.iter().filter(|x| x.role == r && !x.unit.is_empty()).count();

        // ---- unit lifecycles from events.jsonl (last hour) ----
        struct Life { solver: String, stage: usize, last: i64, k: Option<u64>, done: Option<(bool, String, i64)> }
        let mut life: HashMap<String, Life> = HashMap::new();
        let (mut lost, mut genok, mut genfail, mut failed) = (0usize, 0usize, 0usize, 0usize);
        let mut gen_durs: Vec<u64> = Vec::new();
        let mut sub_durs: Vec<u64> = Vec::new();
        for e in &ev {
            let ag = age(e.at);
            if ag > 3600 { continue }
            match e.kind.as_str() {
                "INBOX" => { genok += 1; if e.elapsed_s > 0 { gen_durs.push(e.elapsed_s); } }
                "GEN_FAIL" => genfail += 1,
                "SUBMITTED" => { if e.elapsed_s > 0 { sub_durs.push(e.elapsed_s); } }
                "NOT_SHIPPED" => lost += 1,
                "SHIP_FAIL" | "LINT_FAIL" | "CHECK_FAIL" => failed += 1,
                _ => {}
            }
            if e.unit.is_empty() || e.kind == "GEN_FAIL" || e.kind == "OTHER" { continue }
            let l = life.entry(e.unit.clone()).or_insert(Life { solver: e.solver.clone(), stage: 1, last: e.at, k: None, done: None });
            l.last = e.at;
            if l.solver.is_empty() && !e.solver.is_empty() { l.solver = e.solver.clone(); }
            if l.k.is_none() { l.k = k_in(&e.detail) }
            match e.kind.as_str() {
                "SUBMITTED" => {
                    let pr = e.detail.split_whitespace().find(|w| w.starts_with('#')).unwrap_or("PR");
                    l.stage = 4;
                    l.done = Some((true, pr.to_string(), e.at));
                }
                "STAGED" => {
                    l.stage = 4;
                    l.done = Some((true, "staged".into(), e.at));
                }
                "GH_PR" => if !l.done.as_ref().map(|d| d.0).unwrap_or(false) {
                    l.stage = 4;
                    l.done = Some((true, e.detail.split_whitespace().next().unwrap_or("").to_string(), e.at));
                },
                "NOT_SHIPPED" | "SHIP_FAIL" | "LINT_FAIL" | "CHECK_FAIL" => {
                    l.stage = if e.kind == "SHIP_FAIL" { 3 } else if e.kind == "LINT_FAIL" { 1 } else { 2 };
                    l.done = Some((false, human(e).map(|h| h.2).unwrap_or_default(), e.at));
                }
                "INBOX" => { l.done = None; l.stage = 1; }
                "CHECKING" => { l.done = None; l.stage = 2; }
                "SUBMITTING" => { l.done = None; l.stage = 3; }
                "RUNNING" => { l.done = None; l.stage = 0; }
                _ => {}
            }
        }

        let gen_exp = pctl(gen_durs, 0.5).unwrap_or(30) as f64;
        let check_exp = 90.0f64;
        let sub_exp = pctl(sub_durs, 0.5).unwrap_or(25) as f64;

        // ---- rows: live OS processes first, then recent outcomes, then queued ----
        let mut rows: Vec<Row> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        let mut live: Vec<&Act> = acts.iter().filter(|x| !x.unit.is_empty()).collect();
        live.sort_by(|x, y| y.role.cmp(&x.role).then(y.et.cmp(&x.et)));
        for x in &live {
            if !seen.insert(x.unit.clone()) { continue }
            let stage = match x.role { Role::Gen => 0, Role::Check => 2, Role::Submit => 3 };
            let lf = life.get(&x.unit);
            let mut note = String::new();
            if x.workers > 0 { note = format!("{} solver{}", x.workers, if x.workers > 1 { "s" } else { "" }) }
            rows.push(Row {
                unit: x.unit.clone(),
                solver: lf.map(|l| l.solver.clone()).unwrap_or_default(),
                k: x.k.or(lf.and_then(|l| l.k)),
                stage,
                et: x.et,
                host: x.host,
                slot: x.slot.clone(),
                mem_mb: x.rss_kb / 1024,
                note,
                done: None,
                live: true,
            });
        }
        let mut done_v: Vec<(&String, &Life)> = life.iter().filter(|(u, l)| l.done.as_ref().map(|d| age(d.2) <= 600).unwrap_or(false) && !seen.contains(*u)).collect();
        done_v.sort_by_key(|(_, l)| age(l.done.as_ref().unwrap().2));
        for (u, l) in &done_v {
            seen.insert((*u).clone());
            rows.push(Row { unit: (*u).clone(), solver: l.solver.clone(), k: l.k, stage: l.stage, et: age(l.done.as_ref().unwrap().2), host: "", slot: String::new(), mem_mb: 0, note: String::new(), done: l.done.clone(), live: false });
        }
        let mut queued: Vec<(&String, &Life)> = life.iter().filter(|(u, l)| l.done.is_none() && !seen.contains(*u) && age(l.last) <= 150).collect();
        queued.sort_by_key(|(_, l)| std::cmp::Reverse(age(l.last)));
        let nqueued = queued.len();
        for (u, l) in &queued {
            seen.insert((*u).clone());
            rows.push(Row { unit: (*u).clone(), solver: l.solver.clone(), k: l.k, stage: 1, et: age(l.last), host: "", slot: String::new(), mem_mb: 0, note: String::new(), done: None, live: false });
        }

        // ---- header ----
        let watch_up = m.procs.iter().any(|p| p.cmd.contains("/Zama/zama") && (p.cmd.contains(" watch") || p.cmd.contains(" race")));
        let staged_n = count_staged(&cfg.runs);
        let clock = format!("{:02}:{:02}:{:02}", loc / 3600, loc / 60 % 60, loc % 60);
        let asleep = sleep_file.exists();
        let dk = desk.lock().unwrap().clone();
        let (iss, off) = dk.lines().next().and_then(|l| l.split_once(' ')).map(|(a, b)| (a.to_string(), b.trim().to_string())).unwrap_or(("checking".into(), "?".into()));
        let desk_s = match iss.as_str() {
            "paused" => format!("{AM}{BLD}DESK PAUSED{RST} {G}no new tasks · {off} old units offerable{RST}"),
            "checking" => format!("{D}desk: checking…{RST}"),
            "unreachable" => format!("{R}{BLD}DESK UNREACHABLE{RST}"),
            "open" => format!("{OK}{BLD}DESK OPEN{RST} {G}{off} offerable{RST}"),
            x => format!("{OK}{BLD}DESK OPEN{RST} {G}issuing={x} · {off} offerable{RST}"),
        };
        let sup = supervisor_pid(&cfg.runs);
        let state = if sup.is_none() { format!("{AM}{BLD}○ OFF{RST}") } else if asleep { format!("{AM}{BLD}◐ ASLEEP{RST}") } else { format!("{OK}{BLD}● AWAKE{RST}") };
        let staged_s = if staged_n > 0 { format!("  {AM}{BLD}◆ {staged_n} staged{RST}") } else { String::new() };
        let left = format!(
            " {RB}▍{RST}{W}{BLD}zama{RST}  {G}pequalnp race{RST}   {state}  {desk_s}   {}{staged_s}",
            if watch_up { format!("{OK}●{RST} {G}watch{RST}") } else { format!("{RB}○ watch down{RST}") }
        );
        let merged_s = match mergedbox.lock().unwrap().clone() {
            Some((n, at, t)) => format!("{OK}{BLD}✓{RST} {G}merged{RST} {OK}{n}{RST} {W}{}{RST} {G}{} ago{RST}  ", t.split_whitespace().next().unwrap_or(""), dur(age(at + tz))),
            None => format!("{D}✓ merged: …{RST}  "),
        };
        let right = format!("{merged_s}{W}{BLD}{clock}{RST} ");
        o.push(format!("{}{right}", pad(&left, w.saturating_sub(vis(&right)))));

        let prs_in = |secs: i64, mach: &str| gh.iter().filter(|p| now_loc - p.1 <= secs && (mach.is_empty() || p.3 == mach)).count();
        let (pr60, pr10) = (prs_in(3600, ""), prs_in(600, ""));
        let mut worst: Option<(usize, f64)> = None;
        for r in rows.iter().filter(|r| r.live) {
            let ex = match r.stage { 0 => gen_exp, 2 => check_exp, 3 => sub_exp, _ => 0.0 };
            if ex > 0.0 {
                let q = r.et as f64 / ex;
                if worst.map(|w| q > w.1).unwrap_or(true) { worst = Some((r.stage, q)) }
            }
        }
        let bn = match worst {
            Some((s, q)) => format!("{}{BLD}{}{RST} {G}({:.1}x typical){RST}", if q > 2.0 { RB } else { W }, STAGES[s], q),
            None => format!("{G}none{RST}"),
        };
        let last = gh.first().map(|p| format!("{G}last PR{RST} {OK}{}{RST} {G}on {}{RST} {W}{}{RST} {G}ago{RST}", p.0, p.3, dur(age(p.1)))).unwrap_or(format!("{G}no PR yet{RST}"));
        let gh_s = if gh.is_empty() { format!("{AM}github: waiting…{RST}") } else if !gh_ok { format!("{AM}github stale{RST}") } else { String::new() };
        let now_s = format!(
            " {R}>{RST} {W}{BLD}{}{RST} {G}compiling{RST}  {W}{BLD}{}{RST} {G}generating ({solvers} solvers){RST}  {W}{BLD}{nqueued}{RST} {G}queued{RST}  {W}{BLD}{}{RST} {G}submitting{RST}   {G}PRs{RST} {OK}{BLD}{pr60}{RST}{G}/60m{RST} {D}·{RST} {OK}{BLD}{pr10}{RST}{G}/10m{RST}  {G}mini{RST} {W}{BLD}{}{RST} {D}·{RST} {G}air{RST} {W}{BLD}{}{RST} {gh_s}  {G}bottleneck{RST} {bn}",
            count(Role::Check), count(Role::Gen), count(Role::Submit), prs_in(3600, "mini"), prs_in(3600, "air")
        );
        o.push(format!("{}{last} ", pad(&now_s, w.saturating_sub(vis(&last) + 1))));
        match sup {
            None => o.push(format!("   {AM}{BLD}○ OFF{RST} {G}nothing runs.{RST} {W}a{RST} {G}= start (only from here; it keeps running after you quit){RST}")),
            Some(pid) if asleep => o.push(format!("   {AM}● ON, paused (runs/SLEEPING){RST} {G}pid {pid}{RST}   {W}s{RST} {G}= resume{RST}   {W}k{RST} {G}= stop{RST}")),
            Some(_) => {}
        }
        o.push(String::new());

        // ---- layout: wide terminals get 2 columns (pipeline + log | machines, scoreboard, gaprace) ----
        let two = w >= 170;
        let sw_ = if two { w.saturating_sub(129).clamp(56, 80) } else { w };
        let mw = if two { w - sw_ - 2 } else { w };
        let mut side: Vec<String> = Vec::new();

        // ---- machines ----
        if two {
            side.push(rule("root@mini", "top", sw_)); side.extend(host_panel("mini", &m, sw_));
            side.push(rule("root@air", "top", sw_)); side.extend(host_panel("air", &a, sw_));
        } else {
            let pm = host_panel("mini", &m, if w >= 150 { (w - 2) / 2 } else { w });
            let pa = host_panel("air", &a, if w >= 150 { (w - 2) / 2 } else { w });
            if w >= 150 {
                let cw = (w - 2) / 2;
                side.push(format!("{}  {}", pad(&rule("root@mini", "top", cw), cw), rule("root@air", "top", cw)));
                for i in 0..pm.len().max(pa.len()) {
                    side.push(format!("{}  {}", pad(pm.get(i).map(|s| s.as_str()).unwrap_or(""), cw), pa.get(i).map(|s| s.as_str()).unwrap_or("")));
                }
            } else {
                side.push(rule("root@mini", "top", w)); side.extend(pm);
                side.push(rule("root@air", "top", w)); side.extend(pa);
            }
            side.push(String::new());
        }

        // ---- scoreboard ----
        let mut buckets: VecDeque<f64> = VecDeque::from(vec![0.0; 12]);
        for p in &gh { let b = (age(p.1) / 300) as usize; if b < 12 { buckets[11 - b] += 1.0 } }
        let win = if pr60 + lost > 0 { pr60 as f64 / (pr60 + lost) as f64 } else { 0.0 };
        side.push(rule("root@mini", "./scoreboard --last 60m", sw_));
        let pr_spark = bins_spark(&buckets.iter().copied().collect::<Vec<_>>());
        if sw_ >= 110 {
            side.push(format!(" {G}shipped{RST} {OK}{BLD}{}{RST} {G}PRs{RST}  {pr_spark} {G}(5-min bins){RST}   {W}{pr10}{RST} {G}in 10m · pace{RST} {W}{}/h{RST}   {G}won{RST} {W}{:.0}%{RST} {G}vs rivals ·{RST} {R}{lost}{RST} {G}lost{RST}",
                pr60, pr10 * 6, win * 100.0));
            side.push(format!(" {G}timing{RST}   find proof {W}{}{RST}  {D}→{RST}  check {W}{}{RST}  {D}→{RST}  submit {W}{}{RST}  {D}│{RST}  {G}funnel{RST} {W}{genok}{RST} {G}proofs ·{RST} {D}{genfail} no-proof ·{RST} {R}{failed}{RST} {G}failed{RST}",
                dur(gen_exp as u64), dur(check_exp as u64), dur(sub_exp as u64)));
        } else {
            side.push(format!(" {G}shipped{RST} {OK}{BLD}{}{RST} {G}PRs{RST}  {pr_spark}  {W}{pr10}{RST} {G}in 10m · pace{RST} {W}{}/h{RST}", pr60, pr10 * 6));
            side.push(format!(" {G}won{RST} {W}{:.0}%{RST} {D}·{RST} {R}{lost}{RST} {G}lost   proofs{RST} {W}{genok}{RST} {D}· no-proof {genfail} ·{RST} {G}failed{RST} {R}{failed}{RST}", win * 100.0));
            side.push(format!(" {G}find{RST} {W}{}{RST} {D}→{RST} {G}check{RST} {W}{}{RST} {D}→{RST} {G}submit{RST} {W}{}{RST}  {D}│{RST}  {G}staged{RST} {AM}{staged_n}{RST}",
                dur(gen_exp as u64), dur(check_exp as u64), dur(sub_exp as u64)));
        }
        if !two { side.push(String::new()) }
        let mut cuts: Vec<usize> = vec![side.len()];

        // ---- gap race ----
        {
            let rv = rivals.lock().unwrap();
            let now_utc = now_loc - tz;
            let mut mine: HashMap<&str, (i64, &str, &str)> = HashMap::new();
            for p in gh.iter().filter(|p| p.4.starts_with("L-")) {
                let at = p.1 - tz;
                let e = mine.entry(p.4.as_str()).or_insert((at, p.0.as_str(), p.2.as_str()));
                if at < e.0 { *e = (at, p.0.as_str(), p.2.as_str()) }
            }
            let mut races: Vec<(i64, &str, Option<i64>, &str, &str)> = mine.iter().filter(|(_, v)| now_utc - v.0 <= 3600)
                .map(|(u, v)| (v.0, *u, rv.get(*u).map(|t| t - v.0), v.1, v.2)).collect();
            races.sort_by_key(|r| std::cmp::Reverse(r.0));
            let ahead: Vec<i64> = races.iter().filter_map(|r| r.2).filter(|g| *g >= 0).collect();
            let behind: Vec<i64> = races.iter().filter_map(|r| r.2).filter(|g| *g < 0).collect();
            let alone = races.iter().filter(|r| r.2.is_none()).count();
            let sg = |g: i64| format!("{}{}", if g < 0 { "-" } else { "+" }, dur(g.unsigned_abs()));
            side.push(rule("root@mini", "./gaprace --last 60m", sw_));
            let dec = ahead.len() + behind.len();
            side.push(format!(" {G}gap race{RST}  {OK}{BLD}{}{RST} {G}first{RST} {D}·{RST} {}{BLD}{}{RST} {G}behind{RST} {D}·{RST} {W}{alone}{RST} {G}alone{RST}  {G}win{RST} {W}{}{RST}",
                ahead.len(), if behind.is_empty() { W } else { RB }, behind.len(), if dec > 0 { format!("{:.0}%", 100.0 * ahead.len() as f64 / dec as f64) } else { "-".into() }));
            let p50 = pctl(ahead.iter().map(|g| *g as u64).collect(), 0.5).map(|g| sg(g as i64)).unwrap_or("-".into());
            let best = ahead.iter().max().map(|g| sg(*g)).unwrap_or("-".into());
            let worst = behind.iter().min().map(|g| sg(*g)).unwrap_or("-".into());
            side.push(format!(" {G}lead p50{RST} {OK}{BLD}{p50}{RST} {D}·{RST} {G}best{RST} {OK}{best}{RST} {D}·{RST} {G}worst{RST} {}{worst}{RST}", if behind.is_empty() { W } else { R }));
            let strip: String = races.iter().take(30).rev().map(|r| match r.2 { Some(g) if g >= 0 => format!("{OK}▲"), Some(_) => format!("{RB}▼"), None => format!("{W}◇") }).collect();
            side.push(format!(" {strip}{RST} {D}→ now{RST}"));
            for r in races.iter().take(1) {
                let t = (r.0 + tz).rem_euclid(86400);
                let (gl, c, what) = match r.2 {
                    Some(g) if g >= 0 => ("▲", OK, format!("{} ahead", dur(g as u64))),
                    Some(g) => ("▼", RB, format!("{} behind", dur(g.unsigned_abs()))),
                    None => ("◇", W, format!("{} and counting", dur((now_utc - r.0).max(0) as u64))),
                };
                side.push(format!(" {D}{:02}:{:02}:{:02}{RST} {W}{:<14}{RST} {c}{BLD}{gl}{RST} {c}{:<17}{RST} {D}{} {}{RST}", t / 3600, t / 60 % 60, t % 60, r.1, what, r.3, r.4));
            }
            if races.is_empty() { side.push(format!(" {G}no PR of ours in the last 60m{RST}")) }
        }
        if !two { side.push(String::new()) }
        cuts.push(side.len());

        // ---- pipeline + log ----
        let body_h = hgt.saturating_sub(o.len() + 1);
        if !two {
            let budget = body_h.saturating_sub((rows.len() + 3).min(12) + 6);
            if side.len() > budget { side.truncate(cuts[0]); }
            while side.len() > budget.max(8) { side.pop(); }
        }
        if two && side.len() + 3 <= body_h {
            let mut spaced = Vec::with_capacity(side.len() + 3);
            for (i, l) in side.into_iter().enumerate() { if i > 0 && l.starts_with(&format!("{D}──")) { spaced.push(String::new()) } spaced.push(l) }
            side = spaced;
        }
        let main_h = if two { body_h } else { body_h.saturating_sub(side.len()) };
        let mut mainb: Vec<String> = Vec::new();
        let head = format!("   {D}{:<14} {:<12} {:<4} {}  {:<10} {:>7} {:>7}  {:<10} {:>5}  {:<8}  red = elapsed over 2x typical{RST}", "unit", "family", "k", STAGES.iter().map(|s| format!("{:<7}", s)).collect::<String>(), "doing", "elapsed", "typical", "machine/slot", "ram", "solvers");
        let room = main_h.saturating_sub(4);
        let log_min = 5usize.min(room);
        let pipe_room = room.saturating_sub(log_min).max(3);
        mainb.push(rule("root@mini", "watch -n1 pipeline", mw));
        mainb.push(head);
        let shown = rows.len().min(pipe_room.saturating_sub(1));
        for r in rows.iter().take(shown) {
            let exp = match r.stage { 0 => gen_exp, 2 => check_exp, 3 => sub_exp, _ => 0.0 };
            let lead = if r.live { format!("{RB}{}{RST}", SPIN[(frame as usize) % SPIN.len()]) } else if let Some((ok, _, _)) = &r.done { if *ok { format!("{OK}✓{RST}") } else { format!("{R}✗{RST}") } } else { format!("{G}·{RST}") };
            let uc = if r.done.is_some() { G } else { W };
            let what = if let Some((ok, msg, _)) = &r.done {
                if *ok {
                    if msg == "staged" { format!("{AM}{BLD}HARD staged{RST} {G}{} ago{RST}", dur(r.et)) }
                    else { format!("{OK}{BLD}PR {msg}{RST} {G}opened {} ago{RST}", dur(r.et)) }
                } else {
                    format!("{R}{msg}{RST} {G}{} ago{RST}", dur(r.et))
                }
            } else {
                let st = STAGES[r.stage];
                let verb = match r.stage { 0 => "searching", 1 => "waiting", 2 => "compiling", 3 => "opening PR", _ => st };
                let mach = if r.host.is_empty() { String::new() } else if r.slot.is_empty() { r.host.to_string() } else { format!("{} {}", r.host, r.slot) };
                let mem = if r.mem_mb >= 100 { format!("{:.1}G", r.mem_mb as f64 / 1024.0) } else { String::new() };
                let typ = if exp > 0.0 { format!("~{}", dur(exp as u64)) } else { "-".into() };
                format!("{W}{verb:<10}{RST} {}{BLD}{:>7}{RST} {D}{:>7}{RST}  {W}{:<10}{RST} {G}{:>5}{RST}  {G}{:<8}{RST}", if exp > 0.0 && r.et as f64 > 2.0 * exp { RB } else { W }, dur(r.et), typ, mach, mem, r.note)
            };
            let fam = family_of(&cfg.runs, &r.unit, &r.solver, r.k, &mut fam_cache);
            mainb.push(format!(" {lead} {uc}{:<14}{RST} {G}{:<12}{RST} {G}{:<4}{RST} {}  {what}", r.unit, fam, r.k.map(|k| format!("k{k}")).unwrap_or_default(), track(r, exp, frame)));
        }
        if rows.is_empty() { mainb.push(format!("   {G}nothing in flight{RST}")) }
        if rows.len() > shown {
            let q = rows[shown..].iter().filter(|r| r.done.is_none() && !r.live).count();
            mainb.push(format!("   {D}+{} more{}{RST}", rows.len() - shown, if q > 0 { format!(" ({q} waiting in queue)") } else { String::new() }))
        }
        mainb.push(String::new());

        // ---- human log ----
        let logged: HashSet<&str> = ev.iter().filter(|e| e.kind == "SUBMITTED")
            .filter_map(|e| e.detail.split_whitespace().find(|w| w.starts_with('#'))).collect();
        mainb.push(rule("root@mini", &format!("tail -f zama air github{}", if verbose { " --all" } else { "" }), mw));
        // The log is a glance, not the page: cap it so pipeline/scoreboard keep the screen.
        let log_cap = if verbose { usize::MAX } else { (hgt / 4).clamp(4, 8) };
        let log_room = main_h.saturating_sub(mainb.len()).min(log_cap);
        struct Line { hms: String, src: String, unit: String, col: &'static str, glyph: &'static str, msg: String, n: usize, born: Option<Instant>, seed: u64 }
        let mut lines: Vec<Line> = Vec::new();
        for (i, e) in ev.iter().enumerate().rev().take(4000).collect::<Vec<_>>().into_iter().rev() {
            if e.kind == "GH_PR" && e.detail.split_whitespace().next().map(|n| logged.contains(n)).unwrap_or(false) { continue }
            if !verbose && noise(e) { continue }
            let (c, gl, msg) = human(e).unwrap_or((D, "·", format!("{} {}", e.kind, e.detail)));
            if let Some(l) = lines.last_mut() {
                if l.msg == msg && l.src == e.src && l.glyph == gl {
                    l.n += 1; l.hms = e.hms.clone(); l.unit = e.unit.clone();
                    if e.born.is_some() { l.born = e.born }
                    continue
                }
            }
            lines.push(Line { hms: e.hms.clone(), src: e.src.clone(), unit: e.unit.clone(), col: c, glyph: gl, msg, n: 1, born: e.born, seed: i as u64 });
        }
        for l in &lines[lines.len().saturating_sub(log_room)..] {
            let fresh = l.born.map(|b| b.elapsed().as_millis() as f64 / 260.0).filter(|p| *p < 1.0);
            let msg = match fresh { Some(p) if !calm => format!("{RB}{}", decrypt(&l.msg, p, l.seed + frame)), _ => format!("{}{}", l.col, l.msg) };
            let src = if l.src == "air" { format!("{AM}air  {RST}") } else { format!("{D}{:<5}{RST}", l.src.chars().take(5).collect::<String>()) };
            let rep = if l.n > 1 { format!(" {D}×{}{RST}", l.n) } else { String::new() };
            mainb.push(format!(" {D}{}{RST} {src} {}{}{RST} {W}{:<14}{RST} {msg}{RST}{rep}", l.hms, l.col, l.glyph, l.unit));
        }

        if two {
            for i in 0..body_h {
                o.push(format!("{}  {}", pad(mainb.get(i).map(|s| s.as_str()).unwrap_or(""), mw), side.get(i).map(|s| s.as_str()).unwrap_or("")));
            }
        } else {
            mainb.truncate(main_h);
            o.extend(mainb);
            o.extend(side);
        }

        while o.len() < hgt.saturating_sub(1) { o.push(String::new()) }
        o.truncate(hgt.saturating_sub(1));
        o.push(format!("{D} q quit · a start · k stop · s sleep/wake · v {} noise · c {} effects · mini every 1s, air every 2s over ssh{RST}", if verbose { "hide" } else { "show" }, if calm { "enable" } else { "disable" }));

        let frame_lines: Vec<String> = o.iter().map(|l| fit(l, w) + "\x1b[K").collect();
        if once { println!("{}", frame_lines.join("\n")); break }
        if prev_size != (w, hgt) { let _ = write!(out, "\x1b[2J"); prev.clear(); prev_size = (w, hgt); }
        let mut buf = String::new();
        for (i, l) in frame_lines.iter().enumerate() {
            if prev.get(i) != Some(l) { buf.push_str(&format!("\x1b[{};1H{l}", i + 1)); }
        }
        if !buf.is_empty() { let _ = write!(out, "{buf}"); let _ = out.flush(); }
        prev = frame_lines;

        let animating = rows.iter().any(|r| r.live) || lines.iter().any(|l| l.born.map(|b| b.elapsed().as_millis() < 300).unwrap_or(false));
        match rx.recv_timeout(Duration::from_millis(if animating && !calm { 90 } else { 250 })) {
            Ok(b'q') | Ok(b'Q') | Ok(3) => break,
            Ok(b'v') | Ok(b'V') => verbose = !verbose,
            Ok(b'c') | Ok(b'C') => calm = !calm,
            Ok(b'a') | Ok(b'A') => zama_cmd("on"),
            Ok(b'k') | Ok(b'K') => zama_cmd("stop"),
            Ok(b's') | Ok(b'S') => {
                if sleep_file.exists() { let _ = std::fs::remove_file(&sleep_file); }
                else { let _ = std::fs::write(&sleep_file, "1\n"); }
            }
            _ => {}
        }
    }
    if !once {
        print!("\x1b[?25h\x1b[?1049l");
        let _ = std::io::stdout().flush();
        unsafe { tcsetattr(fd, 0, &old) };
    }
    std::process::exit(0);
}
