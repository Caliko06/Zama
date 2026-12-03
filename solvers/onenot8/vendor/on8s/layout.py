"""Graph-dependent layout constants of the `signedImpossible` engine (onenot8 units).

layout(edges, engine='std', rows=None) -> {name: exact Lean text}, for an 8-vertex
graph given as its edge list in the statement's order. Values are the whole
declaration text as it appears in the merged proofs (CR stripped).

Lane layout (bit j of rawP[i] = input i at lane j; lane NN+j holds a partner y):
  * row block: lanes 0..len(rows)-1 hold the inputs `rows`, partner 0.
      std   : rows = 0..255 in order (FPM = 2^256-1).
      big64 : rows = first 64 true inputs of 35, 58, 81, ... (35 + 23k mod 256).
      rows64: rows = 64 inputs given by the caller (one hand-made proof, 33593).
  * pair set R of (x true, y false):
      - y = x minus one vertex, when that is false;
      - x an edge, y = 0 or y a maximal independent set.
  * section X: for each x of R ascending, its partners y ascending, one lane per
    pair, then a zero lane. Section Y: for each y of R ascending, its x ascending,
    one lane per pair, then a zero lane.
  * segsX / segsY: (zero lane before group, zero lane after group); the last row
    lane counts as the zero lane before the first X group. HX / HY: bits at the
    closing lanes. AA: bits at all pair lanes. TG: f on lanes 0..NN-1.

engine selects the text style of the three proof families in the corpus:
  std    : hex literals inline, EF flat, dec_f by decide +kernel.
  big64  : AA, HX, HY, rawP, TG stored in bigNat_0..bigNat_11; EF left-nested.
  rows64 : std text plus a rowIndex table; needs rows (not derivable from edges).
dec_style='incidence' gives the dec_f proof of 32413 (incidence_table + dec_f).
"""


def _f(edges):
    return lambda v: any(v >> a & 1 and v >> b & 1 for a, b in edges)


def _pairs(edges):
    f = _f(edges)
    mis = [v for v in range(256) if not f(v)
           and all(f(v | 1 << i) for i in range(8) if not v >> i & 1)]
    minterms = {(1 << a) | (1 << b) for a, b in edges}
    R = set()
    for x in range(256):
        if not f(x):
            continue
        R.update((x, x & ~(1 << i)) for i in range(8) if x >> i & 1 and not f(x & ~(1 << i)))
        if x in minterms:
            R.add((x, 0))
            R.update((x, m) for m in mis)
    return f, sorted(R)


def _rows(engine, f, rows):
    if engine == 'std':
        return list(range(256))
    if engine == 'big64':
        return [v for v in ((35 + 23 * k) % 256 for k in range(256)) if f(v)][:64]
    if engine == 'rows64':
        if rows is None:
            raise ValueError('rows64 needs the 64 row inputs (rows=...)')
        return list(rows)
    raise ValueError(engine)


def _rnest(ts, op):
    return ts[0] if len(ts) == 1 else '(%s %s %s)' % (ts[0], op, _rnest(ts[1:], op))


def _lnest(ts, op):
    return ts[0] if len(ts) == 1 else '(%s %s %s)' % (_lnest(ts[:-1], op), op, ts[-1])


def _incidence(edges, lst):
    n = len(edges)
    bl = '([b0, b1, b2, b3, b4, b5, b6, b7] : List Bool)'
    L = ['private theorem incidence_table (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :',
         '    decide (∃ i < %s.length / 2,' % lst,
         '      %s.getD (%s.getD (2 * i) 0) false = true ∧' % (bl, lst),
         '      %s.getD (%s.getD (2 * i + 1) 0) false = true) =' % (bl, lst),
         '    %s := by' % _rnest(['(b%d && b%d)' % e for e in edges], '||'),
         '  apply Bool.eq_iff_iff.mpr',
         '  rw [decide_eq_true_eq]',
         '  simp only [Bool.or_eq_true, Bool.and_eq_true]',
         '  constructor',
         '  · rintro ⟨i, hi, h1, h2⟩',
         '    have hlt : i < %d := hi' % n,
         '    match i, hlt with']
    for i in range(n):
        core = 'Or.inl ⟨h1,h2⟩' if i < n - 1 else '⟨h1,h2⟩'
        L.append('    | %d, _ => exact %s%s%s' % (i, 'Or.inr (' * i, core, ')' * i))
    L += ['    | _ + %d, hold => omega' % n,
          '  · intro h',
          '    rcases h with ' + ' | '.join(['⟨h1,h2⟩'] * n)]
    L += ['    · exact ⟨%d, by decide, h1, h2⟩' % i for i in range(n)]
    return '\n'.join(L)


_DEC_TAIL_INCIDENCE = '''
  intro x
  have hlist : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi8 : i < 8 := by simpa only [List.length_ofFn] using hi
      rw [List.getElem_ofFn]
      interval_cases i <;> rfl
  rw [hlist]
  simpa only [f, Bool.or_assoc] using incidence_table (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)'''


def lanes(edges, engine='std', rows=None):
    """[(x, y)] per lane, segsX, segsY: the decoded layout."""
    f, R = _pairs(edges)
    rows = _rows(engine, f, rows)
    out = [(v, 0) for v in rows]
    segsX, segsY = [], []
    prev = len(out) - 1
    for key, other, segs in ((0, 1, segsX), (1, 0, segsY)):
        groups = {}
        for p in R:
            groups.setdefault(p[key], []).append(p)
        for k in sorted(groups):
            out += sorted(groups[k], key=lambda p: p[other])
            out.append((0, 0))
            segs.append((prev, len(out) - 1))
            prev = len(out) - 1
    return f, rows, out, segsX, segsY


def layout(edges, engine='std', rows=None, dec_style='decide'):
    edges = [tuple(e) for e in edges]
    f, rows, ln, segsX, segsY = lanes(edges, engine, rows)
    NN = len(ln)
    AA = sum(1 << j for j in range(len(rows), NN) if ln[j][0])
    HX = sum(1 << b for _, b in segsX)
    HY = sum(1 << b for _, b in segsY)
    TG = sum(1 << j for j, (x, _) in enumerate(ln) if f(x))
    rawP = [sum(1 << j for j, (x, _) in enumerate(ln) if x >> i & 1)
            | sum(1 << j for j, (_, y) in enumerate(ln) if y >> i & 1) << NN
            for i in range(8)]

    lst = '([%s] : List ℕ)' % ', '.join('%d, %d' % e for e in edges)
    segs = lambda s: '[' + ', '.join('(%d, %d)' % p for p in s) + ']'
    efs = ['(rawP.getD %d 0 &&& rawP.getD %d 0)' % e for e in edges]
    out = {'NN': 'def NN : Nat := %d' % NN,
           'segsX': 'def segsX : List (ℕ × ℕ) := ' + segs(segsX),
           'segsY': 'def segsY : List (ℕ × ℕ) := ' + segs(segsY),
           'FPM': 'def FPM : ℕ := 2 ^ %d - 1' % len(rows),
           'f': 'def f (x : Fin 8 → Bool) : Bool := ' + ' || '.join('(x %d && x %d)' % e for e in edges)}
    vals = [AA, HX, HY] + rawP + [TG]
    if engine == 'big64':
        names = ['bigNat_%d' % k for k in range(12)]
        out['bigNat'] = '\n'.join('def %s : Nat := 0x%x' % (n, v) for n, v in zip(names, vals))
        out['EF'] = 'def EF : ℕ := ' + _lnest(efs, '|||')
    else:
        names = ['0x%x' % v for v in vals]
        out['EF'] = 'def EF : ℕ := ' + ' ||| '.join(efs)
    out['AA'] = 'def AA : Nat := ' + names[0]
    out['HX'] = 'def HX : Nat := ' + names[1]
    out['HY'] = 'def HY : Nat := ' + names[2]
    out['rawP'] = 'def rawP : List ℕ := [' + ', '.join(names[3:11]) + ']'
    out['TG'] = 'def TG : ℕ := ' + names[11]

    head = ('lemma dec_f : ∀ x : Fin 8 → Bool, decide (∃ i < %s.length / 2, '
            '(List.ofFn x).getD (%s.getD (2 * i) 0) false = true ∧ '
            '(List.ofFn x).getD (%s.getD (2 * i + 1) 0) false = true) = f x := by' % (lst, lst, lst))
    if dec_style == 'incidence':
        out['incidence_table'] = _incidence(edges, lst)
        out['dec_f'] = head + _DEC_TAIL_INCIDENCE
    else:
        out['dec_f'] = head + ' decide +kernel'

    if engine == 'rows64':
        # rowIndex x = first lane j (lower then upper half) whose input z has f(z) = f(x)
        # and is ordered with x: z <= x when f(x), x <= z otherwise.
        allz = [x for x, _ in ln] + [y for _, y in ln]
        tg = [f(x) for x, _ in ln] + [False] * NN

        def pick(x):
            fx = f(x)
            return next(j for j, z in enumerate(allz) if tg[j] == fx
                        and ((z & ~x) == 0 if fx else (x & ~z) == 0))
        out['rowIndex'] = ('def rowIndex (x : Fin 8 → Bool) : ℕ := ([%s] : List ℕ).getD '
                           '(1 * (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat + '
                           '16 * (x 4).toNat + 32 * (x 5).toNat + 64 * (x 6).toNat + 128 * (x 7).toNat) 0'
                           % ', '.join(str(pick(x)) for x in range(256)))
    return out
