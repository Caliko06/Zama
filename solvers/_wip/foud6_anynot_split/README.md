foud6_anynot_split (EXPERIMENTAL): Shipping sol/foud6val_cert.py (untracked), cert6 lookup + CGP + foud6split cascade for 6x6 value rows; imports foud6gen, foud6lb, foud6splitgen.py and ra/cgp6_* (not ported here), so it is not runnable from this folder.
Failure (run in-place in Shipping on real rows L-meta-125240/125462/125491, vmax 14-15): {"ok":false,"err":"no_wit","wit_k":99,"proved_K":12} (125491: proved_K 13); no .lean written.
Depends on the foud6split cascade, which also failed (see _wip/foud6split).
