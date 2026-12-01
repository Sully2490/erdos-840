#!/usr/bin/env python3
import json, math, collections
ex = json.load(open('data/exact_s.json'))
try: sy = json.load(open('data/exact_sym.json'))
except Exception: sy = []
GOLOMB = {2:1,3:3,4:6,5:11,6:17,7:25,8:34,9:44,10:55,11:72}   # A003022 (checked against oeis_lookup.py seq A003022 output)
by = collections.defaultdict(dict)
NCOMPLETE = 32   # run was stopped inside n=33; only n<=32 are complete
for r in ex:
    if r['n'] <= NCOMPLETE: by[r['n']][r['k']] = r
nmax = max(by)
print("== k=0 cross-check: max Sidon size in [1,n] from CP-SAT (collisions=0, status OPTIMAL/ proven) vs Golomb A003022 (n >= L_m+1 <=> m marks)")
bad = 0
for n in sorted(by):
    cs = [k for k, r in by[n].items() if r['status'] == 'OPTIMAL' and r['collisions'] == 0]
    infe = [k for k, r in by[n].items() if r['status'] == 'OPTIMAL' and r['collisions'] and r['collisions'] > 0]
    if not cs: continue
    infe = infe or [999]
    kmax = max(cs); expect = max(m for m, L in GOLOMB.items() if L+1 <= n)
    ok = (kmax == expect)
    bad += (not ok)
    print(f"  n={n:2d}: CP-SAT Sidon max={kmax}  A003022-expected={expect}  k={kmax+1} proved to need >=1 collision by CP-SAT: {min(infe)==kmax+1}  {'OK' if ok else 'MISMATCH'}")
print("  mismatches:", bad)
print("\n== exact min collisions col(k,n)=C(k+1,2)-s(k,n)   ('*' = time limit, only an upper bound; value is best found)")
for n in [16, 20, 24, 28, 30, 32, 34, 36]:
    if n not in by: continue
    row = []
    for k in sorted(by[n]):
        r = by[n][k]
        if r['collisions'] is None: continue
        if k < 5: continue
        row.append(f"k={k}:{r['collisions']}{'' if r['status']=='OPTIMAL' else '*'}")
    print(f"  n={n}: " + "  ".join(row))
print("\n== largest k with exact min collisions <= eps*C(k,2)   (only counting proven OPTIMAL rows; k_S = Sidon max)")
for eps in (0.0, 0.05, 0.10, 0.20):
    out = []
    for n in sorted(by):
        if n < 10: continue
        ks = [k for k, r in by[n].items() if r['status'] == 'OPTIMAL' and r['collisions'] is not None and r['collisions'] <= eps*k*(k-1)/2]
        if ks and n % 3 == 0: out.append(f"n={n}:k={max(ks)}(c={max(ks)/math.sqrt(n):.2f})")
    print(f"  eps={eps}: " + "  ".join(out))
if sy:
    print("\n== reflection-symmetric optimum s_sym(k,n) vs exact s(k,n)  (equal => symmetric E-F shape attains the exact optimum)")
    sym = {(r['n'], r['k']): r for r in sy}
    eq = tot = 0; diff = []
    for (n, k), r in sorted(sym.items()):
        e = by.get(n, {}).get(k)
        if not e or e['status'] != 'OPTIMAL' or r['status'] != 'OPTIMAL' or r['s'] is None: continue
        tot += 1
        if r['s'] == e['s']: eq += 1
        else: diff.append((n, k, r['s'], e['s']))
    print(f"  {eq}/{tot} proven-optimal (n,k) pairs: symmetric optimum == global optimum")
    print("  pairs where symmetric is strictly worse (n,k,s_sym,s_exact), k>=5:", [d for d in diff if d[1] >= 5][:40])
