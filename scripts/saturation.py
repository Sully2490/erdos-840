#!/usr/bin/env python3
"""Single-element extension test for E-F sets A=B u (T-B), B Bose-Chowla Sidon in [1,M], T=3M+1.
For every candidate x in [1,N]\\A count c(x) = #{a in A : x+a in A+A}  (new pairs that would collide) -- if min_x c(x)
is a positive fraction of k, no single element can be added at o(k) collision cost, and adding m elements costs ~ m*min c."""
import numpy as np, sys, math
sys.path.insert(0, __file__.rsplit('/',1)[0])
from constructions import bose
q = int(sys.argv[1]); B, m = bose(q); B = [b+1 for b in B]; M = max(B)
for Tf in (3.0, 3.2):
    T = int(Tf*M)+1
    A = np.array(sorted(set(B) | {T-b for b in B}), dtype=np.int64); k = len(A); N = int(A.max())
    occ = np.zeros(2*(N+max(1, T))+2, bool)
    for a in A: occ[a+A] = True
    res = []
    for x in range(1, T):
        if x in set(A.tolist()): continue
        res.append(int(occ[x+A].sum()))
    res = np.array(res)
    print(f"q={q} T/M={T/M:.2f} k={k} N={N}: single-element collision cost c(x): min={res.min()} (={res.min()/k:.3f}k) "
          f"mean={res.mean():.1f} (={res.mean()/k:.3f}k) max={res.max()}  #x with c<0.1k: {(res<0.1*k).sum()}  #candidates={len(res)}")
