#!/usr/bin/env python3
"""Numba simulated annealing: min over k-subsets A of [1,N] of collisions = C(k+1,2) - |A+A|.
Also the Erdos-Freud-type family B u (N-B) with B = window of a rotated Bose-Chowla Sidon set, for comparison.
usage: anneal.py N kmin kmax step iters seed"""
import numpy as np, sys, json, math
from numba import njit
sys.path.insert(0, __file__.rsplit('/',1)[0])
from constructions import bose

@njit(cache=True)
def coll_of(A, N):
    cnt = np.zeros(2*N+2, np.int32); k = len(A); c = 0
    for i in range(k):
        for j in range(i, k):
            s = A[i]+A[j]
            if cnt[s] > 0: c += 1
            cnt[s] += 1
    return c, cnt

@njit(cache=True)
def anneal(A0, N, iters, T0, T1, seed):
    np.random.seed(seed)
    k = len(A0); A = A0.copy()
    inA = np.zeros(N+1, np.uint8)
    for a in A: inA[a] = 1
    c, cnt = coll_of(A, N)
    best = c; bestA = A.copy()
    for it in range(iters):
        T = T0*(T1/T0)**(it/iters)
        i = np.random.randint(k); old = A[i]
        new = np.random.randint(1, N+1)
        if inA[new]: continue
        # remove old
        d = 0
        for j in range(k):
            s = A[i]+A[j] if j != i else 2*A[i]
            if j == i:
                cnt[s] -= 1
                if cnt[s] > 0: d -= 1
            else:
                cnt[s] -= 1
                if cnt[s] > 0: d -= 1
        A[i] = new
        for j in range(k):
            s = A[i]+A[j]
            if cnt[s] > 0: d += 1
            cnt[s] += 1
        if d <= 0 or np.random.random() < math.exp(-d/T):
            c += d; inA[old] = 0; inA[new] = 1
            if c < best: best = c; bestA = A.copy()
        else:
            # revert
            for j in range(k):
                s = A[i]+A[j]
                cnt[s] -= 1
            A[i] = old
            for j in range(k):
                s = A[i]+A[j]
                cnt[s] += 1
    return best, bestA

def ef_family(N, kmax):
    """best collisions of B_W u (N+1-B_W) for rotated windows of Bose sets; returns {k: (coll, A)}"""
    res = {}
    for q in [3,5,7,11,13,17,19,23,29,31,37,41,43]:
        if q*q > 2*N: break
        B, m = bose(q)
        for r in range(0, m, max(1, m//40)):
            Br = sorted((b+r) % m + 1 for b in B)
            for W in sorted(set(Br)):
                S = [b for b in Br if b <= W]
                A = sorted(set(S) | {N+1-b for b in S if 1 <= N+1-b <= N})
                if max(A) > N: continue
                k = len(A)
                c, _ = coll_of(np.array(A, np.int64), N)
                if k not in res or c < res[k][0]: res[k] = (int(c), A)
    return res

if __name__ == "__main__":
    N, kmin, kmax, step, iters, seed = map(int, sys.argv[1:7])
    ef = ef_family(N, kmax)
    out = []
    for k in range(kmin, kmax+1, step):
        rng = np.random.default_rng(seed+k)
        A0 = np.array(sorted(rng.choice(np.arange(1, N+1), k, replace=False)), np.int64)
        best = None
        for rep in range(3):
            b, bA = anneal(A0, N, iters, 2.0, 0.15, seed+rep+k)
            if best is None or b < best[0]: best = (int(b), bA)
        efk = min([v[0] for kk, v in ef.items() if kk >= k] or [None]) if any(kk >= k for kk in ef) else None
        # EF sets with exactly k elements are not always available; use sets with >= k elements (upper bound on EF collisions is then not valid): report the exact-k ones only
        efe = ef.get(k, (None,))[0]
        row = dict(N=N, k=k, c=round(k/math.sqrt(N), 4), anneal_coll=best[0], anneal_eps=round(best[0]/(k*(k-1)/2), 4),
                   ef_coll=efe, ef_eps=(round(efe/(k*(k-1)/2), 4) if efe is not None else None))
        print(json.dumps(row), flush=True); out.append(row)
    json.dump(out, open(f"data/anneal_N{N}.json", "w"))
