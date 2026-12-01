#!/usr/bin/env python3
"""Large-scale evaluation of structured quasi-Sidon candidates, using exact |A+A| (numpy boolean array).
Sidon seeds: Bose-Chowla (prime q: size q Sidon set mod q^2-1) and Ruzsa (prime p: size p-1 Sidon mod p(p-1)).
Reports c = |A|/sqrt(N) and eps = 1 - |A+A|/C(|A|,2)   (N = max element; a+a included in A+A)."""
import numpy as np, sys, json, math
from sympy import isprime, primitive_root
from sympy import primefactors as prime_factors

def bose(q):
    """Sidon set mod q^2-1, size q. GF(q^2)=F_q[t]/(t^2-r) when r nonresidue (q odd prime)."""
    assert q % 2 == 1 and isprime(q)
    r = next(a for a in range(2, q) if pow(a, (q-1)//2, q) == q-1)
    def mul(u, v): return ((u[0]*v[0]+r*u[1]*v[1]) % q, (u[0]*v[1]+u[1]*v[0]) % q)
    order = q*q-1; fac = prime_factors(order)
    def power(u, e):
        res = (1, 0)
        while e:
            if e & 1: res = mul(res, u)
            u = mul(u, u); e >>= 1
        return res
    th = next((a, b) for a in range(q) for b in range(1, q) if all(power((a, b), order//f) != (1, 0) for f in fac))
    # discrete log table
    dl = {}; cur = (1, 0)
    for i in range(order):
        dl[cur] = i; cur = mul(cur, th)
    B = sorted(dl[((th[0]+c) % q, th[1])] for c in range(q))
    return B, order

def ruzsa(p):
    g = primitive_root(p); m = p*(p-1)
    B = []
    for i in range(1, p):
        # x = i mod (p-1), x = g^i mod p
        gi = pow(g, i, p)
        # CRT: x = i + (p-1)*t, (p-1) ≡ -1 mod p => i - t ≡ gi => t ≡ i-gi mod p
        t = (i-gi) % p
        B.append(i+(p-1)*t)
    return sorted(B), m

def is_sidon(B):
    s = set()
    for i, a in enumerate(B):
        for b in B[i:]:
            if a+b in s: return False
            s.add(a+b)
    return True

def sumset_size(A):
    A = np.array(sorted(set(A)), dtype=np.int64)
    mx = 2*int(A.max())+1
    seen = np.zeros(mx, dtype=bool)
    for a in A: seen[a+A] = True
    return int(seen.sum()), len(A)

def report(A, N=None):
    A = sorted(set(A)); N = N or max(A)
    s, k = sumset_size(A)
    return dict(N=N, k=k, c=k/math.sqrt(N), eps=1-s/(k*(k-1)/2), kappa=1-s/(k*(k+1)/2), sums=s)

if __name__ == "__main__":
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 101
    B, m = bose(q)
    assert is_sidon(B) and len(B) == q
    B = [b+1 for b in B]; M = max(B)       # in [1, q^2-1]
    print(f"Bose q={q}: |B|={len(B)} in [1,{M}], |B|/sqrt(M)={len(B)/math.sqrt(M):.4f}")
    rows = []
    # (1) Erdos-Freud family: A = B u (T-B), vary T (T=3M is the E-F choice; T<3M overlaps)
    for T in [int(M*f) for f in (3.0, 2.9, 2.8, 2.6, 2.4, 2.2, 2.0, 1.8, 1.6, 1.4, 1.2, 1.0)]:
        A = set(B) | {T-b for b in B if T-b >= 1}
        r = report(A, T); r['T/M'] = T/M; rows.append(r)
        print("EF", {k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()})
