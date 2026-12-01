#!/usr/bin/env python3
"""Generate an exact (integer-arithmetic) branch-and-bound certificate for Cert M kappa:
 for every probability vector a on M bins there is a window (s,W) with kappa*(W+1) <= M * sum_{s<=i+j<s+W} a_i a_j.
Leaves carry integer window-weights lam (a mixture of windows) and an integer multiplier mu; verified exactly (same
arithmetic as the Lean checker).  Usage: gen_cert.py M p q kappa_search out.json"""
import sys, json, numpy as np, time
from scipy.optimize import linprog
sys.setrecursionlimit(10000)
M = int(sys.argv[1]); P = int(sys.argv[2]); Q = int(sys.argv[3]); KS = float(sys.argv[4]); OUT = sys.argv[5]
E = 50; D = 1 << E
S = 2*M-1
wins = [(k, w) for w in range(1, S+1) for k in range(0, S-w+1)]
Wm = np.zeros((len(wins), S)); fac = np.zeros(len(wins))
for r, (k, w) in enumerate(wins): Wm[r, k:k+w] = 1; fac[r] = M/(w+1)
def Bint(lam):
    B = [0]*S
    for (s0, W, lw) in lam:
        for s in range(s0, min(s0+W, S)): B[s] += M*lw
    return B
def exact_check(L, U, lam, mu):
    B = Bint(lam); Lam = sum(lw*(W+1) for (_, W, lw) in lam)
    G = [sum(B[i+j]*L[i] for i in range(M)) for j in range(M)]
    Kp = sum(B[i+j]*L[i]*L[j] for i in range(M) for j in range(M))
    tot = mu*D
    for j in range(M):
        c = 2*G[j]-mu
        tot += min(c*L[j], c*U[j])
    tot -= Kp
    return Q*tot >= P*Lam*D*D, (Q*tot - P*Lam*D*D), (B, Lam, G)
def best_mu(L, U, lam):
    B = Bint(lam); G = [sum(B[i+j]*L[i] for i in range(M)) for j in range(M)]
    Kp = sum(B[i+j]*L[i]*L[j] for i in range(M) for j in range(M))
    best = None
    for mu in set(2*g for g in G):
        tot = mu*D + sum(min((2*G[j]-mu)*L[j], (2*G[j]-mu)*U[j]) for j in range(M)) - Kp
        if best is None or tot > best[0]: best = (tot, mu)
    return best[1], [2*x for x in G].index(best[1])
def lp(L, U):
    l = np.array(L, dtype=float)/D
    C = np.zeros((S, M)); K = np.zeros(S)
    for i in range(M):
        for j in range(M):
            s = i+j; C[s, j] += l[i]; C[s, i] += l[j]; K[s] += l[i]*l[j]
    G = fac[:, None]*(Wm@C); Kc = fac*(Wm@K)
    A = np.hstack([G, -np.ones((len(wins), 1))])
    r = linprog(np.r_[np.zeros(M), 1.0], A_ub=A, b_ub=Kc, A_eq=[[1.0]*M+[0.0]], b_eq=[1.0],
                bounds=[(L[i]/D, U[i]/D) for i in range(M)]+[(None, None)], method='highs')
    return r.fun, -r.ineqlin.marginals
def leaf(L, U):
    val, y = lp(L, U)
    if val < KS: return None
    for scale in (2**14, 2**20, 2**26, 2**32):
        lam = []
        for r, (k, w) in enumerate(wins):
            v = int(round(y[r]/(w+1)*scale))
            if v > 0: lam.append((k, w, v))
        if not lam: continue
        mu, j0 = best_mu(L, U, lam)
        ok, slack, _ = exact_check(L, U, lam, mu)
        if ok: return (lam, j0)
    return None
toks = []; stats = dict(leaves=0, splits=0, maxd=0, fail=0)
def rec(L, U, d):
    stats['maxd'] = max(stats['maxd'], d)
    if sum(L) > D or sum(U) < D:
        toks.append(["empty"]); stats['empty'] = stats.get('empty',0)+1; return
    lf = leaf(L, U)
    if lf is not None:
        toks.append(["leaf", [list(t) for t in lf[0]], lf[1]]); stats['leaves'] += 1; return
    i = max(range(M), key=lambda t: U[t]-L[t]); mid = (L[i]+U[i])//2
    if U[i]-L[i] < 4: raise SystemExit("box too small; infeasible at this kappa")
    toks.append(["split", i]); stats['splits'] += 1
    U2 = list(U); U2[i] = mid; rec(L, U2, d+1)
    L2 = list(L); L2[i] = mid; rec(L2, U, d+1)
t0 = time.time()
rec([0]*M, [D]*M, 0)
json.dump(dict(M=M, p=P, q=Q, E=E, toks=toks), open(OUT, 'w'))
print(f"M={M} kappa={P}/{Q}={P/Q:.5f} c<={np.sqrt(2*Q/P):.5f} leaves={stats['leaves']} empty={stats.get('empty',0)} splits={stats['splits']} maxdepth={stats['maxd']} time={time.time()-t0:.0f}s")
