#!/usr/bin/env python3
"""Optimistic (heuristic global-min) estimate of kappa*(M) = min_{a in simplex} max_{k,W} M/(W+1) * sum_{k<=i+j<k+W} a_i a_j.
c <= sqrt(2/kappa) for any rigorous lower bound kappa <= kappa*(M)."""
import numpy as np, sys, time
from scipy.optimize import minimize
rng = np.random.default_rng(1)
def windows(M):
    S = 2*M-1
    W = []
    for w in range(1, S+1):
        for k in range(0, S-w+1):
            W.append((k, w))
    return W
def F(a, M, Wl, P):
    c = np.convolve(a, a); cs = np.concatenate([[0], np.cumsum(c)])
    return max(M/(w+1)*(cs[k+w]-cs[k]) for (k, w) in Wl)
def run(M, nstart=400):
    Wl = windows(M); S = 2*M-1
    # matrix of window indicators over s
    Wm = np.zeros((len(Wl), S)); fac = np.zeros(len(Wl))
    for r, (k, w) in enumerate(Wl): Wm[r, k:k+w] = 1; fac[r] = M/(w+1)
    best = (1e9, None)
    for st in range(nstart):
        a0 = rng.dirichlet(np.ones(M)*rng.choice([0.3, 1, 3]))
        # epigraph SLSQP on x=(a,t)
        def obj(x): return x[-1]
        def cons(x):
            a = x[:-1]; c = np.convolve(a, a)
            return x[-1] - fac*(Wm@c)
        def cjac(x):
            a = x[:-1]
            # d c_s / d a_i = 2 a_{s-i}
            J = np.zeros((S, M))
            for s in range(S):
                for i in range(M):
                    j = s-i
                    if 0 <= j < M: J[s, i] = 2*a[j]
            G = -(fac[:, None]*(Wm@J))
            return np.hstack([G, np.ones((len(Wl), 1))])
        t0 = F(a0, M, Wl, None)
        r = minimize(obj, np.append(a0, t0), jac=lambda x: np.append(np.zeros(M), 1.0), method='SLSQP',
                     bounds=[(0, 1)]*M+[(0, None)],
                     constraints=[{'type': 'ineq', 'fun': cons, 'jac': cjac}, {'type': 'eq', 'fun': lambda x: x[:-1].sum()-1, 'jac': lambda x: np.append(np.ones(M), 0.0)}],
                     options={'maxiter': 300, 'ftol': 1e-13})
        a = np.clip(r.x[:-1], 0, None); a /= a.sum()
        v = F(a, M, Wl, None)
        if v < best[0]: best = (v, a)
    return best
if __name__ == "__main__":
    for M in map(int, sys.argv[1:]):
        t = time.time(); v, a = run(M)
        print(f"M={M}: kappa*(M) <= {v:.5f} (heuristic)  => rigorous certificate here could give at best c <= {np.sqrt(2/v):.4f}   [{time.time()-t:.0f}s]", flush=True)
        np.save(f"build/best_a_M{M}.npy", a)
