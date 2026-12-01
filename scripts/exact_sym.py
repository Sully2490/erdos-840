#!/usr/bin/env python3
"""Same as exact_s.py but A forced reflection-symmetric about the centre of [1,n]  (x_i = x_{n+1-i}),
i.e. the Erdos-Freud shape S u (n+1-S).  Compares s_sym(k,n) with exact s(k,n)."""
import sys, json, time
from ortools.sat.python import cp_model
def s_sym(k, n, tl, workers):
    m = cp_model.CpModel()
    x = [None]+[m.NewBoolVar(f"x{i}") for i in range(1, n+1)]
    for i in range(1, n+1): m.Add(x[i] == x[n+1-i])
    m.Add(sum(x[1:]) == k)
    zs = {}
    for i in range(1, n+1):
        for j in range(i, n+1): zs.setdefault(i+j, []).append((i, j))
    y = {}
    for s, prs in zs.items():
        y[s] = m.NewBoolVar(""); zl = []
        for (i, j) in prs:
            if i == j: zl.append(x[i])
            else:
                z = m.NewBoolVar(""); m.AddImplication(z, x[i]); m.AddImplication(z, x[j]); zl.append(z)
        m.Add(sum(zl) >= y[s])
    m.Add(sum(y.values()) <= k*(k+1)//2)
    m.Maximize(sum(y.values()))
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = tl; sol.parameters.num_workers = workers
    st = sol.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return sol.StatusName(st), None, None, None
    return sol.StatusName(st), int(sol.ObjectiveValue()), int(sol.BestObjectiveBound()), [i for i in range(1, n+1) if sol.Value(x[i])]
if __name__ == "__main__":
    nmax = int(sys.argv[1]); tl = float(sys.argv[2]); out = sys.argv[3]; w = int(sys.argv[4])
    rows = []
    for n in range(4, nmax+1):
        for k in range(2, min(n, int(2.2*n**0.5)+2)+1):
            if k % 2: continue   # symmetric sets with centre not an element have even size (n even => also possible odd); keep all parities below
        for k in range(2, min(n, int(2.2*n**0.5)+2)+1):
            st, v, ub, A = s_sym(k, n, tl, w)
            row = dict(n=n, k=k, status=st, s=v, ub=ub, A=A); rows.append(row); print(json.dumps(row), flush=True)
            json.dump(rows, open(out, "w"))
