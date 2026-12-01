#!/usr/bin/env python3
"""Exact s(k,n) = max |A+A| over k-subsets A of {1..n}  (Pikhurko's s(k,n)); min collisions
col(k,n) = C(k+1,2) - s(k,n).  A+A is the pointwise sumset INCLUDING a+a (same as Finset.add in 840.lean).
CP-SAT model: x_i in {0,1}, z_ij<=x_i,x_j (i<=j), y_s <= sum_{i+j=s} z_ij, maximise sum y_s, sum x = k."""
import sys, json, time
from ortools.sat.python import cp_model

def s_exact(k, n, tl=120, workers=8, hint=None):
    m = cp_model.CpModel()
    x = [None]+[m.NewBoolVar(f"x{i}") for i in range(1, n+1)]
    m.Add(sum(x[1:]) == k)
    zs = {}
    for i in range(1, n+1):
        for j in range(i, n+1):
            zs.setdefault(i+j, []).append((i, j))
    y = {}
    for s, prs in zs.items():
        y[s] = m.NewBoolVar(f"y{s}")
        zl = []
        for (i, j) in prs:
            if i == j:
                zl.append(x[i])
            else:
                z = m.NewBoolVar("")
                m.AddImplication(z, x[i]); m.AddImplication(z, x[j])
                zl.append(z)
        m.Add(sum(zl) >= y[s])
    # symmetry x_i -> x_{n+1-i} preserves |A+A|: break by lexicographic-ish: min element <= n+1-max. (weak) skip.
    m.Add(sum(y.values()) <= k*(k+1)//2)  # trivial cap C(k+1,2): makes Sidon cases provably optimal
    m.Maximize(sum(y.values()))
    m.Add(x[1] == 1)  # WLOG: translate A down so that min A = 1 (|A+A| is translation invariant)
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = tl
    sol.parameters.num_workers = workers
    st = sol.Solve(m)
    A = [i for i in range(1, n+1) if sol.Value(x[i])] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return sol.StatusName(st), int(sol.ObjectiveValue()) if A else None, int(sol.BestObjectiveBound()), A

if __name__ == "__main__":
    nmax = int(sys.argv[1]); tl = float(sys.argv[2]); out = sys.argv[3]; w = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    rows = []
    for n in range(2, nmax+1):
        kmax_try = int(2.2*n**0.5)+2
        for k in range(2, min(n, kmax_try)+1):
            t = time.time()
            st, val, ub, A = s_exact(k, n, tl, w)
            C = k*(k+1)//2
            row = dict(n=n, k=k, status=st, s=val, ub=ub, collisions=(C-val if val is not None else None),
                       col_lb=C-ub, A=A, sec=round(time.time()-t, 2))
            rows.append(row); print(json.dumps(row), flush=True)
            with open(out, "w") as f: json.dump(rows, f)
