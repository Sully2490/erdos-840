#!/usr/bin/env python3
"""certs/*.json (preorder tree tokens) -> forest: top tree with refs + separately verified subtrees; emit Lean fragment.
usage: mkforest.py cert.json name out.frag [maxsub=900] [minsub=60]"""
import sys, json
d = json.load(open(sys.argv[1])); name = sys.argv[2]
T = int(sys.argv[4]) if len(sys.argv) > 4 else 900; TMIN = int(sys.argv[5]) if len(sys.argv) > 5 else 60
M, p, q, E = d['M'], d['p'], d['q'], d['E']; D = 1 << E
toks = d['toks']
def enc(t):
    if t[0] == 'empty': return [0]
    if t[0] == 'split': return [t[1]+3]
    lam = t[1]; out = [1, t[2], len(lam)]
    for (k, w, lw) in lam: out += [k + 16*w, lw]
    return out
# parse tree: node = (start,end) ; compute subtree token counts
n = len(toks); size = [0]*n; kids = {}
def parse(pos):
    t = toks[pos]
    if t[0] != 'split': size[pos] = 1; return pos+1
    e1 = parse(pos+1); e2 = parse(e1); size[pos] = 1 + size[pos+1] + size[e1]; kids[pos] = (pos+1, e1); return e2
parse(0)
top = []; refs = []
def emit(pos, L, U):
    t = toks[pos]
    if t[0] != 'split':
        top.extend(enc(t)); return
    if size[pos] <= T and size[pos] >= TMIN:
        refs.append((L, U, pos)); top.extend([2, len(refs)-1]); return
    i = t[1]; mid = (L[i]+U[i])//2
    top.append(i+3)
    c1, c2 = kids[pos]
    U2 = list(U); U2[i] = mid; emit(c1, L, U2)
    L2 = list(L); L2[i] = mid; emit(c2, L2, U)
emit(0, [0]*M, [D]*M)
def subtoks(pos):
    out = []; stack = [pos]
    # preorder slice: tokens pos .. pos+size-1 contiguous
    for t in toks[pos:pos+size[pos]]: out += enc(t)
    return out
# NB: refs inside subtrees are not used (sub trees contain only inline tokens)
lines = []
def listlit(xs): return "[" + ", ".join(map(str, xs)) + "]"
CH = 1200
def chunked(prefix, stream):
    names = []
    for i in range(0, len(stream), CH):
        nm = f"{prefix}_c{i//CH}"; lines.append(f"def {nm} : List ℕ := {listlit(stream[i:i+CH])}"); names.append(nm)
    if not names: lines.append(f"def {prefix} : List ℕ := []"); return
    lines.append(f"def {prefix} : List ℕ := " + " ++ ".join(names))
chunked(f"{name}_top", top)
for k, (L, U, pos) in enumerate(refs):
    chunked(f"{name}_s{k}t", subtoks(pos))
    lines.append(f"def {name}_s{k} : List ℤ × List ℤ × List ℕ := ({listlit(L)}, {listlit(U)}, {name}_s{k}t)")
lines.append(f"def {name}_tab : List (List ℤ × List ℤ × List ℕ) := [" + ", ".join(f"{name}_s{k}" for k in range(len(refs))) + "]")
for k in range(len(refs)):
    lines.append(f"theorem {name}_sub{k} : subCheck {M} (2 ^ {E}) {p} {q} {name}_s{k} = true := by decide +kernel")
cases = " | ".join("rfl" for _ in refs)
lines.append(f"""
theorem {name}_all_sub : ∀ x ∈ {name}_tab, subCheck {M} (2 ^ {E}) {p} {q} x = true := by
  intro x hx
  simp only [{name}_tab, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with {" | ".join("rfl" for _ in refs)}
  exacts [{", ".join(f"{name}_sub{k}" for k in range(len(refs)))}]

/-- **Certificate**: for every probability vector on {M} bins some window of consecutive bin-sums has
`{p}/{q} · (W+1) ≤ {M} · Σ_window a_i a_j`.  Reflective branch-and-bound over the simplex: top tree of
{len(top)} tokens plus {len(refs)} separately kernel-checked sub-boxes ({sum(size[r[2]] for r in refs)} tree nodes in the sub-boxes). -/
theorem {name} : Cert {M} (({p} : ℤ) / ({q} : ℤ) : ℝ) := by
  refine cert_of_forest (D := 2 ^ {E}) (p := {p}) (q := {q}) (by norm_num) (by norm_num) {name}_tab
    {name}_all_sub {name}_top ?_
  decide +kernel
""")
open(sys.argv[3], 'w').write("\n".join(lines)+"\n")
print(f"top tokens={len(top)} refs={len(refs)} sub-tree tokens={sum(size[r[2]] for r in refs)} total tree tokens={n}")
