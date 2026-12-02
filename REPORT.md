# Erdős Problem #840 (largest quasi-Sidon subset of {1,…,N}) — technical report

Status date: 2026-12-01. Everything below is reproducible from this repository (`scripts/run_all.sh`; see §8).
All Lean files contain no `sorry`, `admit`, new `axiom`, `native_decide` or `bv_decide`; every `#print axioms` output is
`[propext, Classical.choice, Quot.sound]` (see `logs/`).

**Summary.**
1. #840 is **open**. Formalised here: `c ≤ √(400/131) = 1.747408…` (§5.6), obtained by a finite box-smoothing reduction from P. Akhtyamov's Lean-verified `C_{1a} ≥ 131/100` (included unchanged, Apache-2.0); the independent 6-bin proof of `c ≤ √(100/29) = 1.85695…` is kept (§5.2–5.4). The best upper bound explicitly stated in the literature for quasi-Sidon sets that we found is Pikhurko's `1.8639…`; the reduction used in §5.6 is standard (it turns any autoconvolution lower bound `C` into `c ≤ 2/√C`), so no new mathematical idea is claimed. Lower bound `2/√3` (Erdős–Freud).
2. `lean/QuasiSidonBridge.lean` proves `quasiSidon_le_sqrt_400_131 : IsQuasiSidonConstant c → c ≤ √(400/131)`; all three Palomar kernels (Lean, NanoDa, con-ron) accept `Solution` (§5.7).
3. `lean/AutoconvolutionUpper.lean` proves unconditionally, kernel-checked on two toolchains, that every quasi-Sidon constant satisfies `c ≤ √(100/29) = 1.85695…`, which is strictly below Pikhurko's `(1/4 + 1/(π+2)²)^(-1/2) = 1.8639…`, and closes the upstream statement `erdos_840.variants.pikhurko` of `formal-conjectures`.
4. `lean/Erdos840.lean` formalises the Erdős–Freud lower-bound construction and proves unconditionally that `1/√3` is a quasi-Sidon constant, and `2/√3` under an explicit prime-density hypothesis.
5. Computations (exact finite optima, large-scale constructions, binning numerics) are described in §3 and §5.

## 1. Problem statement, status and literature

* **Definition (Erdős–Freud 1991).** `A ⊆ [n]`, `|A| = k`, is *quasi-Sidon* if `|A+A| = (1+o(1))·C(k,2)`; `A+A` includes the sums `a+a`. Let `f(N)` be the size of the largest quasi-Sidon subset of `{1,…,N}`. Problem #840 asks for the largest `c` with `f(N) ~ c√N` along a sequence of sets.
* **Known bounds.** `(2/√3 + o(1))√N ≤ f(N) ≤ (c_P + o(1))√N`, with `2/√3 = 1.1547005…` (Erdős 1981; Erdős–Freud 1991) and `c_P = (1/4 + 1/(π+2)²)^(-1/2) = 1.86394912…` (Pikhurko 2006, Theorem 3, journal p. 2099, recomputed). The constant `1.98` promised by Erdős–Freud was never published (Pikhurko). Erdős–Freud: "On sums of a Sidon-sequence", J. Number Theory 38 (1991) 196–205 (a different 1991 Erdős–Freud paper in Mat. Lapok also exists).
* **Status check (2026-12-01).** The Bloom/teorth problem database lists #840 as `open`; the problem page's statement is unchanged, with no comments or proof claims; the siblings `erdos_freud_lower` and `pikhurko` are classified as known results. A search of OEIS for "quasi-Sidon" gives no hits. Among arXiv papers only Pikhurko, *Dense edge-magic graphs and thin additive bases* (arXiv math/0309029; Discrete Math. 306 (2006) 2097–2107) addresses the problem; no newer quasi-Sidon paper was found. A full-text audit of Pikhurko (journal and arXiv v1), Matolcsi–Vinuesa, Cloninger–Steinerberger, White and Ivanisvili–Xie was done (§5.1); Cilleruelo–Ruzsa–Trujillo, Erdős–Freud (1991) and Erdős (1981) were not read directly.

### Upstream formal statement (`formal-conjectures`, `ErdosProblems/840.lean`)
`IsQuasiSidonConstant c := ∃ A : ℕ → Finset ℕ, (∀ N, A N ⊆ Icc 1 N) ∧ (#(A N)) ~[atTop] c√N ∧ (#(A N + A N)) ~[atTop] C(#(A N), 2)`, with the pointwise `Finset` sumset (it includes `a+a`) and real-valued `~`. `erdos_840 : IsLUB {c | IsQuasiSidonConstant c} erdos_840.answer` (answer `sorry`). Observations from reading the file:
* `c = 0` is handled; `c < 0` is impossible; because `~` is required for *every* `N` (not a limsup), a sequence must work at all scales — this is why the lower bound needs Sidon sets of size `(1−o(1))√M` at every scale (prime density, §4).
* Upstream `erdos_freud_upper` has a complete proof compiling with standard axioms; `erdos_freud_lower` and `pikhurko` are `sorry` upstream (the latter is closed here).
* The docstring of `erdos_freud_lower` silently uses "maximum Sidon set in `[1,M]` has size `~√M`", a prime-gap/PNT-strength input that is not in the pinned Mathlib (which has Bertrand's postulate and Chebyshev bounds only).
No discrepancy between the formal and mathematical statements was found.

## 2. Toolchains and pins

| Component | Version |
|---|---|
| formal-conjectures pin | Lean `v4.35.0-rc2`, Mathlib `0653561`, formal-conjectures `6adcbe1` |
| Second toolchain | Lean `v4.33.1` with Mathlib/formal-conjectures checkout |
| Checkers | one script per toolchain: elaborate a single file, fail on errors/`sorry`/non-standard axioms, print `#print axioms` |
| Bridges | `lake env` of the validator checkout plus an extra `LEAN_PATH`; upstream `840.lean` has no prebuilt `.olean` in either environment, so it is compiled first (`scripts/autoconv/bridge.sh`) |

## 3. Computation

All outputs are real runs; logs are in `data/` and `logs/`.

**Exact finite optima** (`scripts/exact_s.py`, OR-Tools CP-SAT, 5 workers; `s(k,n) = max|A+A|`, `col(k,n) = C(k+1,2) − s(k,n)`; WLOG `min A = 1`): complete for `n ≤ 32`, `k ≤ ⌊2.2√n⌋+2`; 96% of the 276 instances proven OPTIMAL (the other 12, `k = 8,9` at `n = 27…32`, are time-limit upper bounds, marked `*`).
* **Cross-check against OEIS.** The CP-SAT maximum Sidon size in `[1,n]` for `n = 2…33` equals OEIS A143824 and the Golomb-ruler lengths A003022 (`m` marks need `n ≥ L_m+1`, `L = 1,3,6,11,17,25,34`): 0 mismatches (`data/analysis.txt`). Non-existence of 8 marks for `n = 27…33` is not re-proved by this run (time limit); only A003022 certifies it.
* Example exact values (minimum collisions): `n = 24`: `k = 7:1, 8:3, 9:6, 10:12, 11:20, 12:31`; `n = 30`: `k = 8:1*, 10:6, 12:21, 14:46`.
* The reflection-symmetric optimum `S ∪ (n+1−S)` equals the global optimum in only 115 of 205 proven pairs (`scripts/exact_sym.py`), so the Erdős–Freud shape is not exactly optimal at tiny `n`. Finite-`n` data (`c = k/√n` between 1.2 and 1.9) is dominated by lower-order terms; no asymptotics are read from it.

**Large-scale structured constructions** (`scripts/constructions.py`; exact `|A+A|`, Bose–Chowla Sidon sets, `q = 101, 401, 1009`; the Sidon property is asserted):
* Erdős–Freud `B ∪ (T−B)`, `B ⊂ [1,M]` Sidon, `T = 3M`: for `q = 1009`, `c = 1.1547`, `|A+A| = C(k,2) + |B| + 1` exactly, collision fraction `κ = 5·10⁻⁴` (a single popular sum `T`). This reproduces `2/√3`.
* Shrinking `T < 3M` raises `c` at a cubic cost in collisions: `q = 1009`: `T/M = 2.8: c = 1.195, κ = 1.3·10⁻³; 2.6: c = 1.240, κ = 0.007; 2.4: c = 1.291, κ = 0.021; 2.0: c = 1.41, κ = 0.087; 1.0: c = 2.0, κ = 0.35`. Forcing `κ → 0` forces `T/M → 3`; the limit constant of this family is exactly `2/√3`.
* **Single-element saturation** (`scripts/saturation.py`): for the Erdős–Freud set (`q = 401`, `k = 802`), adding any one element costs on average `0.41·k` new collisions; only 478 of 481 160 positions (0.1%) cost less than `0.1k`.
* Simulated annealing (`scripts/anneal.py`, `N = 600`) did not reliably beat the Erdős–Freud family and is too weak to be evidence either way (kept for transparency in `data/anneal_N600.json`).
* Modular/affine-lift templates analysed on paper (not claimed from computation): lifting a Singer/Bose Sidon set `S ⊂ ℤ_m` to an interval of length `L` gives efficiency `2/L`; unions with translates `B+t` violate the Sidon property (`b+(b'+t) = b'+(b+t)`, `κ ≈ 1/2`); unions with multiplier images collide at a Poisson rate; only reflection `c−B` keeps cross-sums injective, which is Erdős–Freud.

**Conclusion of the computations:** no improvement of the lower bound `2/√3` was found, and the data explain why the Erdős–Freud construction is locally rigid.

## 4. Formal results: Erdős–Freud lower bound (`lean/Erdos840.lean`)

Namespace `Erdos840Sprint` (the namespace name is kept so that the file stays byte-identical to the kernel-checked original). sha256 `a5c1af76…2847d`.
* `lean_check_cio` (Lean `v4.35.0-rc2`): **ACCEPTED**, 35 s (`logs/Erdos840.cio.log`). `lean_check` (Lean `v4.33.1`): **ACCEPTED** (`logs/Erdos840.v4331.log`).
* `lean/Bridge840.lean` imports the real upstream `840.lean` and proves `Erdos840.IsQuasiSidonConstant c ↔ Erdos840Sprint.IsQuasiSidonConstant c := Iff.rfl`, then transports the results to the upstream predicate (`logs/Bridge840.log`): `bridge_freud_lower_of_primeGap`, `bridge_one_div_sqrt3` and upstream `erdos_freud_upper` all use standard axioms; upstream `erdos_freud_lower` still shows `sorryAx` (expected, upstream is not edited).

Theorems:
1. `IsSidon.card_add_ge`: Sidon `B` ⇒ `|B|² − |B| ≤ 2|B+B|`. `card_add_self_le`: `|A+A| ≤ C(|A|+1, 2)`.
2. `efSet_card_and_sub`, `efSet_card_add_ge`: Sidon `B ⊆ [1,M]`, `3M ≤ N`, `A = B ∪ (N−B)` ⇒ `A ⊆ [1,N]`, `|A| = 2|B|`, `2|B|² − 2|B| ≤ |A+A|` (the Erdős–Freud mechanism: disjointness of the sum blocks and injectivity of `(b,b') ↦ b + (N−b')` on off-diagonal pairs).
3. Ruzsa's Sidon set from scratch (Chinese remainder theorem and a generator of `(ZMod p)ˣ`): `ruzsaSet_sidon`, `ruzsaSet_card` (`= p−1`), `ruzsaSet_sub` (`⊆ [1, p(p−1)]`).
4. `quasiSidon_of_sidonDensity`: if for every `ε > 0` and all large `M` there is a Sidon set in `[1,M]` of size `≥ (1−ε)σ√M`, then `IsQuasiSidonConstant (2σ/√3)`.
5. **Unconditional:** `sidonDensity_half` (Bertrand + Ruzsa) ⇒ `quasiSidon_one_div_sqrt3 : IsQuasiSidonConstant (1/√3)`.
6. `erdos_freud_lower_of_primeGap (h : PrimeGapHyp) : IsQuasiSidonConstant (2/√3)` — the statement of `erdos_840.variants.erdos_freud_lower` assuming only `PrimeGapHyp := ∀ δ > 0, ∀ᶠ x, ∃ p prime, x < p ≤ (1+δ)x`, a prime-number-theorem consequence not available in the pinned Mathlib. The hypothesis is an explicit theorem argument, not an axiom. Also `erdos_freud_lower_of_sidonDensity (h : SidonDensity 1)`.

## 5. Upper bound by finite binning (`lean/AutoconvolutionUpper.lean`)

### 5.1 Relation to the literature
* **Pikhurko 2006** (O. Pikhurko, "Dense edge-magic graphs and thin additive bases", Discrete Math. 306 (2006) 2097–2107; arXiv:math/0309029, v1 2003) proves in Theorem 2 (journal p. 2098) `s(k,n) ≤ n + k²(1/4 − 1/(π+2)² + o(1))`, `s(k,n) = max|A+A|` over `k`-subsets of `[n]`, via Theorem 8 in §4 (p. 2101), a modification of Moser's generating-function/Fourier method; Theorem 3 (p. 2099) gives quasi-Sidon `|A| ≤ 1.863…√n`. The words "autoconvolution"/"convolution" do not appear in the paper.
* **Observation (the repository author's, not Pikhurko's):** the Cilleruelo–Ruzsa–Trujillo lower bound for the Sidon autoconvolution constant, `C ≥ 1.151` (as tabulated by Cloninger–Steinerberger; CRT's own text was not read), is numerically equal to `1 + 4/(π+2)² = 1.1513`, and `2/√1.1513 = 1.86395` equals Pikhurko's constant, so his bound has the form `c ≤ 2/√C`. That CRT's constant has exactly this closed form is an inference from the numerical coincidence, not read from CRT.
* **Autoconvolution constant** (`‖f*f‖_∞ ≥ C (∫f)²`, `f ≥ 0` on `[−1/4, 1/4]`), lower bounds: Cilleruelo–Ruzsa–Trujillo 1.151 (as tabulated by Cloninger–Steinerberger); Martin–O'Bryant 1.183, then 1.263; Matolcsi–Vinuesa, "Improved bounds on the supremum of autoconvolutions", J. Math. Anal. Appl. 372 (2010) 439–447 (arXiv:0907.1379), Theorem 3.2: 1.2748, with upper bound 1.5098; Cloninger–Steinerberger, "On suprema of autoconvolutions with an application to Sidon sets", Proc. AMS 145 (2017) 3191–3200 (arXiv:1403.7988): 1.28 (computer-assisted); Ivanisvili–Xie, "Grokability in five inequalities", arXiv:2605.05193 (2026), Theorem 5: 1.2802 (a refinement of the error term in Cloninger–Steinerberger's Lemma 3); further 2026 claims (1.292, Piterbarg–Bajaj–Vincent, GitHub preprint; 1.30/1.31/1.3113, Lean-formalised preprints; 1.337, hexagonmath.org 2611.00395) are unrefereed and not relied on; upper bounds ≈ 1.5027. E. P. White, "An almost-tight L² autoconvolution inequality" (arXiv:2210.16437, 2022; published as "An optimal L² autoconvolution inequality", Canad. Math. Bull. 2023), treats the **L²** constant (`0.574635728 ≤ μ₂² ≤ 0.574643711`); the L^∞ bound it implies by `‖f*f‖_∞ ≥ ‖f*f‖₂²/‖f*f‖₁` is `C ≥ 1.1493`, weaker than CRT's 1.151, so White's result gives **no** improvement for quasi-Sidon sets.
* **Method attribution.** The certificate's mechanism (bin masses, windows of bin-sums, the pigeonhole bound `‖h‖_∞ ≥ |I|⁻¹∫_I|h|`, and a search over bin masses) is the Cloninger–Steinerberger scheme (arXiv:1403.7988, §1–2, Lemma 3). The certificate here adapts that relaxation to quasi-Sidon sets in a finite, measure-free form; no originality is claimed for the scheme.
* **Novelty caveat.** No paper, preprint, problem page or `formal-conjectures` item (2006–2026) was found that states a quasi-Sidon upper bound below `1.8639…`; the Matolcsi–Vinuesa, Cloninger–Steinerberger, White and Ivanisvili–Xie full texts never mention quasi-Sidon sets, Pikhurko or Erdős–Freud. This is absence-of-evidence from searches. However, the published autoconvolution bounds together with the weak-limit step below give `c ≲ 1.768`, which is **stronger** than `√(100/29)`. The formal bound `1.857` is therefore **not claimed as a research-level improvement**; it is new only in the weak sense that it beats the explicitly published quasi-Sidon constant by an elementary, kernel-checked argument.
* **Unformalised extrapolation.** A weak-limit argument (`μ_N = N^{-1/2} Σ_{a∈A} δ_{a/N}`; every sum has multiplicity `r(s)` with `Σ(r(s)−1) = C(k+1,2) − |A+A| = o(k²)`, so `(μ_N*μ_N)(I) ≤ 2|I| + o(1)`; weak limits satisfy `μ*μ ≤ 2·Leb`) followed by rescaling would give `c ≤ 2/√C` for any published `C`; with `C = 1.28` this would be `c ≤ 1.7678` (`1.7714` with 1.2748). This weak-limit step is not formalised; §5.6 replaces it by a finite box-smoothing argument that is formalised. The same relaxation with the Matolcsi–Vinuesa function (`C ≤ 1.5098`) only rules out ideal-tiling constructions above `2/√1.5098 = 1.6277`.

### 5.2 The measure-free finite reduction (exact normalisation)
Let `A ⊆ [1,N]`, `k = |A|`, `h = ⌈N/M⌉`, bins `J_i = (ih, (i+1)h]`, `a_i = |A ∩ J_i|/k`. A window of `W` consecutive bin-sums (`s ≤ i+j < s+W`) lands in `(W+1)h` consecutive integers; the ordered pairs of `A` landing there number at most `2((W+1)h + E)`, with `E = C(k+1,2) − |A+A|` (Lean: `pairs_le`). For quasi-Sidon sets `E = o(k²)` and `k² ~ c²N`, so `(M/(W+1))·Σ_window a_i a_j ≤ 2/c² + o(1)` for every window.

If `Cert M κ` holds — **for every probability vector `a` on `M` bins some window has `(M/(W+1))·Σ_window a_i a_j ≥ κ`** — then `κ c² ≤ 2`, i.e. `c ≤ √(2/κ)`. Taking `κ = C/2` gives `c ≤ 2/√C`. Sanity checks: uniform `a` gives `κ = 1`; the trivial `κ = 1/2` gives `c ≤ 2`; Pikhurko corresponds to `κ = 0.5757`; Cloninger–Steinerberger to `κ = 0.64`.

A single mixture of windows with `a`-independent weights is stuck at the trivial `κ = 1/2` for every `M` (point masses `a = e_i`). The certificate is a min–max over `a` and needs case analysis, i.e. branch-and-bound over the simplex.

### 5.3 Numerics (`scripts/autoconv/`)
* `minmax.py`: heuristic multistart SLSQP value `κ*(M) = min_a max_w (M/(W+1))·Q_w(a)` (an upper estimate of what any certificate can reach): `M = 5: 0.5710, 6: 0.5853, 7: 0.5977, 8: 0.6003, 9: 0.6110, 10: 0.6124, 12: 0.6217, 16: 0.6359`, giving best-possible `c ≤ √(2/κ*)` of `1.8716, 1.8486, 1.8293, 1.8253, 1.8092, 1.8072, 1.7936, 1.7735`. Hence `M = 6` is the smallest `M` that can beat `1.8639`; `M = 5` cannot.
* **Branch-and-bound tree sizes** (number of leaves; root = full simplex; dyadic bisection of the widest coordinate; "C" = 2κ):
  * naive box bound (`Σ l_i l_j`): `M = 5, κ = .56`: 3.3·10⁵; `M = 6, κ = .5757` (C = 1.1513): 1.5·10⁷; `κ = .575`: 1.35·10⁷; `κ = .56`: 3.0·10⁶ — too large for a kernel proof.
  * **LP/McCormick leaf bound** (`a_i a_j ≥ l_i a_j + l_j a_i − l_i l_j`, optimal window mixture by LP; `bb_lp.py`, `bb_lp2.py`): `M = 5, κ = .56`: 618; `M = 6`: κ = .55: 1 322, .57: 2 936, **.5757: 3 937**, .578: 4 494, .582: 6 234; `M = 7`: κ = .58 (C = 1.16): 14 582, .59: 26 985; `M = 8`: .58: 50 894, .59: 88 007, **κ = .60 (C = 1.20): 193 300** (completed; `c ≤ 1.8257`).
  * **C = 1.25 (κ = .625) and C = 1.275 (κ = .6375) were not completed.** `M = 12, 16` at κ = .625 and `M = 16` at .6375 had more than 1.9·10⁵ / 1.1·10⁵ leaves unfinished after 25 minutes (stopped); `M = 10, 12` at κ = .60 had > 2.4·10⁵, > 1.9·10⁵ unfinished. Since `κ*(16) ≈ 0.636`, κ = .6375 is not reachable with `M ≤ 16` windows at all. Logs: `logs/search/`. These counts make `C ≥ 1.20` impractical for the Lean kernel with the present checker.
  * For the certificate actually formalised (`M = 6`, `κ = 29/50`, untightened box leaf format): **7 252 certified leaves + 1 963 empty boxes, 9 214 splits, depth 35**; generation about 25–30 s (`scripts/autoconv/gen_cert.py`).
* `gen_cert.py` rounds LP duals to integer window weights `λ` and re-checks every leaf in exact integer arithmetic with the same formula as Lean, at scale `D = 2^50`.

### 5.4 Lean development
File `lean/AutoconvolutionUpper.lean` (280 608 bytes, sha256 `39ad01b2c66195d9289d4c365ca848c0e24179288e90d6168798572effcf49e0`), namespace `Erdos840AC`; `IsQuasiSidonConstant` is a verbatim copy of the upstream definition. The finite check is `decide +kernel` (kernel reduction, standard axioms only).
* Counting: `binCount`, `sum_bins`, `pairs_le` (pairs-in-window vs sumset, via `Sym2`/fibre counting), `card_add_self_le`, `ev_ineq`.
* **`quasiSidon_le_of_cert : 0 < M → 0 < κ → Cert M κ → IsQuasiSidonConstant c → c ≤ √(2/κ)`** (limit argument: `k²/N → c²`, `|A+A|/N → c²/2`, `k/N → 0`).
* Reflective checker: `Bf, Gf, Kf, rhsF, leafOK` (McCormick + LP-dual multiplier for `Σa = 1`, exact ℤ arithmetic), `chk` over a preorder ℕ token stream (`0` empty box, `1` leaf followed by `j0, n` and `(s+16W, weight)` pairs, `2 idx` reference, `i+3` split coordinate `i`; fuel 64), `lower_bound_real`, `agg_Bf`, `leaf_sound`, **`chk_sound`**, `cert_of_forest`.
* **`cert6 : Cert 6 (29/50)`**: 42 sub-box theorems `cert6_sub0 … cert6_sub41` (each `decide +kernel`, about 6–17 s) plus a top tree of 853 tokens. The sub-box split is needed because a single `decide +kernel` over the whole 18 429-token tree used more than 7 GB extra and was OOM-killed (rc 137); the forest form peaks at about 7.8 GB RSS in total (about 6.3 GB of which is Mathlib's memory-mapped import).
* **`quasiSidon_le_sqrt_100_29 : IsQuasiSidonConstant c → c ≤ √(100/29)`** (`= 1.85695…`, i.e. `2/√1.16`, `κ = 29/50`).
* **`quasiSidon_le_pikhurko : IsQuasiSidonConstant c → c ≤ (1/4 + 1/(π+2)²)^(-1/2)`**, derived from the above with `Real.pi_gt_three` (`1/(π+2)² ≤ 1/25`, so `1/4 + 1/(π+2)² ≤ 29/100`).
* Checks (each accepted):
  * Lean `v4.35.0-rc2`: **ACCEPTED**, 414 s elapsed (`logs/AutoconvolutionUpper.cio.log`).
  * Lean `v4.33.1`: **ACCEPTED**, 399 s wall (`logs/AutoconvolutionUpper.v4331.log`).
  * `#print axioms` for `pairs_le, quasiSidon_le_of_cert, chk_sound, cert_of_forest, cert6, quasiSidon_le_sqrt_100_29, quasiSidon_le_pikhurko`: all `[propext, Classical.choice, Quot.sound]`.
* **Reproducibility of the certificate.** `gen_cert.py 6 29 50 0.5805` → `mkforest.py … cert6 … 700 60` → `assemble.py` regenerates `lean/AutoconvolutionUpper.lean` **byte-for-byte** (checked with `cmp`); the hand-written parts are in `scripts/autoconv/lean_parts/`.
* **Honest caveat on time.** A target of under 90 s was **not** achieved: about 25–30 s of the ≈ 400 s is elaboration of the general theory; the remaining ≈ 360 s is kernel time for the 42 sub-box checks (≈ 20 ms per tree node). A smaller constant could not help enough: `M = 5` cannot beat 1.8639 at all, and `M = 6, κ = .5757` still has ≈ 8 000 leaves. Optimising the checker's constant factor, or a stronger leaf relaxation, is the lever, not the constant.

### 5.5 Bridge to the upstream statement
`lean/Bridge840AC.lean` imports the real upstream `FormalConjectures.ErdosProblems.«840»` and the compiled `AutoconvolutionUpper` module (`scripts/autoconv/bridge.sh`; log `logs/Bridge840AC.log`, `olean_rc=0`):
* `Erdos840.IsQuasiSidonConstant c ↔ Erdos840AC.IsQuasiSidonConstant c := Iff.rfl`.
* `bridge_le_sqrt_100_29`, and **`pikhurko_closed (c) (hc : Erdos840.IsQuasiSidonConstant c) : c ≤ (1/4 + 1/(π+2)^2)^(-(1:ℝ)/2)`**, exactly the statement of upstream `Erdos840.erdos_840.variants.pikhurko` (an `example` assigns the upstream `sorry` theorem to that very type, confirming identity of statements). The two bridge theorems print `[propext, Classical.choice, Quot.sound]`; upstream `pikhurko` itself still prints `sorryAx` since upstream is not edited.

**Result:** `c ≤ 1.8639` is proved unconditionally in Lean, and strictly improved to `c ≤ √(100/29) = 1.85695…` (improvement ≈ 0.007). The tools are standard (binning plus Cauchy–Schwarz-type windows); see the novelty caveat in §5.1.

### 5.6 Strengthening to `c ≤ √(400/131)` (`lean/QuasiSidonBridge.lean`)
**Input.** `lean/C1aLowerBound/Defs.lean` and `lean/C1aLowerBound/Proof.lean` are P. Akhtyamov's files from `https://github.com/akhtyamovpavel/c1a-lower-bound-lean4` at commit `bcfd228e54ad67c5ab209a35ae24dfb439bf69b5` (Apache-2.0; same Lean `v4.35.0-rc2` / Mathlib `0653561` pins; Palomar entry PALOMAR-2026-11-27-000088 v2), copied byte-for-byte (checked with `cmp`). They prove `C1aLower.C1a_ge_131_div_100 : 131/100 ≤ Constant1a.C1a` and the normalised form used here,
`normalized_bound_131_div_100 : ∀ h, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, 1/4 < |x| → h x = 0) → MemLp h 2 → Integrable h → ∫ h = 1 → ∀ M, (∀ t ∈ [-1/2, 1/2], ∫ h(t−x) h(x) dx ≤ M) → 131/100 ≤ M`.
`#print axioms C1aLower.C1a_ge_131_div_100`: `[propext, Classical.choice, Quot.sound]`; the module builds in 39 s.

**Finite reduction.** Let `A ⊆ [1,N]`, `k = |A| ≥ 1`, `D = k² + k − 2|A+A| ≥ 0` (twice the number of coincidences among the sums `a+b`, `a ≤ b`), `L ≥ 1` an integer, `σ = 1/(2(N+L))`, `ℓ = Lσ`, and `g = Σ_{a∈A} 1_{[aσ − 1/4 − σ, aσ − 1/4 − σ + ℓ]}`, which is supported in `[−1/4, 1/4]` and has `∫g = kℓ`.
* `integral_pair`: the overlap of two boxes, `∫ 1_{I_p}(t−x) 1_{I_q}(x) dx`, equals `tent ℓ (t − α_p − α_q)` and so depends only on `p + q` (translation invariance of Lebesgue measure); `0 ≤ tent ≤ ℓ`.
* `sum_pairs_le`: for any `G : ℕ → [0, ℓ]`, `Σ_{(p,q)∈A×A} G(p+q) ≤ 2 Σ_{n∈A+A} G(n) + ℓ·D` (ordered pairs → `Sym2` with fibres of size ≤ 2 → fibres over `A+A`, each sum with `r` representations costing `G(n) + (r−1)ℓ`).
* `sum_tent_le`: tents at distinct integer positions overlap with multiplicity at most `L+1` (`card_window_le`: at most `L+1` naturals lie in an interval of length `L`), so `Σ_{n∈S} tent ℓ (s − nσ) ≤ ℓ(L+1)` for every finite `S ⊆ ℕ`.
* Hence `∫ g(t−x) g(x) dx ≤ ℓ(2(L+1) + D)` for every `t`; applying `normalized_bound_131_div_100` to `h = g/(kℓ)` gives **`box_ineq : (131/100)·k²·L ≤ 2(N+L)·(2(L+1) + D)`**.
* `ev_box` (with `L = ⌊N/M⌋ + 1`): `(131/100) k² ≤ 4(N + N/M + M + 2) + 2(M+1)·D`.
* `reduction_box`: along a quasi-Sidon sequence `k²/N → c²`, `k/N → 0`, `|A+A|/N → c²/2`, so `D/N → 0` and `(131/100) c² ≤ 4(1 + 1/M)` for every `M ≥ 1`.
* **`quasiSidon_le_sqrt_400_131 : IsQuasiSidonConstant c → c ≤ √(400/131)`** (`M → ∞`; `√(400/131) = 2/√1.31 = 1.7474081…`).

Only finitely many indicator functions of intervals are integrated; there is no compactness, weak-limit or measure-theoretic approximation step. `lean/QuasiSidonBridge.lean` has 522 lines, builds in about 11 s, and `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `box_ineq` and `quasiSidon_le_sqrt_400_131`.

**Relation to the literature.** The smoothing reduction is the standard route from autoconvolution bounds to Sidon-type bounds (Cloninger–Steinerberger §1; cf. the weak-limit form in §5.1); here it is made finite. The constant `√(400/131)` is exactly what it yields from `C_{1a} ≥ 1.31`; the best *published* `C_{1a}` bounds (`1.2802`, Ivanisvili–Xie; `1.292`, Piterbarg–Bajaj–Vincent, GitHub preprint) would give `1.7677` and `1.7596`. Akhtyamov's `1.31` is machine-checked (and re-checked here by three kernels) but, as far as we know, not peer-reviewed. We did not find `√(400/131)` (or `1.7474`) stated for quasi-Sidon sets elsewhere; this is absence-of-evidence from searches.

### 5.7 Palomar kernel verification of the `palomar-1747` package
`Challenge.lean` (Mathlib imports only) states `quasiSidon_le_sqrt_400_131`, `quasiSidon_le_sqrt_100_29` and `erdos_840.variants.pikhurko`; `Solution.lean` proves the first from `QuasiSidonBridge` and the other two from `AutoconvolutionUpper` (independent of the `C_{1a}` input). Results (Lean `v4.35.0-rc2`, Mathlib `0653561`; logs in `logs/palomar-1747/`):
* `lake build` (whole project, 8 940 jobs): success, 425 s wall on an 8-core / 16 GB machine (mostly the 6-bin certificate; `C1aLowerBound.Proof` 39 s, `QuasiSidonBridge` 11 s). `#print axioms` for `Erdos840.quasiSidon_le_sqrt_400_131`, `Erdos840.quasiSidon_le_sqrt_100_29`, `Erdos840.erdos_840.variants.pikhurko`, `QuasiSidonBridge.box_ineq`, `C1aLower.normalized_bound_131_div_100`, `C1aLower.C1a_ge_131_div_100`: all `[propext, Classical.choice, Quot.sound]`.
* **Lean kernel** and **NanoDa** (`lake comparator`, statement match against `Challenge` plus replay; toolchain-bundled `nanoda_bin`): "nanoda kernel accepts the solution", "Lean default kernel accepts the solution", "Your solution is okay!" — rc 0, 490 s wall for the whole comparator run (build replay, export, both kernels).
* **con-ron** (toolchain-bundled, sha256 `4e5616d9…acef`, `--verified --jobs=4`) on the `leanexport` stream of `Solution` with the same roots as `lake comparator` (sha256 `e0b3dab0…4769`, 42 780 records): "accepted 42750 declarations (--verified)" — rc 0, 156 s wall, peak RSS 9 826 MiB (run on a 32-thread / 62 GB machine under a 32 GB memory cap; on the 16 GB machine con-ron is OOM-killed, as for the earlier package). Keeping the 6-bin certificate alongside the `C_{1a}` proof therefore costs no extra memory relative to the earlier `palomar-prep` con-ron run (10 927 MiB).
* **Lake target split and re-verification** (`logs/palomar-1747/lakesplit.log`). The proof sources are now three Lake libraries: `QuasiSidon1747` (`QuasiSidonBridge`, `C1aLowerBound.*`), `AutoconvolutionCert` (`AutoconvolutionUpper`) and `Erdos840Lower` (`Erdos840`); `Challenge`, `Solution` and `comparator.json` are unchanged. After an edit to `QuasiSidonBridge.lean`, `lake build QuasiSidon1747` takes 19 s wall (8 934 jobs; the certificate is not in its build graph), and rebuilding `Solution` after an edit to `Solution.lean` takes 8 s, against 397 s for a full `lake build` that recompiles `AutoconvolutionUpper` (392 s). After one-line header-comment edits to `AutoconvolutionUpper.lean` and `Erdos840.lean`, `lake comparator` again reports both kernels accepting (rc 0, 487 s wall), the `leanexport` stream of `Solution` is byte-identical (sha256 `e0b3dab0…4769`), and con-ron accepts it again (rc 0, 143 s wall, peak RSS 11 576 MiB, same 32 GB cap).

## 6. Verdict
* No improvement of the lower bound `2/√3`.
* Formalisation milestones: the Erdős–Freud construction, the Ruzsa Sidon set, the exact transfer to the upstream predicate, an unconditional `1/√3`, `erdos_freud_lower` reduced to one named prime-density hypothesis, and an unconditional `c ≤ √(100/29)` that closes upstream `pikhurko`, on the two toolchains.
* An unconditional `c ≤ √(400/131) = 1.747408…`, by a finite reduction to P. Akhtyamov's Lean-verified `C_{1a} ≥ 131/100` (§5.6).
* #840 remains open: `2/√3 ≤ c ≤ √(400/131)`.

## 7. Next steps
1. Reduce kernel cost per node (materialise `B` once per leaf, `List` folds instead of `Finset.sum`, `Nat`-only arithmetic via offset encoding); this would allow `M = 7, 8` (κ = .59/.60, `c ≤ 1.841 / 1.826`, 27 k / 193 k leaves).
2. A stronger leaf relaxation (SDP / second-order cone instead of McCormick) to shrink the trees; `C = 1.25` would need `M ≈ 14–16`.
3. Done in finite form (§5.6): any Lean-verified lower bound `C` for `C_{1a}` in the normalised form now gives `c ≤ 2/√C` by re-running `box_ineq` with `C` in place of `131/100`.
4. Independent expert review of `lean/QuasiSidonBridge.lean`'s informal account and of the input `C_{1a} ≥ 131/100`.
5. Discharge `PrimeGapHyp` (needs the prime number theorem, or Chebyshev bounds with limit) to make `erdos_freud_lower` unconditional.
6. Computation: settle `k = 8`, `n = 27…33`, extend exact `s(k,n)` with a stronger model, and test multi-centre templates `A = ∪ (c_j ± S_j)` with `S_j` subsets of one Bose set, measuring `κ` at `q ~ 10³`.

## 8. Files and reproduction
Palomar packaging: every `.lean` file now carries the Lean module-system header (`module`, `public import`, `@[expose] public section`); the sha256 values quoted in §4 and §5.4 and the logs in `logs/` refer to the sources before this header change (commit `4051f01202ecbd5db3cdfda571a6ec681f910ac6`). The root `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` form the Palomar submission layout.
```
README.md  REPORT.md  NOTICE  LICENSE  SHA256SUMS.txt
lean/      Erdos840.lean  Bridge840.lean  AutoconvolutionUpper.lean  Bridge840AC.lean  QuasiSidonBridge.lean
           C1aLowerBound/Defs.lean  C1aLowerBound/Proof.lean   (P. Akhtyamov, Apache-2.0, unchanged)
logs/      six Lean-check logs; logs/search/  branch-and-bound tree-size runs; logs/palomar-1747/  Palomar kernel runs (§5.7)
scripts/   run_all.sh  analyze.py anneal.py constructions.py exact_s.py exact_sym.py saturation.py
           autoconv/  minmax.py bb.cpp bb_lp.py bb_lp2.py gen_cert.py mkforest.py assemble.py bridge.sh lean_parts/
data/      analysis.txt  exact_s.json/.log  exact_sym.json/.log  constructions.log  saturation.log  anneal_N600.json
```
`./scripts/run_all.sh` runs the fast computations and, when `LEAN_CHECK_CIO` / `LEAN_CHECK` / `VALIDATOR_DIR` / `FC_840` are set, the Lean checks; `--full` also redoes the roughly one-hour CP-SAT runs and the certificate regeneration.
Each AutoconvolutionUpper check takes about 7 minutes and about 8 GB RAM. `sha256sum -c SHA256SUMS.txt` verifies the committed files.
