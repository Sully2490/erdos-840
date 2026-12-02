# Erdős Problem #840: quasi-Sidon sets

**Problem.** A set \(A\subseteq\{1,\dots,N\}\) with \(|A|=k\) is *quasi-Sidon* if

\[
|A+A| = (1+o(1))\binom{k}{2},
\]

where \(A+A=\{a+b : a,b\in A\}\) includes the sums \(a+a\). Let \(f(N)\) be the size of the largest quasi-Sidon subset of \(\{1,\dots,N\}\). Erdős and Freud asked for the largest constant \(c\) with \(f(N)\sim c\sqrt N\). In the Lean formulation of Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`Erdos840.erdos_840`), a number \(c\) is a *quasi-Sidon constant* (`IsQuasiSidonConstant c`) if there are sets \(A_N\subseteq[1,N]\) with \(\#A_N\sim c\sqrt N\) and \(\#(A_N+A_N)\sim\binom{\#A_N}{2}\), and the problem asks for the least upper bound of these constants.

**Status.** This problem **remains open.** As of 1 December 2026 it is listed as open on [erdosproblems.com/840](https://www.erdosproblems.com/840) and in `formal-conjectures`. The bounds discussed here are

\[
\frac{2}{\sqrt3}=1.1547\ldots \;\le\; c \;\le\; \sqrt{400/131}=1.747408\ldots,
\]

where the lower bound is the Erdős–Freud construction (assuming a density of primes in the form of the prime number theorem) and the upper bound \(\sqrt{400/131}\) is the one formalised here. The best upper bound *explicitly stated in the literature for quasi-Sidon sets* that we found is Pikhurko's 2006 bound \(c\le(1/4+1/(\pi+2)^2)^{-1/2}=1.8639\ldots\).

**Where \(\sqrt{400/131}\) comes from.** Lower bounds \(C\) for the autoconvolution constant \(C_{1a}\) (Tao's optimization constant 1a) give quasi-Sidon bounds \(c\le 2/\sqrt{C}\) by a standard smoothing reduction; Cloninger–Steinerberger's \(C\ge1.28\) gives \(c\lesssim1.768\). Pavel Akhtyamov has proved \(C_{1a}\ge131/100\) in Lean 4 (Apache-2.0, [`akhtyamovpavel/c1a-lower-bound-lean4`](https://github.com/akhtyamovpavel/c1a-lower-bound-lean4) at `bcfd228`, Palomar entry [PALOMAR-2026-11-27-000088 v2](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000088&version=2)). This repository includes that proof unchanged in `lean/C1aLowerBound/` and adds `lean/QuasiSidonBridge.lean`, a **finite** box-smoothing reduction (no weak limits) from \(C_{1a}\ge131/100\) to \(c\le2/\sqrt{1.31}=\sqrt{400/131}\). The reduction is standard and the constant is exactly what it yields from Akhtyamov's bound, so **no new mathematical idea is claimed**. The formalization contributions are: (1) a Lean 4 proof of the finite box-smoothing bridge from a \(C_{1a}\) lower bound to the `formal-conjectures` predicate `IsQuasiSidonConstant`, with no weak limits or compactness (to our knowledge the first such formalization), giving a complete kernel-checked proof of the explicit constant \(\sqrt{400/131}\); (2) an independent formal proof of Pikhurko's bound and of \(\sqrt{100/29}\) (6-bin certificate) that uses no autoconvolution constant; and (3) acceptance of the three compared theorems by the Lean, NanoDa and con-ron kernels. Akhtyamov's bound \(1.31\) is itself machine-verified but, as far as we know, not peer-reviewed; other recent, also not peer-reviewed, autoconvolution bounds (\(1.2802\), Ivanisvili–Xie, arXiv:2605.05193; \(1.292\), Piterbarg–Bajaj–Vincent, [GitHub preprint](https://github.com/AndreiPiterbarg/sidon-autocorrelation); \(1.2937\), Kim–Pilanci, arXiv:2606.31182) imply \(c\le1.7677\), \(1.7596\) and \(1.7584\) through the same reduction, and any larger verified \(C_{1a}\) bound would improve the constant in the same way.

**Attribution.** Submitted with attribution to Akhtyamov's prior results: `lean/C1aLowerBound/` is Pavel Akhtyamov's Apache-2.0 work, included unmodified, and no authorship or maintainer rights over it are claimed; the Palomar `authorization_relationship` for this submission (the workflow's fixed value "I am a responsible author or maintainer", recorded as `maintainer`; the other fixed values assert approval by, or Palomar status of, someone else and do not fit) refers only to the original files of this repository.

**Open question (unverified).** T. S. Tomar's preprint claiming \(C_{1a}\ge1.337\) (Hexagon 2611.00395v1, Zenodo DOI 10.5281/zenodo.23715655; would give \(c\le1.7297\)) is not used here: it has no peer review and is not on arXiv; it is not on Palomar or Tao's `optimizationproblems` leaderboard; the Lean axiom report is not included in its published package; and no named external auditor has checked its 89-million-leaf certificate.

This repository records formally verified Lean 4 theorems, together with the computations behind them. It does **not** claim a solution of Problem #840.

## Formal results (Lean 4)

Files were kernel-checked on two toolchains: the formal-conjectures pin **Lean v4.35.0-rc2** (Mathlib **0653561**, formal-conjectures **6adcbe1**) and **Lean v4.33.1**. Every listed theorem depends only on the standard axioms `[propext, Classical.choice, Quot.sound]`. There are no `sorry`s, no new axioms, and no `native_decide`/`bv_decide`. The logs in `logs/` are the checker output (absolute development paths rewritten to repository-relative paths).

| File | Check time (v4.35.0-rc2 / v4.33.1) | Principal theorems |
|---|---|---|
| `lean/QuasiSidonBridge.lean` | 11 s (v4.35.0-rc2) | **`quasiSidon_le_sqrt_400_131 : IsQuasiSidonConstant c → c ≤ √(400/131)`**, from the finite inequality `box_ineq : (131/100)·k²·L ≤ 2(N+L)(2(L+1) + k² + k − 2|A+A|)` for every `A ⊆ [1,N]`, `k = |A| ≥ 1` and box width `L ≥ 1`, obtained by applying `C1aLower.normalized_bound_131_div_100` to a normalised sum of `k` boxes |
| `lean/C1aLowerBound/` | 39 s (v4.35.0-rc2) | P. Akhtyamov's Lean proof of `C1a_ge_131_div_100 : 131/100 ≤ Constant1a.C1a` and of the normalised form `normalized_bound_131_div_100` (Apache-2.0, unchanged from upstream commit `bcfd228`) |
| `lean/AutoconvolutionUpper.lean` | 414 s / 399 s (about 8 GB RAM) | **`quasiSidon_le_sqrt_100_29 : IsQuasiSidonConstant c → c ≤ √(100/29)`**, and `quasiSidon_le_pikhurko : IsQuasiSidonConstant c → c ≤ (1/4+1/(π+2)²)^(-1/2)`, from a measure-free finite binning reduction (`quasiSidon_le_of_cert`) and a kernel-checked branch-and-bound certificate `cert6 : Cert 6 (29/50)` (7 252 leaves, 42 sub-box theorems) |
| `lean/Bridge840AC.lean` | log in `logs/` | Imports the real upstream `840.lean`: `Erdos840.IsQuasiSidonConstant c ↔ Erdos840AC.IsQuasiSidonConstant c := Iff.rfl`, and **`pikhurko_closed`**, which has exactly the type of upstream `erdos_840.variants.pikhurko` (still `sorry` upstream), so **it closes that upstream variant** |
| `lean/Erdos840.lean` | 35 s / ✓ | Ruzsa's Sidon set from scratch; Erdős–Freud's `B ∪ (N−B)` mechanism; **unconditional `quasiSidon_one_div_sqrt3 : IsQuasiSidonConstant (1/√3)`** (via Bertrand's postulate); **`erdos_freud_lower_of_primeGap : PrimeGapHyp → IsQuasiSidonConstant (2/√3)`**, with the prime-density input an explicit hypothesis |
| `lean/Bridge840.lean` | log in `logs/` | Imports the real upstream `840.lean` and transfers the results of `Erdos840.lean` to the upstream predicate |

Details:

- **Upper bound \(\sqrt{400/131}\).** Place a box of integer width \(L\) at each \(a\in A\subseteq[1,N]\), rescale \([1,N+L]\) onto \([-1/4,1/4]\) and normalise to unit mass. The autoconvolution of this step function is a sum of tents indexed by ordered pairs \((a,b)\) and depending only on \(a+b\). Grouping pairs by their sums (at most \(1+(r-1)\) tents of height \(\le L\) for a sum with \(r\) unordered representations) and using that tents at distinct integer positions overlap with multiplicity at most \(L+1\) bounds the autoconvolution everywhere by \(\ell\,(2(L+1)+D)\), with \(D=k^2+k-2|A+A|\). Akhtyamov's normalised bound then gives `box_ineq`. With \(L=\lfloor N/M\rfloor+1\), \(N\to\infty\) along a quasi-Sidon sequence (where \(D=o(N)\)) and then \(M\to\infty\), \(1.31\,c^2\le4\). Only finitely many interval indicators are integrated; no compactness or weak-limit argument is used.
- **Upper bound \(\sqrt{100/29}\) (independent proof, kept).** Split \([1,N]\) into \(M=6\) bins. Window sums of bin masses must be at least \(\kappa\) for some window, for every probability vector (`Cert 6 (29/50)`), while any quasi-Sidon set forces them to be at most \(2/c^2+o(1)\). Hence \(c\le\sqrt{2/\kappa}=\sqrt{100/29}\). The certificate is a branch-and-bound tree over the simplex, checked by `decide +kernel` in exact integer arithmetic. `scripts/autoconv/` regenerates `lean/AutoconvolutionUpper.lean` **byte-for-byte** from the generator and the hand-written parts.
- **Time.** The check takes about 7 minutes, not seconds: about 360 s is kernel time for the 42 sub-box theorems. This is stated honestly in `REPORT.md`.
- **Lower bound.** `2/√3` is *conditional* on `PrimeGapHyp := ∀ δ>0, ∀ᶠ x, ∃ p prime, x<p≤(1+δ)x`, a consequence of the prime number theorem that the pinned Mathlib does not contain. Unconditionally the file proves `1/√3`.
- **Namespaces.** `Erdos840.lean` uses the Lean namespace `Erdos840Sprint`. Apart from the module-system header described below and a one-line toolchain comment in the file headers, the Lean files are unchanged from the sources that produced the committed checker logs.
- **Palomar packaging.** The repository root is a Lake project (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain` = Lean v4.35.0-rc2 with Mathlib `0653561`). `Challenge.lean` restates `IsQuasiSidonConstant` and the three upper bounds using Mathlib only; `Solution.lean` proves `√(400/131)` from `lean/QuasiSidonBridge.lean` and `√(100/29)` and Pikhurko's bound from `lean/AutoconvolutionUpper.lean` (so the two weaker bounds keep a proof independent of the \(C_{1a}\) input); `comparator.json` and `formalization.yaml` are the Palomar configuration and metadata. The proof sources are split into three Lake libraries: `QuasiSidon1747` (`QuasiSidonBridge` and `C1aLowerBound`), `AutoconvolutionCert` (`AutoconvolutionUpper`, the slow 6-bin certificate) and `Erdos840Lower` (`Erdos840`); `lake build QuasiSidon1747` checks the \(\sqrt{400/131}\) proof without building the certificate, while `lake build` and `lake comparator` still build everything `Solution` imports. Every `.lean` file uses the Lean module system (`module`, `public import`, `@[expose] public section`); the logs in `logs/` were produced before this header change. The three Palomar kernels (Lean, NanoDa, con-ron) were run on `Solution` (`lake comparator` for Lean and NanoDa; con-ron on the exported declaration stream); results are in `REPORT.md` §5.7 and `logs/palomar-1747/`.

## Computational results

All outputs in `data/` and `logs/` are produced by the scripts in `scripts/`.

- **Exact finite optima.** CP-SAT computes \(s(k,n)=\max|A+A|\) over \(k\)-subsets of \([1,n]\), complete for \(n\le32\), with 96% of the 276 instances proven optimal. The maximum Sidon sizes for \(n=2,\dots,33\) agree with OEIS [A143824](https://oeis.org/A143824) and the Golomb lengths [A003022](https://oeis.org/A003022) (0 mismatches).
- **Large-scale constructions.** With Bose–Chowla Sidon sets (\(q=101,401,1009\)), the Erdős–Freud set \(B\cup(T-B)\), \(T=3M\), reproduces \(c=1.1547\) with collision fraction \(5\cdot10^{-4}\); shrinking \(T\) raises \(c\) at a cubic cost in collisions. Adding a single element to the Erdős–Freud set costs on average \(0.41k\) new collisions, so the construction is locally rigid. No improvement of \(2/\sqrt3\) was found.
- **Finite-binning numerics.** The best possible certificate with \(M\) bins has \(\kappa^*(M)\approx0.571,\,0.585,\,0.598,\,0.600\) for \(M=5,6,7,8\) (heuristic), so \(M=6\) is the smallest \(M\) that can beat \(1.8639\). Branch-and-bound tree sizes with an LP/McCormick leaf bound: 3 937 leaves for \(M=6,\kappa=0.5757\) (Pikhurko's value), 193 300 for \(M=8,\kappa=0.60\) (\(c\le1.8257\)); the cases \(C=1.25\) and \(1.275\) were not completed. The certificate actually formalised has 7 252 leaves.

Details, commands, and timings are in [`REPORT.md`](REPORT.md). Checksums of all committed files are in [`SHA256SUMS.txt`](SHA256SUMS.txt).

## What is not proved

- The value of the constant: only \(2/\sqrt3\le c\le\sqrt{400/131}\) is known to the author.
- The input \(C_{1a}\ge131/100\) is used exactly as proved by Akhtyamov; its mathematics has been kernel-checked here (Lean, NanoDa and con-ron) but has not been independently reviewed by us beyond that.
- Literature audit: the full texts of Pikhurko (2006, journal and arXiv versions), Matolcsi–Vinuesa (2010), Cloninger–Steinerberger (2017), White (arXiv:2210.16437) and Ivanisvili–Xie (arXiv:2605.05193) were read and searched; none mentions quasi-Sidon sets apart from Pikhurko. Cilleruelo–Ruzsa–Trujillo (2002), Erdős–Freud (1991) and Erdős (1981) were **not** read directly (secondary statements only), and citation-index searches are incomplete, so "not found" means not found, not "does not exist".

## Reproduction

Python 3 with `numpy`, `scipy`, `sympy`, `numba` and `ortools`; `g++` for `scripts/autoconv/bb.cpp`.

```bash
./scripts/run_all.sh              # fast computations; Lean checks if the checkers are configured
./scripts/run_all.sh --full       # also: CP-SAT exact optima (~1 h), certificate regeneration, tree-size runs
./scripts/run_all.sh --lean-only  # Lean checks only

# individually:
python3 scripts/constructions.py 1009
python3 scripts/saturation.py 401
python3 scripts/analyze.py
python3 scripts/autoconv/minmax.py 5 6 7 8 9 10 12 16
python3 scripts/autoconv/gen_cert.py 6 29 50 0.5805 build/M6_29_50.json      # ~30 s
python3 scripts/autoconv/mkforest.py build/M6_29_50.json cert6 build/cert6.frag 700 60
python3 scripts/autoconv/assemble.py build/cert6.frag build/AutoconvolutionUpper.lean
cmp build/AutoconvolutionUpper.lean lean/AutoconvolutionUpper.lean            # identical
```

Lean files are checked with a checker for the formal-conjectures pin (Lean v4.35.0-rc2, set `LEAN_CHECK_CIO`) and a checker for Lean v4.33.1 (set `LEAN_CHECK`):

```bash
lake build                                        # whole Lake project, ~7 min (mostly the 6-bin certificate)
"$LEAN_CHECK_CIO" lean/Erdos840.lean               # ~35 s
"$LEAN_CHECK_CIO" lean/AutoconvolutionUpper.lean   # ~7 min, ~8 GB RAM
"$LEAN_CHECK"     lean/AutoconvolutionUpper.lean   # Lean v4.33.1, ~7 min
```

The bridge files import the upstream `ErdosProblems/840.lean`, which has no prebuilt `.olean`; `VALIDATOR_DIR=<validator checkout> FC_840=<path to 840.lean> bash scripts/autoconv/bridge.sh` compiles it and checks `Bridge840AC.lean` and `Bridge840.lean`.

Verify integrity with `sha256sum -c SHA256SUMS.txt`.

## Repository layout

```
README.md          this file
REPORT.md          full record of statements, commands, timings, and checks
LICENSE            Apache License 2.0
NOTICE             copyright and third-party attributions
SHA256SUMS.txt     SHA-256 checksums of all other committed files
Challenge.lean     Palomar statement file (Mathlib imports only)
Solution.lean      Palomar solution file (proofs from lean/QuasiSidonBridge.lean and lean/AutoconvolutionUpper.lean)
comparator.json    Palomar/Comparator configuration
formalization.yaml Palomar metadata (formalization.yaml v0.4)
lakefile.toml, lake-manifest.json, lean-toolchain   Lake project (Lean v4.35.0-rc2, Mathlib 0653561)
lean/              Lean 4 developments listed above (lean/C1aLowerBound/: P. Akhtyamov, Apache-2.0)
logs/              kernel-check logs; logs/search/ holds the branch-and-bound tree-size runs
scripts/           reproduction scripts; autoconv/ holds the certificate generator and Lean source parts
data/              exact-optimum, construction and analysis outputs
```

The binary `bb`, intermediate certificate JSON files (about 1 MB) and the 240 KB generated Lean fragment are not committed; they are regenerated by the commands above.

## References and credits

Full bibliographic details are in `NOTICE` and `REPORT.md`. In brief:

- Paul Erdős and Rina Freud (1991), for the problem and the lower-bound construction \(B\cup(N-B)\), giving \(2/\sqrt3\); and Thomas Bloom, [erdosproblems.com/840](https://www.erdosproblems.com/840).
- Oleg Pikhurko, "Dense edge-magic graphs and thin additive bases", *Discrete Math.* 306 (2006), the previous upper bound \(1.8639\).
- A. Cloninger and S. Steinerberger (2017), whose bin-mass / window / pigeonhole relaxation with a computer search over bin masses is the scheme that the finite certificate here adapts to quasi-Sidon sets (no originality is claimed for the scheme); J. Cilleruelo, I. Ruzsa and C. Trujillo (2002); M. Matolcsi and C. Vinuesa (2010); and Ethan Patrick White ("An almost-tight L² autoconvolution inequality", arXiv:2210.16437, 2022), for the autoconvolution constants.
- Pavel Akhtyamov, for the Lean 4 proof of \(C_{1a}\ge131/100\) ([`akhtyamovpavel/c1a-lower-bound-lean4`](https://github.com/akhtyamovpavel/c1a-lower-bound-lean4), Apache-2.0; PALOMAR-2026-11-27-000088 v2), included unchanged in `lean/C1aLowerBound/` and used as the input of `lean/QuasiSidonBridge.lean`.
- Google DeepMind, [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache-2.0), for the Lean statements.
- The Mathlib4 community (Apache-2.0).
- OEIS contributors to [A143824](https://oeis.org/A143824) and [A003022](https://oeis.org/A003022).
- OR-Tools CP-SAT, SciPy/HiGHS, and Bose–Chowla Sidon sets, for the computations.

## Authorship and AI assistance

Sean Edward Sullivan ([Sully2490](https://github.com/Sully2490)) is the sole author and responsible maintainer of this repository's own material. The files in `lean/C1aLowerBound/` are by Pavel Akhtyamov and are included unchanged under the Apache License 2.0 (see `NOTICE`). AI tools (large-language-model research and coding assistants) assisted with literature search, drafting of the Lean proofs and scripts, and drafting of this documentation; they are not authors. All Lean results above are kernel-checked with 0 `sorry` and standard axioms only. No independent expert review of the mathematics has been performed. The full disclosure is in `NOTICE`.

## License

Apache License 2.0. See `LICENSE` and `NOTICE`.

*Jesus Christ is King.*
