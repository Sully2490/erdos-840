module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Erdős Problem #840 (quasi-Sidon sets): upper bounds for the quasi-Sidon constant

This is the statement file to audit. It imports only Mathlib.

A finite set `A ⊆ {1, …, N}` is *quasi-Sidon* if `|A + A| = (1 + o(1)) · C(|A|, 2)`, where
`A + A = {a + b : a, b ∈ A}` includes the sums `a + a` (Erdős; Erdős–Freud,
"On sums of a Sidon-sequence", J. Number Theory 38 (1991) 196–205; problem page
https://www.erdosproblems.com/840). Problem #840 asks for the largest constant `c` such that
there are quasi-Sidon sets `A_N ⊆ {1, …, N}` with `|A_N| = (1 + o(1)) c √N`.

The definition `Erdos840.IsQuasiSidonConstant` below is copied verbatim from Google DeepMind's
`formal-conjectures` project, file `FormalConjectures/ErdosProblems/840.lean` (Apache-2.0).

Three theorems are stated:

* `Erdos840.quasiSidon_le_sqrt_400_131`: every quasi-Sidon constant satisfies
  `c ≤ √(400/131) = 1.74740…`.
* `Erdos840.quasiSidon_le_sqrt_100_29`: every quasi-Sidon constant satisfies
  `c ≤ √(100/29) = 1.85695…`, slightly stronger than Pikhurko's explicitly stated constant.
* `Erdos840.erdos_840.variants.pikhurko`: every quasi-Sidon constant satisfies
  `c ≤ (1/4 + 1/(π+2)²)^(-1/2) = 1.8639…`. This is Pikhurko's bound (O. Pikhurko, "Dense
  edge-magic graphs and thin additive bases", Discrete Math. 306 (2006) 2097–2107, Theorem 3).
  The type is exactly that of `erdos_840.variants.pikhurko` in `formal-conjectures`.

None of these theorems determines the constant; Problem #840 remains open.
`quasiSidon_le_sqrt_400_131` is proved (in `Solution.lean` and `lean/QuasiSidonBridge.lean`) by a
finite box-smoothing reduction to the lower bound `C_{1a} ≥ 131/100` for Tao's autoconvolution
constant 1a, using P. Akhtyamov's Lean-verified proof of that bound (Apache-2.0,
`lean/C1aLowerBound/`, Palomar entry PALOMAR-2026-11-27-000088 v2). The two weaker bounds keep their
independent proof: a finite 6-bin reduction in the style of Cloninger–Steinerberger's
autoconvolution relaxation plus a kernel-checked branch-and-bound certificate
(`lean/AutoconvolutionUpper.lean`). The reduction from autoconvolution bounds to quasi-Sidon bounds
is standard (through it, published autoconvolution bounds imply `c ≲ 1.768`); the
constant `√(400/131)` is the one that this reduction yields from `C_{1a} ≥ 1.31`.
-/

@[expose] public section

open Filter Asymptotics
open scoped Finset Pointwise

namespace Erdos840

/-- The constant `c` is attained by quasi-Sidon sets: there are sets `A_N ⊆ {1, …, N}` with
`|A_N| = (1 + o(1)) c √N` and `|A_N + A_N| = (1 + o(1)) C(|A_N|, 2)` as `N → ∞`.
(Verbatim from `formal-conjectures`, `ErdosProblems/840.lean`.) -/
def IsQuasiSidonConstant (c : ℝ) : Prop :=
  ∃ A : ℕ → Finset ℕ, (∀ N, A N ⊆ Finset.Icc 1 N) ∧
    (fun N ↦ (#(A N) : ℝ)) ~[atTop] (fun N ↦ c * Real.sqrt N) ∧
    (fun N ↦ (#(A N + A N) : ℝ)) ~[atTop] (fun N ↦ ((#(A N)).choose 2 : ℝ))

/-- Pikhurko's upper bound: every quasi-Sidon constant satisfies
`c ≤ (1/4 + 1/(π+2)²)^(-1/2) = 1.8639…`. Same type as `erdos_840.variants.pikhurko` in
`formal-conjectures`. -/
theorem erdos_840.variants.pikhurko (c : ℝ) (hc : IsQuasiSidonConstant c) :
    c ≤ (1 / 4 + 1 / (Real.pi + 2) ^ 2) ^ (-(1 : ℝ) / 2) := by
  sorry

/-- Every quasi-Sidon constant satisfies `c ≤ √(400/131) = 1.74740…`. -/
theorem quasiSidon_le_sqrt_400_131 (c : ℝ) (hc : IsQuasiSidonConstant c) :
    c ≤ Real.sqrt (400 / 131) := by
  sorry

/-- Every quasi-Sidon constant satisfies `c ≤ √(100/29) = 1.85695…`. -/
theorem quasiSidon_le_sqrt_100_29 (c : ℝ) (hc : IsQuasiSidonConstant c) :
    c ≤ Real.sqrt (100 / 29) := by
  sorry

end Erdos840
