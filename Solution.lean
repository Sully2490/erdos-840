module

public import AutoconvolutionUpper
public import QuasiSidonBridge

/-!
# Proofs of the statements in `Challenge.lean`

`Erdos840.IsQuasiSidonConstant` is repeated verbatim from `Challenge.lean` (Comparator checks that
it is identical). It is definitionally equal to `Erdos840AC.IsQuasiSidonConstant` in
`lean/AutoconvolutionUpper.lean`, which is also a verbatim copy of the `formal-conjectures`
definition, so the proved bounds transfer by `Iff.rfl`. The same holds for
`QuasiSidonBridge.IsQuasiSidonConstant` in `lean/QuasiSidonBridge.lean`, which proves
`c ≤ √(400/131)` from P. Akhtyamov's Lean-verified `C_{1a} ≥ 131/100` (`lean/C1aLowerBound/`).
The bounds `√(100/29)` and Pikhurko's constant keep their independent 6-bin certificate proof.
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

theorem isQuasiSidonConstant_iff (c : ℝ) :
    IsQuasiSidonConstant c ↔ Erdos840AC.IsQuasiSidonConstant c :=
  Iff.rfl

theorem isQuasiSidonConstant_iff_bridge (c : ℝ) :
    IsQuasiSidonConstant c ↔ QuasiSidonBridge.IsQuasiSidonConstant c :=
  Iff.rfl

theorem quasiSidon_le_sqrt_400_131 (c : ℝ) (hc : IsQuasiSidonConstant c) :
    c ≤ Real.sqrt (400 / 131) :=
  QuasiSidonBridge.quasiSidon_le_sqrt_400_131 ((isQuasiSidonConstant_iff_bridge c).1 hc)

theorem erdos_840.variants.pikhurko (c : ℝ) (hc : IsQuasiSidonConstant c) :
    c ≤ (1 / 4 + 1 / (Real.pi + 2) ^ 2) ^ (-(1 : ℝ) / 2) :=
  Erdos840AC.quasiSidon_le_pikhurko ((isQuasiSidonConstant_iff c).1 hc)

theorem quasiSidon_le_sqrt_100_29 (c : ℝ) (hc : IsQuasiSidonConstant c) :
    c ≤ Real.sqrt (100 / 29) :=
  Erdos840AC.quasiSidon_le_sqrt_100_29 ((isQuasiSidonConstant_iff c).1 hc)

end Erdos840
