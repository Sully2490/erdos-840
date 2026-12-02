module

public import AutoconvolutionUpper

/-!
# Proofs of the statements in `Challenge.lean`

`Erdos840.IsQuasiSidonConstant` is repeated verbatim from `Challenge.lean` (Comparator checks that
it is identical). It is definitionally equal to `Erdos840AC.IsQuasiSidonConstant` in
`lean/AutoconvolutionUpper.lean`, which is also a verbatim copy of the `formal-conjectures`
definition, so the proved bounds transfer by `Iff.rfl`.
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

theorem erdos_840.variants.pikhurko (c : ℝ) (hc : IsQuasiSidonConstant c) :
    c ≤ (1 / 4 + 1 / (Real.pi + 2) ^ 2) ^ (-(1 : ℝ) / 2) :=
  Erdos840AC.quasiSidon_le_pikhurko ((isQuasiSidonConstant_iff c).1 hc)

theorem quasiSidon_le_sqrt_100_29 (c : ℝ) (hc : IsQuasiSidonConstant c) :
    c ≤ Real.sqrt (100 / 29) :=
  Erdos840AC.quasiSidon_le_sqrt_100_29 ((isQuasiSidonConstant_iff c).1 hc)

end Erdos840
