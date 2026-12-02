module

public import Mathlib
public import FormalConjectures.ErdosProblems.«840»
public import AutoconvolutionUpper

@[expose] public section

/-! Faithfulness bridge for Sprint 2: `Erdos840AC.IsQuasiSidonConstant` is definitionally the upstream
`Erdos840.IsQuasiSidonConstant`, so the unconditional bound transfers verbatim, and it has *exactly the type*
of the upstream `sorry` `Erdos840.erdos_840.variants.pikhurko`. -/

example : ∀ c, Erdos840.IsQuasiSidonConstant c ↔ Erdos840AC.IsQuasiSidonConstant c :=
  fun _ => Iff.rfl

/-- unconditional: every quasi-Sidon constant is `≤ √(100/29) = 1.85695…` (upstream predicate). -/
theorem bridge_le_sqrt_100_29 (c : ℝ) (hc : Erdos840.IsQuasiSidonConstant c) :
    c ≤ Real.sqrt (100 / 29) :=
  Erdos840AC.quasiSidon_le_sqrt_100_29 hc

/-- closes upstream `erdos_840.variants.pikhurko` (same statement, no `sorry`). -/
theorem pikhurko_closed (c : ℝ) (hc : Erdos840.IsQuasiSidonConstant c) :
    c ≤ (1 / 4 + 1 / (Real.pi + 2) ^ 2) ^ (-(1 : ℝ) / 2) :=
  Erdos840AC.quasiSidon_le_pikhurko hc

/-- the two statements are literally the same type -/
example : (∀ (c : ℝ), Erdos840.IsQuasiSidonConstant c →
    c ≤ (1 / 4 + 1 / (Real.pi + 2) ^ 2) ^ (-(1 : ℝ) / 2)) =
  (∀ (c : ℝ) (hc : Erdos840.IsQuasiSidonConstant c),
    c ≤ (1 / 4 + 1 / (Real.pi + 2) ^ 2) ^ (-(1 : ℝ) / 2)) := rfl

example : ∀ (c : ℝ) (hc : Erdos840.IsQuasiSidonConstant c),
    c ≤ (1 / 4 + 1 / (Real.pi + 2) ^ 2) ^ (-(1 : ℝ) / 2) := Erdos840.erdos_840.variants.pikhurko

#print axioms bridge_le_sqrt_100_29
#print axioms pikhurko_closed
#print axioms Erdos840.erdos_840.variants.pikhurko
