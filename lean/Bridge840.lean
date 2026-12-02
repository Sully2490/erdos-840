module

public import Mathlib
public import FormalConjectures.ErdosProblems.«840»
public import Erdos840

@[expose] public section

/-! Faithfulness bridge: our `IsQuasiSidonConstant` is *definitionally* the upstream
`Erdos840.IsQuasiSidonConstant`, so our theorems transfer verbatim. -/

example : ∀ c, Erdos840.IsQuasiSidonConstant c ↔ Erdos840Sprint.IsQuasiSidonConstant c :=
  fun _ => Iff.rfl

/-- `erdos_840.variants.erdos_freud_lower` modulo `PrimeGapHyp`. -/
theorem bridge_freud_lower_of_primeGap (h : Erdos840Sprint.PrimeGapHyp) :
    Erdos840.IsQuasiSidonConstant (2 / Real.sqrt 3) :=
  Erdos840Sprint.erdos_freud_lower_of_primeGap h

/-- unconditional (Bertrand-only) quasi-Sidon constant `1/√3`, in the upstream predicate. -/
theorem bridge_one_div_sqrt3 : Erdos840.IsQuasiSidonConstant (1 / Real.sqrt 3) :=
  Erdos840Sprint.quasiSidon_one_div_sqrt3

#print axioms bridge_freud_lower_of_primeGap
#print axioms bridge_one_div_sqrt3
#print axioms Erdos840.erdos_840.variants.erdos_freud_upper
#print axioms Erdos840.erdos_840.variants.erdos_freud_lower
