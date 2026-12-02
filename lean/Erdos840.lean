/-
# Erdős Problem 840 (quasi-Sidon sets): Erdős–Freud lower-bound construction, formalised

Strictly local research sprint file.  Stack: Lean v4.35.0-rc2 / Mathlib 0653561 (Conjectures.io pin).
No unproved goals (zero `sorry`), no compiler-evaluation tactics, no new axioms; every theorem depends only on
`propext`, `Classical.choice`, `Quot.sound` (see the `#print axioms` lines at the end).

Contents
1. `IsSidon`, and `IsSidon.card_add_ge`   : a Sidon set `B` has `|B|² - |B| ≤ 2 |B + B|`.
2. `efSet`, `efSet_card_add_ge`           : for Sidon `B ⊆ [1,M]`, `3M ≤ N`, `A = B ∪ (N - B)` has
                                            `|A| = 2|B|` and `2|B|² - 2|B| ≤ |A + A|`.
3. `card_add_self_le`                     : `|A + A| ≤ C(|A|+1, 2)` (via `Finset.sym2`).
4. `ruzsaSet_*`                           : Ruzsa's Sidon set `{x_i + 1}`, `x_i ≡ i (p-1)`, `x_i ≡ g^i (p)`,
                                            is Sidon, has `p-1` elements, lies in `[1, p(p-1)]`.
5. `quasiSidon_of_sidonDensity`           : Sidon sets of density `σ` ⇒ `IsQuasiSidonConstant (2σ/√3)`
                                            (`IsQuasiSidonConstant` is a verbatim copy of `Erdos840.IsQuasiSidonConstant`).
6. `quasiSidon_one_div_sqrt3`             : UNCONDITIONAL (Bertrand's postulate): `IsQuasiSidonConstant (1/√3)`.
7. `erdos_freud_lower_of_primeGap`        : `IsQuasiSidonConstant (2/√3)` (= `erdos_840.variants.erdos_freud_lower`)
                                            assuming only `PrimeGapHyp` (primes in `(x,(1+δ)x]`, a PNT consequence
                                            that is not in the pinned Mathlib).
-/
module

public import Mathlib

@[expose] public section

open Finset Filter Asymptotics
open scoped Finset Pointwise

namespace Erdos840Sprint

/-- Sidon set in ℕ (all pair sums `a + b` distinct up to order). -/
def IsSidon (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem IsSidon.mono {B C : Finset ℕ} (h : IsSidon C) (hBC : B ⊆ C) : IsSidon B :=
  fun a ha b hb c hc d hd e => h a (hBC ha) b (hBC hb) c (hBC hc) d (hBC hd) e

/-- A Sidon set has at least `(b²-b)/2` distinct sums. -/
theorem IsSidon.card_add_ge {B : Finset ℕ} (h : IsSidon B) :
    #B * #B - #B ≤ 2 * #(B + B) := by
  have hoff : #B.offDiag = #B * #B - #B := Finset.offDiag_card B
  have hmaps : ∀ p ∈ B.offDiag, p.1 + p.2 ∈ B + B := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    exact Finset.add_mem_add hp.1 hp.2.1
  have key : #B.offDiag ≤ 2 * #(B.offDiag.image (fun p => p.1 + p.2)) := by
    apply Finset.card_le_mul_card_image
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    -- fibre of p.1+p.2 inside offDiag has ≤ 2 elements: p and swap p
    have hsub : B.offDiag.filter (fun q => q.1 + q.2 = p.1 + p.2) ⊆ {p, p.swap} := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_offDiag] at hq
      rw [Finset.mem_offDiag] at hp
      rcases h q.1 hq.1.1 q.2 hq.1.2.1 p.1 hp.1 p.2 hp.2.1 hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Finset.mem_insert, Prod.ext_iff, h1, h2]
      · simp [Finset.mem_insert, Prod.ext_iff, h1, h2]
    calc #(B.offDiag.filter (fun q => q.1 + q.2 = p.1 + p.2)) ≤ #({p, p.swap} : Finset (ℕ × ℕ)) :=
          Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have himg : #(B.offDiag.image (fun p => p.1 + p.2)) ≤ #(B + B) := by
    apply Finset.card_le_card
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    exact hmaps p hp
  omega


/-- The Erdős–Freud set `B ∪ (N - B)`. -/
def efSet (B : Finset ℕ) (N : ℕ) : Finset ℕ := B ∪ B.image (fun b => N - b)

theorem isSidon_reflect {B : Finset ℕ} {M N : ℕ} (h : IsSidon B) (hB : B ⊆ Icc 1 M) (hN : M ≤ N) :
    IsSidon (B.image (fun b => N - b)) := by
  intro a ha b hb c hc d hd e
  rw [Finset.mem_image] at ha hb hc hd
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hd
  have h1 := Finset.mem_Icc.1 (hB ha')
  have h2 := Finset.mem_Icc.1 (hB hb')
  have h3 := Finset.mem_Icc.1 (hB hc')
  have h4 := Finset.mem_Icc.1 (hB hd')
  have e' : a' + b' = c' + d' := by omega
  rcases h a' ha' b' hb' c' hc' d' hd' e' with ⟨x, y⟩ | ⟨x, y⟩
  · left; subst x; subst y; exact ⟨rfl, rfl⟩
  · right; subst x; subst y; exact ⟨rfl, rfl⟩

theorem efSet_card_and_sub {B : Finset ℕ} {M N : ℕ} (hB : B ⊆ Icc 1 M) (hN : 3 * M ≤ N) :
    efSet B N ⊆ Icc 1 N ∧ #(efSet B N) = 2 * #B := by
  have hdisj : Disjoint B (B.image (fun b => N - b)) := by
    rw [Finset.disjoint_left]
    intro a ha hr
    rw [Finset.mem_image] at hr
    obtain ⟨b, hb, rfl⟩ := hr
    have h1 := Finset.mem_Icc.1 (hB ha)
    have h2 := Finset.mem_Icc.1 (hB hb)
    omega
  have hinj : Set.InjOn (fun b => N - b) (B : Set ℕ) := by
    intro a ha b hb e
    have h1 := Finset.mem_Icc.1 (hB ha)
    have h2 := Finset.mem_Icc.1 (hB hb)
    simp only at e
    omega
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [efSet, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · have := Finset.mem_Icc.1 (hB hx); exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
    · have := Finset.mem_Icc.1 (hB hb); exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · rw [efSet, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]; ring

theorem efSet_card_add_ge {B : Finset ℕ} {M N : ℕ} (hS : IsSidon B) (hB : B ⊆ Icc 1 M)
    (hN : 3 * M ≤ N) : 2 * #B * #B - 2 * #B ≤ #(efSet B N + efSet B N) := by
  set R := B.image (fun b => N - b) with hR
  have hRS : IsSidon R := isSidon_reflect hS hB (by omega)
  have hRsub : R ⊆ Icc 1 N := by
    intro x hx
    rw [hR, Finset.mem_image] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    have := Finset.mem_Icc.1 (hB hb); exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcardR : #R = #B := by
    apply Finset.card_image_of_injOn
    intro a ha b hb e
    have h1 := Finset.mem_Icc.1 (hB ha)
    have h2 := Finset.mem_Icc.1 (hB hb)
    simp only at e
    omega
  -- cross sums
  have hcross : #B * #B - #B ≤ #(B + R) := by
    rw [← Finset.offDiag_card]
    apply Finset.card_le_card_of_injOn (fun p => p.1 + (N - p.2))
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_offDiag] at hp
      exact Finset.add_mem_add hp.1 (Finset.mem_image_of_mem _ hp.2.1)
    · intro p hp q hq e
      rw [Finset.mem_coe, Finset.mem_offDiag] at hp hq
      have h1 := Finset.mem_Icc.1 (hB hp.1); have h2 := Finset.mem_Icc.1 (hB hp.2.1)
      have h3 := Finset.mem_Icc.1 (hB hq.1); have h4 := Finset.mem_Icc.1 (hB hq.2.1)
      simp only at e
      have e' : p.1 + q.2 = q.1 + p.2 := by omega
      rcases hS p.1 hp.1 q.2 hq.2.1 q.1 hq.1 p.2 hp.2.1 e' with ⟨x, y⟩ | ⟨x, y⟩
      · exact Prod.ext x y.symm
      · exact absurd x hp.2.2
  have hBB := hS.card_add_ge
  have hRR := hRS.card_add_ge
  rw [hcardR] at hRR
  -- disjointness of the three sumset pieces
  have d1 : Disjoint (B + B) (B + R) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 h1
    obtain ⟨c, hc, d, hd, e⟩ := Finset.mem_add.1 h2
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hd
    have := Finset.mem_Icc.1 (hB ha); have := Finset.mem_Icc.1 (hB hb)
    have := Finset.mem_Icc.1 (hB hc); have := Finset.mem_Icc.1 (hB hd')
    omega
  have d2 : Disjoint ((B + B) ∪ (B + R)) (R + R) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨c, hc, d, hd, e⟩ := Finset.mem_add.1 h2
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hd
    have := Finset.mem_Icc.1 (hB hc'); have := Finset.mem_Icc.1 (hB hd')
    rcases Finset.mem_union.1 h1 with h1 | h1
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 h1
      have := Finset.mem_Icc.1 (hB ha); have := Finset.mem_Icc.1 (hB hb)
      omega
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 h1
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      have := Finset.mem_Icc.1 (hB ha); have := Finset.mem_Icc.1 (hB hb')
      omega
  have hsub : ((B + B) ∪ (B + R)) ∪ (R + R) ⊆ efSet B N + efSet B N := by
    intro s hs
    rw [efSet]
    rcases Finset.mem_union.1 hs with hs | hs
    · rcases Finset.mem_union.1 hs with hs | hs
      · exact Finset.add_subset_add Finset.subset_union_left Finset.subset_union_left hs
      · exact Finset.add_subset_add Finset.subset_union_left Finset.subset_union_right hs
    · exact Finset.add_subset_add Finset.subset_union_right Finset.subset_union_right hs
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1] at this
  have hb2 : #B * #B - #B ≤ #B * #B := Nat.sub_le _ _
  have key : 2 * #B * #B - 2 * #B = 2 * (#B * #B - #B) := by
    rw [mul_assoc, ← Nat.mul_sub]; 
  rw [key]; omega

theorem card_add_self_le (A : Finset ℕ) : #(A + A) ≤ (#A + 1).choose 2 := by
  have hsub : A + A ⊆ A.sym2.image (Sym2.lift ⟨fun a b : ℕ => a + b, fun a b => add_comm a b⟩) := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hs
    exact Finset.mem_image.2 ⟨s(a, b), Finset.mk_mem_sym2_iff.2 ⟨ha, hb⟩, by simp⟩
  calc #(A + A) ≤ #(A.sym2.image _) := Finset.card_le_card hsub
    _ ≤ #A.sym2 := Finset.card_image_le
    _ = (#A + 1).choose 2 := Finset.card_sym2 A


/-! ### Ruzsa's Sidon set (CRT of `i` mod `p-1` and `g^i` mod `p`) -/

theorem modeq_inj {n i k : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : i ≡ k [MOD n]) : i = k := by
  rcases le_total i k with hle | hle
  · have := (Nat.modEq_iff_dvd' hle).1 h
    have h0 : k - i = 0 := Nat.eq_zero_of_dvd_of_lt this (by omega)
    omega
  · have := (Nat.modEq_iff_dvd' hle).1 h.symm
    have h0 : i - k = 0 := Nat.eq_zero_of_dvd_of_lt this (by omega)
    omega

section Ruzsa

variable (p : ℕ) [hp : Fact p.Prime]

theorem coprime_pred_self : Nat.Coprime (p - 1) p := by
  have h1 := hp.out.one_lt
  have : p = (p - 1) + 1 := by omega
  conv_rhs => rw [this]
  exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)

/-- a fixed generator of `(ZMod p)ˣ` -/
noncomputable def gen : (ZMod p)ˣ := Classical.choose (IsCyclic.exists_generator (α := (ZMod p)ˣ))

theorem gen_spec : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers (gen p) :=
  Classical.choose_spec (IsCyclic.exists_generator (α := (ZMod p)ˣ))

theorem orderOf_gen : orderOf (gen p) = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (gen_spec p), Nat.card_eq_fintype_card, ZMod.card_units]

/-- `ruzsaVal i` is the CRT solution of `x ≡ i (mod p-1)`, `x ≡ g^i (mod p)`. -/
noncomputable def ruzsaVal (i : ℕ) : ℕ :=
  (Nat.chineseRemainder (coprime_pred_self p) i (((gen p) ^ i : (ZMod p)ˣ) : ZMod p).val).1

theorem ruzsaVal_mod1 (i : ℕ) : ruzsaVal p i ≡ i [MOD p - 1] :=
  (Nat.chineseRemainder (coprime_pred_self p) i (((gen p) ^ i : (ZMod p)ˣ) : ZMod p).val).2.1

theorem ruzsaVal_cast (i : ℕ) : ((ruzsaVal p i : ℕ) : ZMod p) = (((gen p) ^ i : (ZMod p)ˣ) : ZMod p) := by
  have h := (Nat.chineseRemainder (coprime_pred_self p) i (((gen p) ^ i : (ZMod p)ˣ) : ZMod p).val).2.2
  have h' := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rw [ZMod.natCast_zmod_val] at h'
  exact h'

theorem ruzsaVal_lt (i : ℕ) : ruzsaVal p i < (p - 1) * p :=
  Nat.chineseRemainder_lt_mul (coprime_pred_self p) i _ (by have := hp.out.one_lt; omega) hp.out.ne_zero

/-- Ruzsa set, shifted into `[1, p(p-1)]`. -/
noncomputable def ruzsaSet : Finset ℕ := (Icc 1 (p - 1)).image (fun i => ruzsaVal p i + 1)

theorem ruzsaVal_inj {i k : ℕ} (hi : i ∈ Icc 1 (p - 1)) (hk : k ∈ Icc 1 (p - 1))
    (h : ruzsaVal p i = ruzsaVal p k) : i = k := by
  have hi' := Finset.mem_Icc.1 hi; have hk' := Finset.mem_Icc.1 hk
  have : i ≡ k [MOD p - 1] := (ruzsaVal_mod1 p i).symm.trans (h ▸ ruzsaVal_mod1 p k)
  exact modeq_inj hi'.1 hi'.2 hk'.1 hk'.2 this

theorem ruzsaSet_card : #(ruzsaSet p) = p - 1 := by
  rw [ruzsaSet, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro i hi k hk h
    exact ruzsaVal_inj p hi hk (by simpa using h)

theorem ruzsaSet_sub : ruzsaSet p ⊆ Icc 1 (p * (p - 1)) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  have := ruzsaVal_lt p i
  rw [mul_comm]
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

theorem ruzsaSet_sidon : IsSidon (ruzsaSet p) := by
  intro a ha b hb c hc d hd e
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hd
  have e0 : ruzsaVal p i + ruzsaVal p j = ruzsaVal p k + ruzsaVal p l := by omega
  have hmod : i + j ≡ k + l [MOD p - 1] := by
    have h1 := (ruzsaVal_mod1 p i).add (ruzsaVal_mod1 p j)
    have h2 := (ruzsaVal_mod1 p k).add (ruzsaVal_mod1 p l)
    rw [e0] at h1
    exact h1.symm.trans h2
  set g := gen p with hg
  have hpow : (g ^ (i + j) : (ZMod p)ˣ) = g ^ (k + l) := by
    rw [pow_eq_pow_iff_modEq, orderOf_gen]; exact hmod
  have hpow' : (((g ^ i : (ZMod p)ˣ) : ZMod p)) * ((g ^ j : (ZMod p)ˣ) : ZMod p)
      = ((g ^ k : (ZMod p)ˣ) : ZMod p) * ((g ^ l : (ZMod p)ˣ) : ZMod p) := by
    have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hpow
    simpa [pow_add] using this
  have hsum : (((g ^ i : (ZMod p)ˣ) : ZMod p)) + ((g ^ j : (ZMod p)ˣ) : ZMod p)
      = ((g ^ k : (ZMod p)ˣ) : ZMod p) + ((g ^ l : (ZMod p)ˣ) : ZMod p) := by
    have := congrArg (fun n : ℕ => (n : ZMod p)) e0
    simpa [ruzsaVal_cast, hg] using this
  -- inverse: equal powers of the generator give equal exponents
  have hinj : ∀ {x y : ℕ}, x ∈ Icc 1 (p - 1) → y ∈ Icc 1 (p - 1) →
      (((g ^ x : (ZMod p)ˣ) : ZMod p)) = ((g ^ y : (ZMod p)ˣ) : ZMod p) → x = y := by
    intro x y hx hy h
    have hx' := Finset.mem_Icc.1 hx; have hy' := Finset.mem_Icc.1 hy
    have h2 : (g ^ x : (ZMod p)ˣ) = g ^ y := Units.ext h
    rw [pow_eq_pow_iff_modEq, orderOf_gen] at h2
    exact modeq_inj hx'.1 hx'.2 hy'.1 hy'.2 h2
  have hq : ((((g ^ i : (ZMod p)ˣ) : ZMod p)) - ((g ^ k : (ZMod p)ˣ) : ZMod p)) *
      ((((g ^ i : (ZMod p)ˣ) : ZMod p)) - ((g ^ l : (ZMod p)ˣ) : ZMod p)) = 0 := by
    linear_combination (((g ^ i : (ZMod p)ˣ) : ZMod p)) * hsum - hpow'
  rcases mul_eq_zero.1 hq with h | h
  · have hik := hinj hi hk (sub_eq_zero.1 h)
    subst hik
    have : (((g ^ j : (ZMod p)ˣ) : ZMod p)) = ((g ^ l : (ZMod p)ˣ) : ZMod p) := by
      have := hsum; linear_combination this
    have hjl := hinj hj hl this
    subst hjl; left; exact ⟨rfl, rfl⟩
  · have hil := hinj hi hl (sub_eq_zero.1 h)
    subst hil
    have : (((g ^ j : (ZMod p)ˣ) : ZMod p)) = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
      have := hsum; linear_combination this
    have hjk := hinj hj hk this
    subst hjk; right; exact ⟨rfl, rfl⟩

end Ruzsa


/-! ### The target predicate (copied verbatim from `840.lean`) -/

def IsQuasiSidonConstant (c : ℝ) : Prop :=
  ∃ A : ℕ → Finset ℕ, (∀ N, A N ⊆ Finset.Icc 1 N) ∧
    (fun N ↦ (#(A N) : ℝ)) ~[atTop] (fun N ↦ c * Real.sqrt N) ∧
    (fun N ↦ (#(A N + A N) : ℝ)) ~[atTop] (fun N ↦ ((#(A N)).choose 2 : ℝ))

/-- `σ` is an attainable (liminf-)density for Sidon sets: for every `ε > 0` and all large `M`
there is a Sidon set in `[1, M]` with at least `(1 - ε) σ √M` elements. -/
def SidonDensity (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, ∃ B ⊆ Icc 1 M, IsSidon B ∧ (1 - ε) * σ * √(M : ℝ) ≤ #B

theorem tendsto_div_one_of {u v : ℕ → ℝ} (hv : ∀ᶠ N in atTop, 0 < v N)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, (1 - ε) * v N ≤ u N ∧ u N ≤ (1 + ε) * v N) :
    Tendsto (fun N => u N / v N) atTop (nhds 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [h ((1 - a) / 2) (by linarith), hv] with N hN hvN
    rw [lt_div_iff₀ hvN]
    nlinarith [hN.1]
  · intro b hb
    filter_upwards [h ((b - 1) / 2) (by linarith), hv] with N hN hvN
    rw [div_lt_iff₀ hvN]
    nlinarith [hN.2]

section Main

/-- there is a Sidon set in `[1, N/3]` with at least `t` elements -/
def PS (N t : ℕ) : Prop := ∃ B ⊆ Icc 1 (N / 3), IsSidon B ∧ t ≤ #B

noncomputable instance (N : ℕ) : DecidablePred (PS N) := Classical.decPred _

/-- the size of the Sidon block used at scale `N` -/
noncomputable def tSel (σ : ℝ) (N : ℕ) : ℕ :=
  Nat.findGreatest (PS N) ⌊σ * √((N : ℝ) / 3)⌋₊

theorem tSel_spec (σ : ℝ) (N : ℕ) : ∃ B ⊆ Icc 1 (N / 3), IsSidon B ∧ #B = tSel σ N := by
  have hP : ∃ B ⊆ Icc 1 (N / 3), IsSidon B ∧ tSel σ N ≤ #B :=
    by
      unfold tSel
      exact Nat.findGreatest_spec (P := PS N)
        (Nat.zero_le _) ⟨∅, by simp, fun a ha => by simp at ha, by simp⟩
  obtain ⟨B, hB, hS, hc⟩ := hP
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B', hB'.trans hB, hS.mono hB', hc'⟩

noncomputable def Bsel (σ : ℝ) (N : ℕ) : Finset ℕ := Classical.choose (tSel_spec σ N)

theorem Bsel_spec (σ : ℝ) (N : ℕ) :
    Bsel σ N ⊆ Icc 1 (N / 3) ∧ IsSidon (Bsel σ N) ∧ #(Bsel σ N) = tSel σ N :=
  Classical.choose_spec (tSel_spec σ N)

noncomputable def Aset (σ : ℝ) (N : ℕ) : Finset ℕ := efSet (Bsel σ N) N

theorem tSel_le {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) : (tSel σ N : ℝ) ≤ σ * √((N : ℝ) / 3) := by
  have h1 : tSel σ N ≤ ⌊σ * √((N : ℝ) / 3)⌋₊ := Nat.findGreatest_le _
  calc (tSel σ N : ℝ) ≤ (⌊σ * √((N : ℝ) / 3)⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ σ * √((N : ℝ) / 3) := Nat.floor_le (by positivity)

theorem sqrt_div3_le (N : ℕ) : √((N : ℝ) / 3) ≤ √((N / 3 : ℕ) : ℝ) + 1 := by
  have hm : (N : ℝ) / 3 < ((N / 3 : ℕ) : ℝ) + 1 := by
    have : N < 3 * (N / 3 + 1) := by omega
    have h2 : (N : ℝ) < 3 * ((N / 3 : ℕ) + 1 : ℝ) := by exact_mod_cast this
    linarith
  set a := √((N / 3 : ℕ) : ℝ) with ha
  set b := √((N : ℝ) / 3) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ((N / 3 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (N : ℝ) / 3 := Real.sq_sqrt (by positivity)
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

theorem tSel_ge {σ : ℝ} (hσ : 0 < σ) (hS : SidonDensity σ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * σ * √((N : ℝ) / 3) - (σ + 1) ≤ (tSel σ N : ℝ) := by
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.1 (hS ε hε)
  refine Filter.eventually_atTop.2 ⟨3 * M0, fun N hN => ?_⟩
  have hm : M0 ≤ N / 3 := by omega
  obtain ⟨B, hBsub, hBS, hBcard⟩ := hM0 (N / 3) hm
  set x : ℝ := (1 - ε) * σ * √((N / 3 : ℕ) : ℝ) with hx
  have hx0 : 0 ≤ x := by
    rw [hx]; have : 0 ≤ 1 - ε := by linarith
    positivity
  have hfl : ⌊x⌋₊ ≤ #B := by
    have : (⌊x⌋₊ : ℝ) ≤ #B := (Nat.floor_le hx0).trans hBcard
    exact_mod_cast this
  have hxle : x ≤ σ * √((N : ℝ) / 3) := by
    have h1 : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := Nat.cast_div_le
    have h2 : √((N / 3 : ℕ) : ℝ) ≤ √((N : ℝ) / 3) := Real.sqrt_le_sqrt h1
    rw [hx]
    have : 0 ≤ √((N / 3 : ℕ) : ℝ) := Real.sqrt_nonneg _
    nlinarith [mul_pos hσ hε, Real.sqrt_nonneg ((N : ℝ) / 3)]
  have hfl2 : ⌊x⌋₊ ≤ ⌊σ * √((N : ℝ) / 3)⌋₊ := Nat.floor_le_floor hxle
  have ht : ⌊x⌋₊ ≤ tSel σ N :=
    by
      unfold tSel
      exact Nat.le_findGreatest (P := PS N) hfl2
        ⟨B, hBsub, hBS, hfl⟩
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have htR : (⌊x⌋₊ : ℝ) ≤ tSel σ N := by exact_mod_cast ht
  have hsq := sqrt_div3_le N
  have h1ε : 0 < 1 - ε := by linarith
  have : (1 - ε) * σ * (√((N : ℝ) / 3) - 1) ≤ x := by
    rw [hx]; apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_pos h1ε hσ, mul_pos hε hσ]

theorem aset_sub (σ : ℝ) (N : ℕ) : Aset σ N ⊆ Icc 1 N :=
  (efSet_card_and_sub (Bsel_spec σ N).1 (Nat.mul_div_le N 3)).1

theorem aset_card (σ : ℝ) (N : ℕ) : #(Aset σ N) = 2 * tSel σ N := by
  have := (efSet_card_and_sub (Bsel_spec σ N).1 (Nat.mul_div_le N 3)).2
  rw [Aset, this, (Bsel_spec σ N).2.2]

theorem aset_add_ge (σ : ℝ) (N : ℕ) :
    2 * tSel σ N * tSel σ N - 2 * tSel σ N ≤ #(Aset σ N + Aset σ N) := by
  have := efSet_card_add_ge (Bsel_spec σ N).2.1 (Bsel_spec σ N).1 (Nat.mul_div_le N 3)
  rw [(Bsel_spec σ N).2.2] at this
  exact this

theorem equiv_card {σ : ℝ} (hσ : 0 < σ) (hS : SidonDensity σ) :
    (fun N ↦ (#(Aset σ N) : ℝ)) ~[atTop] (fun N ↦ (2 * σ / √3) * Real.sqrt N) := by
  have hv : ∀ N : ℕ, (2 * σ / √3) * Real.sqrt N = 2 * (σ * √((N : ℝ) / 3)) := by
    intro N
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
  have hw : Tendsto (fun N : ℕ => σ * √((N : ℝ) / 3)) atTop atTop :=
    Tendsto.const_mul_atTop hσ
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)))
  apply isEquivalent_of_tendsto_one
  show Tendsto (fun N : ℕ => (#(Aset σ N) : ℝ) / ((2 * σ / √3) * Real.sqrt N)) atTop (nhds 1)
  apply tendsto_div_one_of
  · filter_upwards [hw.eventually_gt_atTop 0] with N hN
    rw [hv]; linarith
  · intro ε hε
    have hcard : ∀ N, (#(Aset σ N) : ℝ) = 2 * (tSel σ N : ℝ) := by
      intro N; rw [aset_card]; push_cast; ring
    by_cases hε1 : ε < 1
    · filter_upwards [hw.eventually_ge_atTop ((2 / ε) * (σ + 1)),
        tSel_ge hσ hS (half_pos hε) (by linarith)] with N hN hlow
      rw [hcard, hv]
      have hup := tSel_le hσ.le N
      have hεw : (ε / 2) * (σ * √((N : ℝ) / 3)) ≥ σ + 1 := by
        have : (2 / ε) * (σ + 1) ≤ σ * √((N : ℝ) / 3) := hN
        have h3 : (σ + 1) = (ε / 2) * ((2 / ε) * (σ + 1)) := by field_simp
        rw [h3]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      constructor
      · nlinarith
      · nlinarith [mul_pos hε (mul_pos hσ (Real.sqrt_pos.2 (by positivity : (0:ℝ) < 1)))]
    · rw [not_lt] at hε1
      filter_upwards [hw.eventually_gt_atTop 0] with N hN
      rw [hcard, hv]
      have hup := tSel_le hσ.le N
      have : (0 : ℝ) ≤ tSel σ N := Nat.cast_nonneg _
      constructor
      · nlinarith
      · nlinarith


theorem equiv_sum {σ : ℝ} (hσ : 0 < σ) (hS : SidonDensity σ) :
    (fun N ↦ (#(Aset σ N + Aset σ N) : ℝ)) ~[atTop] (fun N ↦ ((#(Aset σ N)).choose 2 : ℝ)) := by
  have hE := equiv_card hσ hS
  have hc : 0 < 2 * σ / √3 := by positivity
  have hv : Tendsto (fun N : ℕ => (2 * σ / √3) * Real.sqrt N) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hk : Tendsto (fun N : ℕ => (#(Aset σ N) : ℝ)) atTop atTop := hE.symm.tendsto_atTop hv
  have hch : ∀ N : ℕ, ((#(Aset σ N)).choose 2 : ℝ) = (#(Aset σ N) : ℝ) * ((#(Aset σ N) : ℝ) - 1) / 2 :=
    fun N => Nat.cast_choose_two _ _
  apply isEquivalent_of_tendsto_one
  show Tendsto (fun N : ℕ => (#(Aset σ N + Aset σ N) : ℝ) / ((#(Aset σ N)).choose 2 : ℝ)) atTop (nhds 1)
  apply tendsto_div_one_of
  · filter_upwards [hk.eventually_ge_atTop 2] with N hN
    rw [hch]; nlinarith
  · intro ε hε
    filter_upwards [hk.eventually_ge_atTop (1 + 2 / ε), hk.eventually_ge_atTop 2] with N hN hN2
    set k : ℝ := (#(Aset σ N) : ℝ) with hkdef
    have hεk : ε * (k - 1) ≥ 2 := by
      have h1 : 2 / ε ≤ k - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hε.le
      have h3 : ε * (2 / ε) = 2 := by field_simp
      linarith
    -- lower bound  k^2 ≤ 2 u + 2 k
    have hlow : k ^ 2 ≤ 2 * (#(Aset σ N + Aset σ N) : ℝ) + 2 * k := by
      have h := aset_add_ge σ N
      have hkc : #(Aset σ N) = 2 * tSel σ N := aset_card σ N
      have h' : 2 * tSel σ N * tSel σ N ≤ #(Aset σ N + Aset σ N) + 2 * tSel σ N := by omega
      have h'' : (2 * (tSel σ N : ℝ) * tSel σ N) ≤ (#(Aset σ N + Aset σ N) : ℝ) + 2 * tSel σ N := by
        exact_mod_cast h'
      have hk2 : k = 2 * (tSel σ N : ℝ) := by rw [hkdef, hkc]; push_cast; ring
      rw [hk2]; nlinarith
    -- upper bound u ≤ (k+1) k / 2
    have hup : (#(Aset σ N + Aset σ N) : ℝ) ≤ (k + 1) * k / 2 := by
      have h := card_add_self_le (Aset σ N)
      have h' : (#(Aset σ N + Aset σ N) : ℝ) ≤ ((#(Aset σ N) + 1).choose 2 : ℕ) := by exact_mod_cast h
      have h2 : (((#(Aset σ N) + 1).choose 2 : ℕ) : ℝ) = (k + 1) * k / 2 := by
        rw [Nat.cast_choose_two]; push_cast; rw [hkdef]; ring
      linarith
    rw [hch]
    constructor
    · nlinarith
    · nlinarith

end Main

/-! ### Main conditional theorem -/

theorem quasiSidon_of_sidonDensity {σ : ℝ} (hσ : 0 < σ) (hS : SidonDensity σ) :
    IsQuasiSidonConstant (2 * σ / √3) :=
  ⟨Aset σ, aset_sub σ, equiv_card hσ hS, equiv_sum hσ hS⟩


/-! ### Sidon density from primes -/

/-- Sidon sets of density `1/2` (hence `IsQuasiSidonConstant (1/√3)`), using only Bertrand's postulate. -/
theorem sidonDensity_half : SidonDensity (1 / 2) := by
  intro ε hε
  have hev : ∀ᶠ M : ℕ in atTop, 2 / ε ≤ √(M : ℝ) ∧ 4 ≤ M :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 / ε)).and
      (Filter.eventually_ge_atTop 4)
  filter_upwards [hev] with M hM
  obtain ⟨hM, hM4⟩ := hM
  have hs2 : 2 ≤ Nat.sqrt M := Nat.le_sqrt.2 (by omega)
  have hn : Nat.sqrt M / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt M / 2) hn
  have := Fact.mk hp
  refine ⟨ruzsaSet p, ?_, ruzsaSet_sidon p, ?_⟩
  · refine (ruzsaSet_sub p).trans (Finset.Icc_subset_Icc_right ?_)
    have h1 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : p * p ≤ Nat.sqrt M * Nat.sqrt M := Nat.mul_le_mul (by omega) (by omega)
    have h3 : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
    omega
  · rw [ruzsaSet_card]
    have hsM : √(M : ℝ) < (Nat.sqrt M : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
    have hn2 : (Nat.sqrt M : ℝ) ≤ 2 * ((Nat.sqrt M / 2 : ℕ) : ℝ) + 1 := by
      have : Nat.sqrt M ≤ 2 * (Nat.sqrt M / 2) + 1 := by omega
      exact_mod_cast this
    have hpn : ((Nat.sqrt M / 2 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      have : Nat.sqrt M / 2 ≤ p - 1 := by omega
      exact_mod_cast this
    have h4 : (ε / 2) * √(M : ℝ) ≥ 1 := by
      have := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ ε / 2)
      have h5 : ε / 2 * (2 / ε) = 1 := by field_simp
      linarith
    nlinarith

/-- A consequence of the prime number theorem: primes in `(x, (1+δ)x]` for large `x`.
(Not available in the pinned Mathlib; used only as a hypothesis.) -/
def PrimeGapHyp : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (1 + δ) * x

theorem sidonDensity_one (h : PrimeGapHyp) : SidonDensity 1 := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine Filter.Eventually.of_forall (fun M => ⟨∅, Finset.empty_subset _, fun a ha => by simp at ha, ?_⟩)
    simp only [Finset.card_empty, Nat.cast_zero]
    have : (1 - ε) ≤ 0 := by linarith
    nlinarith [Real.sqrt_nonneg (M : ℝ)]
  · rw [not_le] at hε1
    have hlin : Tendsto (fun M : ℕ => (1 - ε / 2) * √(M : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hx : Tendsto (fun M : ℕ => ⌊(1 - ε / 2) * √(M : ℝ)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp hlin
    have hev2 : ∀ᶠ M : ℕ in atTop, 2 / ε ≤ √(M : ℝ) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 / ε)
    filter_upwards [hx.eventually (h (ε / 2) (half_pos hε)), hev2] with M hM hM2
    obtain ⟨p, hp, hxp, hpx⟩ := hM
    have := Fact.mk hp
    set x : ℕ := ⌊(1 - ε / 2) * √(M : ℝ)⌋₊ with hxdef
    have hs0 : 0 ≤ √(M : ℝ) := Real.sqrt_nonneg _
    have hxle : (x : ℝ) ≤ (1 - ε / 2) * √(M : ℝ) := Nat.floor_le (by
      have : 0 ≤ 1 - ε / 2 := by linarith
      positivity)
    have hxlt : (1 - ε / 2) * √(M : ℝ) < (x : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpM : (p : ℝ) ≤ √(M : ℝ) := by
      have h1 : (p : ℝ) ≤ (1 + ε / 2) * ((1 - ε / 2) * √(M : ℝ)) :=
        hpx.trans (mul_le_mul_of_nonneg_left hxle (by linarith))
      nlinarith [mul_nonneg (sq_nonneg ε) hs0]
    refine ⟨ruzsaSet p, ?_, ruzsaSet_sidon p, ?_⟩
    · refine (ruzsaSet_sub p).trans (Finset.Icc_subset_Icc_right ?_)
      have h1 : (p : ℝ) * p ≤ (M : ℝ) := by
        have := mul_self_le_mul_self (Nat.cast_nonneg p) hpM
        rwa [Real.mul_self_sqrt (Nat.cast_nonneg M)] at this
      have h2 : p * p ≤ M := by exact_mod_cast h1
      have h3 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    · rw [ruzsaSet_card]
      have hxp' : ((x : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        have : x ≤ p - 1 := by omega
        exact_mod_cast this
      have h4 : (ε / 2) * √(M : ℝ) ≥ 1 := by
        have := mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ ε / 2)
        have h5 : ε / 2 * (2 / ε) = 1 := by field_simp
        linarith
      nlinarith

/-! ### Final statements -/

/-- Unconditional (Bertrand only): `1/√3` is an attained quasi-Sidon constant. -/
theorem quasiSidon_one_div_sqrt3 : IsQuasiSidonConstant (1 / √3) := by
  have := quasiSidon_of_sidonDensity (σ := 1 / 2) (by norm_num) sidonDensity_half
  rwa [show 2 * (1 / 2 : ℝ) / √3 = 1 / √3 by ring] at this

/-- Erdős–Freud lower bound, conditional only on primes in `(x,(1+δ)x]` for large `x`
(a consequence of the prime number theorem). -/
theorem erdos_freud_lower_of_primeGap (h : PrimeGapHyp) : IsQuasiSidonConstant (2 / √3) := by
  have := quasiSidon_of_sidonDensity (σ := 1) (by norm_num) (sidonDensity_one h)
  rwa [show 2 * (1 : ℝ) / √3 = 2 / √3 by ring] at this

/-- The Sidon-density-conditional form, stated for the reader: Erdős–Freud lower bound
follows from Sidon sets of size `(1-o(1))√M` in `[1,M]`. -/
theorem erdos_freud_lower_of_sidonDensity (h : SidonDensity 1) : IsQuasiSidonConstant (2 / √3) := by
  have := quasiSidon_of_sidonDensity (σ := 1) (by norm_num) h
  rwa [show 2 * (1 : ℝ) / √3 = 2 / √3 by ring] at this

#print axioms IsSidon.card_add_ge
#print axioms efSet_card_add_ge
#print axioms card_add_self_le
#print axioms ruzsaSet_sidon
#print axioms ruzsaSet_card
#print axioms ruzsaSet_sub
#print axioms quasiSidon_of_sidonDensity
#print axioms sidonDensity_half
#print axioms sidonDensity_one
#print axioms quasiSidon_one_div_sqrt3
#print axioms erdos_freud_lower_of_primeGap
#print axioms erdos_freud_lower_of_sidonDensity

end Erdos840Sprint
