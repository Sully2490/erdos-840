module

public import Mathlib

@[expose] public section
open Finset Filter Asymptotics
open scoped Finset Pointwise
namespace Erdos840AC

/-- number of elements of `A` in the `i`-th bin `(i h, (i+1) h]`. -/
def binCount (A : Finset ℕ) (h i : ℕ) : ℕ := #(A.filter fun x => (x - 1) / h = i)

theorem sum_bins (A : Finset ℕ) (h M : ℕ) (g : ℕ → ℕ) (hb : ∀ x ∈ A, (x - 1) / h < M) :
    ∑ x ∈ A, g ((x - 1) / h) = ∑ i ∈ range M, binCount A h i * g i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := range M) (g := fun x => (x - 1) / h)
    (fun x hx => Finset.mem_range.2 (hb x hx))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∑ x ∈ A.filter (fun x => (x - 1) / h = i), g ((x - 1) / h)
      = ∑ x ∈ A.filter (fun x => (x - 1) / h = i), g i :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [this, Finset.sum_const, smul_eq_mul]; rfl

theorem bin_sum_bounds {h x : ℕ} (hh : 0 < h) (hx : 1 ≤ x) :
    h * ((x - 1) / h) + 1 ≤ x ∧ x ≤ h * ((x - 1) / h) + h := by
  have h1 := Nat.div_add_mod (x - 1) h
  have h2 := Nat.mod_lt (x - 1) hh
  omega

/-- Key counting inequality: bin-pairs in a window of `W` consecutive bin-sums versus the sumset. -/
theorem pairs_le (A : Finset ℕ) (N M h : ℕ) (hh : 0 < h) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (hN : N ≤ M * h) (s W : ℕ) :
    (∑ i ∈ range M, ∑ j ∈ range M,
        if s ≤ i + j ∧ i + j < s + W then binCount A h i * binCount A h j else 0)
      + 2 * #(A + A) ≤ 2 * ((W + 1) * h) + #A * #A + #A := by
  classical
  have hb : ∀ x ∈ A, (x - 1) / h < M := by
    intro x hx
    obtain ⟨h1, h2⟩ := hA x hx
    rw [Nat.div_lt_iff_lt_mul hh]
    have : x - 1 < N := by omega
    nlinarith
  set T : Finset ℕ := Finset.Ioc (s * h) ((s + W + 1) * h) with hT
  have hTcard : #T = (W + 1) * h := by
    rw [hT, Nat.card_Ioc]; rw [show (s + W + 1) * h = s * h + (W + 1) * h by ring]; omega
  -- ordered pairs
  set O : Finset (ℕ × ℕ) := (A ×ˢ A).filter
      (fun p => s ≤ (p.1 - 1) / h + (p.2 - 1) / h ∧ (p.1 - 1) / h + (p.2 - 1) / h < s + W) with hO
  have hsum : (∑ i ∈ range M, ∑ j ∈ range M,
        if s ≤ i + j ∧ i + j < s + W then binCount A h i * binCount A h j else 0) = #O := by
    have e1 : ∀ i : ℕ, (∑ y ∈ A, if s ≤ i + (y - 1) / h ∧ i + (y - 1) / h < s + W then 1 else 0)
        = ∑ j ∈ range M, binCount A h j * (if s ≤ i + j ∧ i + j < s + W then 1 else 0) := fun i =>
      sum_bins A h M (fun j => if s ≤ i + j ∧ i + j < s + W then 1 else 0) hb
    have e2 : #O = ∑ x ∈ A, ∑ y ∈ A,
        (if s ≤ (x - 1) / h + (y - 1) / h ∧ (x - 1) / h + (y - 1) / h < s + W then 1 else 0) := by
      rw [hO, Finset.card_filter, Finset.sum_product]
    rw [e2]
    have e3 := sum_bins A h M (fun i => ∑ y ∈ A,
      if s ≤ i + (y - 1) / h ∧ i + (y - 1) / h < s + W then 1 else 0) hb
    rw [e3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hc : s ≤ i + j ∧ i + j < s + W <;> simp [hc]
  rw [hsum]
  -- O ⊆ pairs whose sum lies in T
  have hOT : ∀ p ∈ O, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ∈ T := by
    intro p hp
    rw [hO, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h1, h2⟩, hs1, hs2⟩ := hp
    refine ⟨h1, h2, ?_⟩
    obtain ⟨a1, a2⟩ := bin_sum_bounds hh (hA _ h1).1
    obtain ⟨b1, b2⟩ := bin_sum_bounds hh (hA _ h2).1
    set q1 := (p.1 - 1) / h
    set q2 := (p.2 - 1) / h
    rw [hT, Finset.mem_Ioc]
    have c1 : s * h ≤ (q1 + q2) * h := Nat.mul_le_mul_right _ hs1
    have c2 : (q1 + q2 + 1) * h ≤ (s + W) * h := Nat.mul_le_mul_right _ hs2
    constructor
    · nlinarith
    · nlinarith
  -- sym2 image
  let f : Sym2 ℕ → ℕ := Sym2.lift ⟨fun a b : ℕ => a + b, fun a b => add_comm a b⟩
  have hf : ∀ a b, f s(a, b) = a + b := fun a b => rfl
  set PT : Finset (Sym2 ℕ) := A.sym2.filter (fun z => f z ∈ T) with hPT
  have h1 : #O ≤ 2 * #PT := by
    have hmap : O.image (fun p => s(p.1, p.2)) ⊆ PT := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨a1, a2, a3⟩ := hOT p hp
      rw [hPT, Finset.mem_filter]
      exact ⟨Finset.mk_mem_sym2_iff.2 ⟨a1, a2⟩, by rw [hf]; exact a3⟩
    calc #O ≤ 2 * #(O.image (fun p => s(p.1, p.2))) := by
          apply Finset.card_le_mul_card_image
          intro z hz
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
          have hsub : O.filter (fun q => s(q.1, q.2) = s(p.1, p.2)) ⊆ {p, p.swap} := by
            intro q hq
            have := (Finset.mem_filter.1 hq).2
            rcases Sym2.eq_iff.1 this with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · simp [Finset.mem_insert, Prod.ext_iff, e1, e2]
            · simp [Finset.mem_insert, Prod.ext_iff, e1, e2]
          calc #(O.filter (fun q => s(q.1, q.2) = s(p.1, p.2))) ≤ #({p, p.swap} : Finset (ℕ × ℕ)) :=
                Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
      _ ≤ 2 * #PT := Nat.mul_le_mul_left _ (Finset.card_le_card hmap)
  -- count of sumset outside T
  have h2 : #(A + A) ≤ #((A + A) \ T) + #T := Finset.card_le_card_sdiff_add_card
  have h3 : #((A + A) \ T) ≤ #(A.sym2.filter (fun z => ¬ f z ∈ T)) := by
    have hsub : (A + A) \ T ⊆ (A.sym2.filter (fun z => ¬ f z ∈ T)).image f := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_sdiff.1 ht
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 ht1
      exact Finset.mem_image.2 ⟨s(a, b), Finset.mem_filter.2
        ⟨Finset.mk_mem_sym2_iff.2 ⟨ha, hb⟩, by rw [hf]; exact ht2⟩, hf a b⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h4 : #PT + #(A.sym2.filter (fun z => ¬ f z ∈ T)) = #A.sym2 := by
    rw [hPT]; exact Finset.card_filter_add_card_filter_not _
  have h5 : 2 * #A.sym2 = #A * #A + #A := by
    rw [Finset.card_sym2, Nat.choose_two_right]
    have := Nat.even_mul_succ_self #A
    have h6 : (#A + 1) * (#A + 1 - 1) = #A * (#A + 1) := by
      rw [Nat.add_sub_cancel]; ring
    rw [h6, Nat.mul_div_cancel' this.two_dvd]; ring
  omega

end Erdos840AC
