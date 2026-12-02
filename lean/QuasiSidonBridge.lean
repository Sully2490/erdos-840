/-
Copyright 2026 Sean Edward Sullivan.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import C1aLowerBound.Proof

/-!
# Finite box-smoothing bridge: `C_{1a} ≥ 131/100` implies `c ≤ √(400/131)` for quasi-Sidon sets

Let `A ⊆ {1, …, N}`, `k = |A|`, and `D = k² + k - 2|A + A| ≥ 0` (so `D/2` is the number of
coincidences among the sums `a + b`, `a ≤ b`). For an integer box width `L ≥ 1` put a box of width
`L` at each `a ∈ A`, rescale `[1, N + L]` onto `[-1/4, 1/4]`, and normalise to unit mass. The
autoconvolution of this step function is bounded at every point by counting:

* ordered pairs `(a, b)` contribute a tent depending only on `a + b`;
* a sum with `r` unordered representations contributes at most `1 + (r - 1)` tents of height `≤ L`;
* the tents attached to distinct integer sums overlap with multiplicity at most `L + 1`.

Applying the Lean-verified lower bound `C_{1a} ≥ 131/100` of P. Akhtyamov
(`C1aLower.normalized_bound_131_div_100`, Apache-2.0, PALOMAR-2026-11-27-000088 v2) to this
function gives the finite inequality `box_ineq`:

  `(131/100) k² L ≤ 2 (N + L) (2 (L + 1) + D)`.

Taking `L = ⌊N/M⌋ + 1`, letting `N → ∞` along a quasi-Sidon sequence and then `M → ∞` gives
`c² ≤ 400/131`. No weak limits or measure-theoretic compactness are used: the only analysis is
the integration of finitely many indicator functions of intervals.
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped Finset Pointwise

namespace QuasiSidonBridge

/-! ### Indicators of closed intervals -/

/-- the indicator function of `[a, b]`. -/
noncomputable def ind (a b x : ℝ) : ℝ := (Set.Icc a b).indicator (fun _ => (1 : ℝ)) x

lemma ind_eq (a b x : ℝ) : ind a b x = if a ≤ x ∧ x ≤ b then 1 else 0 := by
  simp only [ind, Set.indicator_apply, Set.mem_Icc]

lemma ind_congr {a b x c d y : ℝ} (h : a ≤ x ∧ x ≤ b ↔ c ≤ y ∧ y ≤ d) :
    ind a b x = ind c d y := by
  rw [ind_eq, ind_eq]
  simp only [h]

lemma ind_nonneg (a b x : ℝ) : 0 ≤ ind a b x := by
  rw [ind_eq]; split_ifs <;> norm_num

lemma ind_le_one (a b x : ℝ) : ind a b x ≤ 1 := by
  rw [ind_eq]; split_ifs <;> norm_num

lemma ind_measurable (a b : ℝ) : Measurable (ind a b) :=
  measurable_const.indicator measurableSet_Icc

lemma ind_integrable (a b : ℝ) : Integrable (ind a b) :=
  (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc

lemma ind_memLp (a b : ℝ) : MemLp (ind a b) 2 :=
  memLp_indicator_const 2 measurableSet_Icc (1 : ℝ) (Or.inr (by simp [Real.volume_Icc]))

lemma integral_ind {a b : ℝ} (hab : a ≤ b) : ∫ x, ind a b x = b - a := by
  unfold ind
  rw [integral_indicator_const _ measurableSet_Icc]
  simp [Real.volume_real_Icc, hab]

lemma ind_mul_integrable (a b c d t : ℝ) :
    Integrable (fun x => ind a b (t - x) * ind c d x) := by
  refine (ind_integrable c d).mono ?_ ?_
  · exact (((ind_measurable a b).comp (measurable_const.sub measurable_id)).mul
      (ind_measurable c d)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind_nonneg _ _ _)
      (ind_nonneg _ _ _)), abs_of_nonneg (ind_nonneg _ _ _)]
    exact mul_le_of_le_one_left (ind_nonneg _ _ _) (ind_le_one _ _ _)

lemma ind_mul_ind_integrable (a b c d : ℝ) :
    Integrable (fun y => ind a b y * ind c d y) := by
  refine (ind_integrable a b).mono ?_ ?_
  · exact ((ind_measurable a b).mul (ind_measurable c d)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind_nonneg _ _ _)
      (ind_nonneg _ _ _)), abs_of_nonneg (ind_nonneg _ _ _)]
    exact mul_le_of_le_one_right (ind_nonneg _ _ _) (ind_le_one _ _ _)

/-! ### The overlap of two boxes -/

/-- overlap of `[0, ℓ]` with `[u - ℓ, u]`: the autoconvolution of two width-`ℓ` boxes. -/
noncomputable def tent (ℓ u : ℝ) : ℝ := ∫ y, ind 0 ℓ y * ind (u - ℓ) u y

lemma integral_pair (P Q ℓ t : ℝ) :
    ∫ x, ind P (P + ℓ) (t - x) * ind Q (Q + ℓ) x = tent ℓ (t - P - Q) := by
  rw [← integral_add_right_eq_self
    (fun x => ind P (P + ℓ) (t - x) * ind Q (Q + ℓ) x) Q]
  unfold tent
  congr 1; funext y
  rw [mul_comm]
  congr 1
  · exact ind_congr (by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
  · exact ind_congr (by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)

lemma tent_nonneg (ℓ u : ℝ) : 0 ≤ tent ℓ u :=
  integral_nonneg fun _ => mul_nonneg (ind_nonneg _ _ _) (ind_nonneg _ _ _)

lemma tent_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u : ℝ) : tent ℓ u ≤ ℓ := by
  unfold tent
  calc ∫ y, ind 0 ℓ y * ind (u - ℓ) u y ≤ ∫ y, ind 0 ℓ y :=
        integral_mono (ind_mul_ind_integrable _ _ _ _) (ind_integrable _ _)
          fun _ => mul_le_of_le_one_right (ind_nonneg _ _ _) (ind_le_one _ _ _)
    _ = ℓ := by rw [integral_ind hℓ, sub_zero]

/-! ### Tents at distinct integer positions overlap with multiplicity at most `L + 1` -/

lemma card_window_le (S : Finset ℕ) {σ : ℝ} (hσ : 0 < σ) (L : ℕ) (s y : ℝ) :
    #(S.filter (fun n : ℕ => s - (n : ℝ) * σ - L * σ ≤ y ∧ y ≤ s - (n : ℝ) * σ)) ≤ L + 1 := by
  set T := S.filter (fun n : ℕ => s - (n : ℝ) * σ - L * σ ≤ y ∧ y ≤ s - (n : ℝ) * σ) with hT
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty]; omega
  · set m := T.min' h
    have hm : m ∈ T := T.min'_mem h
    have hsub : T ⊆ Finset.Icc m (m + L) := by
      intro n hn
      have h1 : m ≤ n := T.min'_le n hn
      have hn' := (Finset.mem_filter.1 hn).2
      have hm' := (Finset.mem_filter.1 hm).2
      have h2 : (n : ℝ) * σ ≤ ((m : ℝ) + L) * σ := by nlinarith [hn'.2, hm'.1]
      have h3 : (n : ℝ) ≤ (m : ℝ) + L := le_of_mul_le_mul_right h2 hσ
      have h4 : n ≤ m + L := by exact_mod_cast h3
      exact Finset.mem_Icc.2 ⟨h1, h4⟩
    calc #T ≤ #(Finset.Icc m (m + L)) := Finset.card_le_card hsub
      _ = L + 1 := by rw [Nat.card_Icc]; omega

lemma sum_tent_le (S : Finset ℕ) {σ : ℝ} (hσ : 0 < σ) (L : ℕ) (s : ℝ) :
    ∑ n ∈ S, tent (L * σ) (s - n * σ) ≤ L * σ * ((L : ℝ) + 1) := by
  have hℓ : (0 : ℝ) ≤ L * σ := by positivity
  unfold tent
  rw [← integral_finsetSum S (fun n _ => ind_mul_ind_integrable _ _ _ _)]
  calc ∫ y, ∑ n ∈ S, ind 0 (L * σ) y * ind (s - n * σ - L * σ) (s - n * σ) y
        ≤ ∫ y, ind 0 (L * σ) y * ((L : ℝ) + 1) := by
          refine integral_mono (integrable_finsetSum S fun n _ => ind_mul_ind_integrable _ _ _ _)
            ((ind_integrable _ _).mul_const _) fun y => ?_
          simp only
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _ _ _)
          have hc : ∑ n ∈ S, ind (s - n * σ - L * σ) (s - n * σ) y
              = (#(S.filter (fun n : ℕ => s - (n : ℝ) * σ - L * σ ≤ y ∧ y ≤ s - (n : ℝ) * σ)) : ℝ) := by
            simp only [ind_eq]
            rw [Finset.sum_boole]
          rw [hc]
          exact_mod_cast card_window_le S hσ L s y
    _ = L * σ * ((L : ℝ) + 1) := by
          rw [integral_mul_const, integral_ind hℓ, sub_zero]

/-! ### Grouping ordered pairs by their sums -/

lemma two_mul_card_sym2 (A : Finset ℕ) : 2 * #A.sym2 = #A * #A + #A := by
  rw [Finset.card_sym2, Nat.choose_two_right]
  have := Nat.even_mul_succ_self #A
  have h6 : (#A + 1) * (#A + 1 - 1) = #A * (#A + 1) := by
    rw [Nat.add_sub_cancel]; ring
  rw [h6, Nat.mul_div_cancel' this.two_dvd]; ring

lemma card_add_self_le (A : Finset ℕ) : #(A + A) ≤ #A.sym2 := by
  have hsub : A + A ⊆ A.sym2.image (Sym2.lift ⟨fun a b : ℕ => a + b, fun a b => add_comm a b⟩) := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hs
    exact Finset.mem_image.2 ⟨s(a, b), Finset.mk_mem_sym2_iff.2 ⟨ha, hb⟩, by simp⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma sum_pairs_le (A : Finset ℕ) (G : ℕ → ℝ) {ℓ : ℝ} (hG0 : ∀ n, 0 ≤ G n)
    (hGl : ∀ n, G n ≤ ℓ) :
    ∑ p ∈ A ×ˢ A, G (p.1 + p.2)
      ≤ 2 * ∑ n ∈ A + A, G n + ℓ * ((#A : ℝ) ^ 2 + #A - 2 * #(A + A)) := by
  classical
  let f : Sym2 ℕ → ℕ := Sym2.lift ⟨fun a b : ℕ => a + b, fun a b => add_comm a b⟩
  have hf : ∀ a b, f s(a, b) = a + b := fun a b => rfl
  -- step a: ordered pairs → unordered pairs
  have hmaps : ∀ p ∈ A ×ˢ A, s(p.1, p.2) ∈ A.sym2 := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact Finset.mk_mem_sym2_iff.2 ⟨h1, h2⟩
  have ha : ∑ p ∈ A ×ˢ A, G (p.1 + p.2) ≤ 2 * ∑ z ∈ A.sym2, G (f z) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hc : ∀ p ∈ (A ×ˢ A).filter (fun p => s(p.1, p.2) = z), G (p.1 + p.2) = G (f z) := by
      intro p hp
      rw [← (Finset.mem_filter.1 hp).2, hf]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hG0 _)
    have hcard : #((A ×ˢ A).filter (fun p => s(p.1, p.2) = z)) ≤ 2 := by
      induction z using Sym2.ind with
      | h a b =>
        have hsub : (A ×ˢ A).filter (fun p => s(p.1, p.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
          intro q hq
          have := (Finset.mem_filter.1 hq).2
          rcases Sym2.eq_iff.1 this with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · simp [Finset.mem_insert, Prod.ext_iff, e1, e2]
          · simp [Finset.mem_insert, Prod.ext_iff, e1, e2]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    exact_mod_cast hcard
  -- step b: unordered pairs → distinct sums
  have hmaps2 : ∀ z ∈ A.sym2, f z ∈ A + A := by
    intro z hz
    induction z using Sym2.ind with
    | h a b =>
      obtain ⟨h1, h2⟩ := Finset.mk_mem_sym2_iff.1 hz
      rw [hf]; exact Finset.add_mem_add h1 h2
  have hb : ∑ z ∈ A.sym2, G (f z) ≤ ∑ n ∈ A + A, G n + ℓ * ((#A.sym2 : ℝ) - #(A + A)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
    have hcardsum : (#A.sym2 : ℝ) = ∑ n ∈ A + A, (#(A.sym2.filter (fun z => f z = n)) : ℝ) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps2]; push_cast; rfl
    have hAA : (#(A + A) : ℝ) = ∑ n ∈ A + A, (1 : ℝ) := by simp
    rw [hcardsum, hAA, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hc : ∀ z ∈ A.sym2.filter (fun z => f z = n), G (f z) = G n :=
      fun z hz => by rw [(Finset.mem_filter.1 hz).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hpos : (1 : ℝ) ≤ #(A.sym2.filter (fun z => f z = n)) := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hn
      have : 0 < #(A.sym2.filter (fun z => f z = a + b)) :=
        Finset.card_pos.2 ⟨s(a, b), Finset.mem_filter.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨ha, hb⟩, hf a b⟩⟩
      exact_mod_cast this
    nlinarith [hG0 n, hGl n]
  have h2 : (2 * #A.sym2 : ℝ) = (#A : ℝ) ^ 2 + #A := by
    have := two_mul_card_sym2 A
    have h' : ((2 * #A.sym2 : ℕ) : ℝ) = ((#A * #A + #A : ℕ) : ℝ) := by rw [this]
    push_cast at h'; rw [h']; ring
  have hℓ : 0 ≤ ℓ := (hG0 0).trans (hGl 0)
  calc ∑ p ∈ A ×ˢ A, G (p.1 + p.2) ≤ 2 * ∑ z ∈ A.sym2, G (f z) := ha
    _ ≤ 2 * (∑ n ∈ A + A, G n + ℓ * ((#A.sym2 : ℝ) - #(A + A))) := by linarith
    _ = 2 * ∑ n ∈ A + A, G n + ℓ * ((#A : ℝ) ^ 2 + #A - 2 * #(A + A)) := by
      rw [← h2]; ring


/-! ### The finite inequality from `C_{1a} ≥ 131/100` -/

/-- **Finite box-smoothing inequality.** For `A ⊆ {1, …, N}` with `k = |A| ≥ 1` and any integer box
width `L ≥ 1`, the Lean-verified bound `C_{1a} ≥ 131/100` (P. Akhtyamov) gives
`(131/100) k² L ≤ 2 (N + L) (2 (L + 1) + (k² + k - 2 |A + A|))`. -/
theorem box_ineq (A : Finset ℕ) (N L : ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (hk : 0 < #A)
    (hL : 0 < L) :
    (131 / 100 : ℝ) * (#A : ℝ) ^ 2 * L
      ≤ 2 * ((N : ℝ) + L) * (2 * ((L : ℝ) + 1) + ((#A : ℝ) ^ 2 + #A - 2 * #(A + A))) := by
  classical
  have hk0 : (0 : ℝ) < #A := by exact_mod_cast hk
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hW : (0 : ℝ) < (N : ℝ) + L := by positivity
  set D : ℝ := (#A : ℝ) ^ 2 + #A - 2 * #(A + A) with hD
  set σ : ℝ := 1 / (2 * ((N : ℝ) + L)) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσW : ((N : ℝ) + L) * σ = 1 / 2 := by rw [hσ]; field_simp
  set ℓ : ℝ := L * σ with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set α : ℕ → ℝ := fun a => (a : ℝ) * σ - 1 / 4 - σ with hα
  set g : ℝ → ℝ := fun x => ∑ a ∈ A, ind (α a) (α a + ℓ) x with hg
  set cc : ℝ := 1 / ((#A : ℝ) * ℓ) with hcc
  have hcc0 : 0 < cc := by positivity
  set h : ℝ → ℝ := fun x => cc * g x with hh
  -- properties of `g` and `h`
  have hg_meas : Measurable g := Finset.measurable_fun_sum A fun a _ => ind_measurable _ _
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun a _ => ind_nonneg _ _ _
  have hg_int : Integrable g := integrable_finsetSum A fun a _ => ind_integrable _ _
  have hg_l2 : MemLp g 2 := memLp_finsetSum A fun a _ => ind_memLp _ _
  have hg_supp : ∀ x, 1 / 4 < |x| → g x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨h1, h2⟩ := hA a ha
    have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) ≤ N := by exact_mod_cast h2
    have e1 : -1 / 4 ≤ α a := by
      simp only [hα]; nlinarith [mul_nonneg (sub_nonneg.2 h1') hσ0.le]
    have e2 : α a + ℓ ≤ 1 / 4 := by
      simp only [hα, hℓ]
      have : 0 ≤ ((N : ℝ) + 1 - a) * σ := mul_nonneg (by linarith) hσ0.le
      nlinarith
    rw [ind_eq]
    split_ifs with hc
    · obtain ⟨hx1, hx2⟩ := hc
      rcases lt_abs.1 hx with hx' | hx' <;> linarith
    · rfl
  have hg_one : ∫ x, g x = (#A : ℝ) * ℓ := by
    rw [hg, integral_finsetSum A fun a _ => ind_integrable _ _]
    rw [Finset.sum_congr rfl fun a _ => integral_ind (by linarith : α a ≤ α a + ℓ)]
    simp
  have hh_meas : Measurable h := hg_meas.const_mul cc
  have hh0 : ∀ x, 0 ≤ h x := fun x => mul_nonneg hcc0.le (hg0 x)
  have hh_supp : ∀ x, 1 / 4 < |x| → h x = 0 := fun x hx => by
    simp only [hh]; rw [hg_supp x hx, mul_zero]
  have hh_l2 : MemLp h 2 := hg_l2.const_mul cc
  have hh_int : Integrable h := hg_int.const_mul cc
  have hh_one : ∫ x, h x = 1 := by
    rw [hh, integral_const_mul, hg_one, hcc]; field_simp
  -- the autoconvolution of `g` as a sum of tents indexed by ordered pairs
  have hconv_g : ∀ t, C1aLower.conv g t
      = ∑ p ∈ A ×ˢ A, tent ℓ ((t + 1 / 2 + 2 * σ) - ((p.1 + p.2 : ℕ) : ℝ) * σ) := by
    intro t
    unfold C1aLower.conv
    have e : ∀ x, g (t - x) * g x = ∑ p ∈ A ×ˢ A,
        ind (α p.1) (α p.1 + ℓ) (t - x) * ind (α p.2) (α p.2 + ℓ) x := by
      intro x
      simp only [hg]
      rw [Finset.sum_mul_sum, Finset.sum_product]
    simp_rw [e]
    rw [integral_finsetSum _ fun p _ => ind_mul_integrable _ _ _ _ _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_pair]
    congr 1
    simp only [hα]
    push_cast
    ring
  have hconv_g_le : ∀ t, C1aLower.conv g t ≤ ℓ * (2 * ((L : ℝ) + 1) + D) := by
    intro t
    rw [hconv_g t]
    set s0 : ℝ := t + 1 / 2 + 2 * σ
    have hP2 := sum_pairs_le A (fun n => tent ℓ (s0 - (n : ℝ) * σ))
      (fun n => tent_nonneg _ _) (fun n => tent_le hℓ0.le _)
    have hP3 : ∑ n ∈ A + A, tent ℓ (s0 - (n : ℝ) * σ) ≤ ℓ * ((L : ℝ) + 1) :=
      sum_tent_le (A + A) hσ0 L s0
    rw [hD]
    nlinarith
  have hconv_h : ∀ t, C1aLower.conv h t = cc ^ 2 * C1aLower.conv g t := by
    intro t
    unfold C1aLower.conv
    rw [← integral_const_mul]
    congr 1; funext x; simp only [hh]; ring
  have key := C1aLower.normalized_bound_131_div_100 h hh_meas hh0 hh_supp hh_l2 hh_int hh_one
    (cc ^ 2 * (ℓ * (2 * ((L : ℝ) + 1) + D))) (fun t _ => by
      rw [hconv_h t]
      exact mul_le_mul_of_nonneg_left (hconv_g_le t) (by positivity))
  -- algebra
  set X : ℝ := 2 * ((L : ℝ) + 1) + D with hX
  have e1 : cc ^ 2 * (ℓ * X) = X / ((#A : ℝ) ^ 2 * ℓ) := by
    rw [hcc]; field_simp
  rw [e1, le_div_iff₀ (by positivity)] at key
  have e2 : ℓ * (2 * ((N : ℝ) + L)) = L := by
    rw [hℓ]; linear_combination (2 * (L : ℝ)) * hσW
  calc (131 / 100 : ℝ) * (#A : ℝ) ^ 2 * L
      = (131 / 100 * ((#A : ℝ) ^ 2 * ℓ)) * (2 * ((N : ℝ) + L)) := by
        linear_combination (-(131 / 100) * (#A : ℝ) ^ 2) * e2
    _ ≤ X * (2 * ((N : ℝ) + L)) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = 2 * ((N : ℝ) + L) * X := by ring


/-! ### Passing to the limit along a quasi-Sidon sequence -/

/-- The quasi-Sidon-constant predicate, verbatim from Google DeepMind's `formal-conjectures`
(`FormalConjectures/ErdosProblems/840.lean`, Apache-2.0). -/
def IsQuasiSidonConstant (c : ℝ) : Prop :=
  ∃ A : ℕ → Finset ℕ, (∀ N, A N ⊆ Finset.Icc 1 N) ∧
    (fun N ↦ (#(A N) : ℝ)) ~[atTop] (fun N ↦ c * Real.sqrt N) ∧
    (fun N ↦ (#(A N + A N) : ℝ)) ~[atTop] (fun N ↦ ((#(A N)).choose 2 : ℝ))

/-- `box_ineq` with the box width `L = ⌊N/M⌋ + 1`. -/
theorem ev_box {A : Finset ℕ} {N M : ℕ} (hM : 0 < M) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (hk : 0 < #A) :
    (131 / 100 : ℝ) * (#A : ℝ) ^ 2
      ≤ 4 * ((N : ℝ) + N / M + M + 2) + 2 * ((M : ℝ) + 1) * ((#A : ℝ) ^ 2 + #A - 2 * #(A + A)) := by
  set L : ℕ := N / M + 1 with hLdef
  have hL : 0 < L := Nat.succ_pos _
  have key := box_ineq A N L hA hk hL
  set D : ℝ := (#A : ℝ) ^ 2 + #A - 2 * #(A + A) with hD
  have hD0 : 0 ≤ D := by
    have h1 := card_add_self_le A
    have h2 := two_mul_card_sym2 A
    have h3 : 2 * #(A + A) ≤ #A * #A + #A := by omega
    have h4 : ((2 * #(A + A) : ℕ) : ℝ) ≤ ((#A * #A + #A : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    rw [hD]; nlinarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hNL : (N : ℝ) ≤ L * M := by
    have h1 : N < M * (N / M + 1) := Nat.lt_mul_div_succ N hM
    have h2 : N ≤ L * M := by rw [hLdef, mul_comm]; omega
    exact_mod_cast h2
  have hLup : (L : ℝ) ≤ N / M + 1 := by
    rw [hLdef]; push_cast
    have : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
    linarith
  have hNM : (N : ℝ) / M * M = N := by field_simp
  have e1 : ((N : ℝ) + L) * (L + 1) ≤ L * ((N : ℝ) + N / M + M + 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hLup hL0.le]
  have e2 : ((N : ℝ) + L) * D ≤ L * ((M : ℝ) + 1) * D := by
    apply mul_le_mul_of_nonneg_right _ hD0; nlinarith
  have e3 : (131 / 100 : ℝ) * (#A : ℝ) ^ 2 * L
      ≤ L * (4 * ((N : ℝ) + N / M + M + 2) + 2 * ((M : ℝ) + 1) * D) := by
    nlinarith
  have e4 : (131 / 100 : ℝ) * (#A : ℝ) ^ 2 * L
      ≤ (4 * ((N : ℝ) + N / M + M + 2) + 2 * ((M : ℝ) + 1) * D) * L := by linarith
  exact le_of_mul_le_mul_right e4 hL0

/-- If `c > 0` is a quasi-Sidon constant, then `(131/100) c² ≤ 4 (1 + 1/M)` for every `M ≥ 1`. -/
theorem reduction_box {c : ℝ} {M : ℕ} (hM : 0 < M) (hc0 : 0 < c) (hc : IsQuasiSidonConstant c) :
    (131 / 100 : ℝ) * c ^ 2 ≤ 4 * (1 + 1 / M) := by
  obtain ⟨A, hAsub, h1, h2⟩ := hc
  set kk : ℕ → ℝ := fun N => (#(A N) : ℝ) with hkk
  set ss : ℕ → ℝ := fun N => (#(A N + A N) : ℝ) with hss
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hsqpos : ∀ᶠ N : ℕ in atTop, 0 < Real.sqrt (N : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact Real.sqrt_pos.2 (by exact_mod_cast hN)
  have ha : Tendsto (fun N : ℕ => kk N / Real.sqrt N) atTop (nhds c) := by
    have h1' := (isEquivalent_iff_tendsto_one (by
      filter_upwards [hsqpos] with N hN
      exact mul_ne_zero hc0.ne' hN.ne')).1 h1
    have := h1'.const_mul c
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hsqpos] with N hN
    simp only [Pi.div_apply]; field_simp
  have hkinf : Tendsto kk atTop atTop := by
    have := Filter.Tendsto.pos_mul_atTop hc0 ha hsqrt
    refine this.congr' ?_
    filter_upwards [hsqpos] with N hN
    field_simp
  have hNpos : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < N := by
    filter_upwards [eventually_gt_atTop 0] with N hN; exact_mod_cast hN
  have hb : Tendsto (fun N : ℕ => kk N ^ 2 / N) atTop (nhds (c ^ 2)) := by
    have := ha.pow 2
    refine this.congr' ?_
    filter_upwards [hNpos] with N hN
    rw [div_pow, Real.sq_sqrt hN.le]
  have hd : Tendsto (fun N : ℕ => kk N / N) atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / Real.sqrt N) atTop (nhds 0) := by
      refine (tendsto_inv_atTop_zero.comp hsqrt).congr (fun N => ?_)
      simp [one_div]
    have := ha.mul h0
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hsqpos, hNpos] with N hN hN'
    rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hN'.le]
  have hk2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ kk N := hkinf.eventually_ge_atTop 2
  have he : Tendsto (fun N : ℕ => ss N / N) atTop (nhds (c ^ 2 / 2)) := by
    have hch : ∀ N, (((#(A N)).choose 2 : ℕ) : ℝ) = kk N * (kk N - 1) / 2 := fun N => by
      rw [Nat.cast_choose_two]
    have hne : ∀ᶠ N : ℕ in atTop, (((#(A N)).choose 2 : ℕ) : ℝ) ≠ 0 := by
      filter_upwards [hk2] with N hN
      rw [hch]; have : 0 < kk N - 1 := by linarith
      have : 0 < kk N := by linarith
      positivity
    have h2' := (isEquivalent_iff_tendsto_one hne).1 h2
    have hinv : Tendsto (fun N : ℕ => 1 - 1 / kk N) atTop (nhds 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hkinf.inv_tendsto_atTop)
      simpa using this.congr' (by filter_upwards with N; simp)
    have h3 := (h2'.mul (hb.mul hinv)).div_const 2
    have h4 : Tendsto (fun N : ℕ => ss N / N) atTop (nhds (1 * (c ^ 2 * 1) / 2)) := by
      refine h3.congr' ?_
      filter_upwards [hk2, hNpos] with N hN hN'
      have : 0 < kk N := by linarith
      have hk1 : kk N - 1 ≠ 0 := (by linarith : (0 : ℝ) < kk N - 1).ne'
      have hk0 : kk N ≠ 0 := this.ne'
      have hN0 : (N : ℝ) ≠ 0 := hN'.ne'
      simp only [Pi.div_apply, hch]
      field_simp
    simpa using h4
  have hev : ∀ᶠ N : ℕ in atTop, (131 / 100 : ℝ) * (kk N ^ 2 / N) ≤
      4 * (1 + 1 / M + (M + 2) / N) + 2 * ((M : ℝ) + 1) * (kk N ^ 2 / N + kk N / N - 2 * (ss N / N)) := by
    filter_upwards [hk2, hNpos] with N hN hN'
    have hkpos : 0 < #(A N) := by
      have : (0 : ℝ) < (#(A N) : ℝ) := by
        have : (2 : ℝ) ≤ (#(A N) : ℝ) := hN
        linarith
      exact_mod_cast this
    have hAN : ∀ x ∈ A N, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.1 (hAsub N hx)
    have key := ev_box (M := M) hM hAN hkpos
    have hkk' : (kk N) = (#(A N) : ℝ) := rfl
    have hss' : (ss N) = (#(A N + A N) : ℝ) := rfl
    rw [← hkk', ← hss'] at key
    have hM0 : (M : ℝ) ≠ 0 := by have : (0 : ℝ) < M := by exact_mod_cast hM
                                 exact this.ne'
    have : (131 / 100 : ℝ) * (kk N ^ 2 / N) = ((131 / 100) * kk N ^ 2) / N := by ring
    rw [this, div_le_iff₀ hN']
    have e : (4 * (1 + 1 / M + (M + 2) / N) + 2 * ((M : ℝ) + 1) *
        (kk N ^ 2 / N + kk N / N - 2 * (ss N / N))) * N
        = 4 * ((N : ℝ) + N / M + M + 2) + 2 * ((M : ℝ) + 1) * (kk N ^ 2 + kk N - 2 * ss N) := by
      field_simp
      ring
    rw [e]; exact key
  have hlim : Tendsto (fun N : ℕ => 4 * (1 + 1 / (M : ℝ) + (M + 2) / N) +
      2 * ((M : ℝ) + 1) * (kk N ^ 2 / N + kk N / N - 2 * (ss N / N))) atTop
      (nhds (4 * (1 + 1 / (M : ℝ) + 0) + 2 * ((M : ℝ) + 1) * (c ^ 2 + 0 - 2 * (c ^ 2 / 2)))) := by
    have t1 : Tendsto (fun N : ℕ => ((M : ℝ) + 2) / N) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.add t1).const_mul 4 |>.add
      (tendsto_const_nhds.mul ((hb.add hd).sub (he.const_mul 2)))
  have := le_of_tendsto_of_tendsto (hb.const_mul (131 / 100)) hlim hev
  have e : 4 * (1 + 1 / (M : ℝ) + 0) + 2 * ((M : ℝ) + 1) * (c ^ 2 + 0 - 2 * (c ^ 2 / 2))
      = 4 * (1 + 1 / M) := by ring
  rw [e] at this
  exact this

/-- **Main theorem.** Every quasi-Sidon constant satisfies `c ≤ √(400/131) = 1.74740…`. -/
theorem quasiSidon_le_sqrt_400_131 {c : ℝ} (hc : IsQuasiSidonConstant c) :
    c ≤ Real.sqrt (400 / 131) := by
  rcases le_or_gt c 0 with h0 | h0
  · exact h0.trans (Real.sqrt_nonneg _)
  · have hM : ∀ᶠ M : ℕ in atTop, (131 / 100 : ℝ) * c ^ 2 ≤ 4 * (1 + 1 / (M : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with M hM
      exact reduction_box hM h0 hc
    have hlim : Tendsto (fun M : ℕ => 4 * (1 + 1 / (M : ℝ))) atTop (nhds (4 * (1 + 0))) :=
      (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).const_mul 4
    have h1 := ge_of_tendsto hlim hM
    apply Real.le_sqrt_of_sq_le
    linarith

end QuasiSidonBridge
