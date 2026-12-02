/-
Copyright 2026 Pavel Akhtyamov.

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

public import C1aLowerBound.Defs

/-!
# Proof of $C_{1a} \ge 131/100$ via 9-Tent + $-c\cosh(16t)$ Schur-Complement Kernel

Formal proof of `C1aLower.C1a_ge_131_div_100 : (131 / 100 : ℝ) ≤ Constant1a.C1a`:

- **Blocks A–B**: box and tent kernels, convolutions, inner products, Cauchy-Schwarz bounds,
  and autoconvolution/autocorrelation upper bounds (`eq1_bound`, `eq2_bound_psi`).
- **Block C**: physical-space 2-witness Bessel / Cauchy-Schwarz bound against a 9-tent +
  `-c * cosh(16 t)` kernel (`normalized_bound_131_div_100`, `C1a_ge_of_normalized_bound`).
- **Block D**: witness-potential grid certificates (`V1Cert`, `V2Cert`) verified by discrete
  second-difference stencil checks (`checkD2`) and knotwise lower-bound checks (`checkV1Ge`,
  `checkV2Ge` with multiplicative/squaring `exp` brackets `checkMulHi`/`checkMulLo`/`checkSqHi`/
  `checkSqLo`), separate $2 \times 2$ Schur-complement coefficient checks (`schur_coeffs_ok`),
  and pure-`Int` integral and closing inequalities verified by `decide +kernel`.
-/

@[expose] public section

namespace C1aLower

open MeasureTheory Set Real

/- ### Block A: Box, Tent, and Elementary Cosine Orthogonality -/

noncomputable def box (b x : ℝ) : ℝ :=
  (1 / (2 * b)) * Set.indicator (Set.Icc (-b) b) (fun _ => (1 : ℝ)) x

noncomputable def tent (b x : ℝ) : ℝ :=
  (1 / (2 * b)) * max 0 (1 - |x| / (2 * b))

lemma box_nonneg {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 ≤ box b x := by
  unfold box
  apply mul_nonneg
  · positivity
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

lemma box_even (b x : ℝ) : box b (-x) = box b x := by
  unfold box
  congr 1
  simp only [Set.indicator, Set.mem_Icc]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; constructor <;> linarith
  · exfalso; apply h1; constructor <;> linarith
  · rfl

lemma box_eq_zero_of_lt {b x : ℝ} (hx : b < |x|) : box b x = 0 := by
  unfold box
  have hn : x ∉ Set.Icc (-b) b := by
    simp only [Set.mem_Icc, not_and, not_le]
    intro _
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h] at hx; exact hx
    · rw [abs_of_neg h] at hx; linarith
  simp [Set.indicator_of_notMem hn]

lemma box_measurable (b : ℝ) : Measurable (box b) := by
  unfold box
  exact (measurable_const.indicator measurableSet_Icc).const_mul _

lemma box_integrable (b : ℝ) : Integrable (box b) := by
  unfold box
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-b) b) :=
    integrableOn_const measure_Icc_lt_top.ne
  exact (h1.integrable_indicator measurableSet_Icc).const_mul _

lemma tent_nonneg {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 ≤ tent b x := by
  unfold tent
  exact mul_nonneg (by positivity) (le_max_left _ _)

lemma tent_even (b x : ℝ) : tent b (-x) = tent b x := by
  unfold tent
  rw [abs_neg]

lemma tent_eq_zero_of_le {b x : ℝ} (hb : 0 < b) (hx : 2 * b ≤ |x|) : tent b x = 0 := by
  unfold tent
  have h1 : 1 - |x| / (2 * b) ≤ 0 := by
    have : 1 ≤ |x| / (2 * b) := (one_le_div (by positivity)).2 hx
    linarith
  rw [max_eq_left h1, mul_zero]

lemma tent_continuous (b : ℝ) : Continuous (tent b) := by
  unfold tent
  exact continuous_const.mul (continuous_const.max (continuous_const.sub (continuous_abs.div_const _)))

lemma tent_integrable {b : ℝ} (hb : 0 < b) : Integrable (tent b) := by
  have heq : tent b = Set.indicator (Set.Icc (-(2 * b)) (2 * b)) (tent b) := by
    ext x
    by_cases hx : x ∈ Set.Icc (-(2 * b)) (2 * b)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      apply tent_eq_zero_of_le hb
      simp only [Set.mem_Icc, not_and, not_le] at hx
      by_cases h1 : -(2 * b) ≤ x
      · exact (hx h1).le.trans (le_abs_self x)
      · push Not at h1
        exact (by linarith : 2 * b ≤ -x).trans (neg_le_abs x)
  rw [heq]
  exact (tent_continuous b).integrableOn_Icc.integrable_indicator measurableSet_Icc

lemma integral_box {b : ℝ} (hb : 0 < b) : (∫ x, box b x) = 1 := by
  unfold box
  rw [integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]
  field_simp
  ring

lemma box_conv_box {b : ℝ} (hb : 0 < b) (t : ℝ) :
    (∫ x, box b x * box b (t - x)) = tent b t := by
  have hpt : ∀ x, box b x * box b (t - x) =
      (1 / (2 * b) ^ 2) * Set.indicator (Set.Icc (max (-b) (t - b)) (min b (t + b)))
        (fun _ => (1 : ℝ)) x := by
    intro x
    unfold box
    have hmem : x ∈ Set.Icc (-b) b ∧ t - x ∈ Set.Icc (-b) b ↔
        x ∈ Set.Icc (max (-b) (t - b)) (min b (t + b)) := by
      simp only [Set.mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> constructor <;> linarith
    by_cases h : x ∈ Set.Icc (max (-b) (t - b)) (min b (t + b))
    · have h12 := hmem.mpr h
      rw [Set.indicator_of_mem h12.1, Set.indicator_of_mem h12.2, Set.indicator_of_mem h]
      ring
    · have hn : ¬(x ∈ Set.Icc (-b) b ∧ t - x ∈ Set.Icc (-b) b) := mt hmem.mp h
      rw [Set.indicator_of_notMem h, mul_zero]
      rcases not_and_or.mp hn with hx1 | hx2
      · simp [Set.indicator_of_notMem hx1]
      · simp [Set.indicator_of_notMem hx2]
  simp_rw [hpt, integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc, smul_eq_mul, mul_one]
  have hsub : min b (t + b) - max (-b) (t - b) = 2 * b - |t| := by
    rcases le_total t 0 with ht | ht
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos ht]
      ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg ht]
      ring
  rw [hsub, max_comm]
  unfold tent
  have hmax : max 0 (2 * b - |t|) = (2 * b) * max 0 (1 - |t| / (2 * b)) := by
    rcases le_or_gt |t| (2 * b) with ht | ht
    · have h1 : 0 ≤ 2 * b - |t| := by linarith
      have h2 : 0 ≤ 1 - |t| / (2 * b) := by
        have : |t| / (2 * b) ≤ 1 := (div_le_one (by positivity)).2 ht
        linarith
      rw [max_eq_right h1, max_eq_right h2]
      field_simp
    · have h1 : 2 * b - |t| ≤ 0 := by linarith
      have h2 : 1 - |t| / (2 * b) ≤ 0 := by
        have : 1 ≤ |t| / (2 * b) := (one_le_div (by positivity)).2 ht.le
        linarith
      rw [max_eq_left h1, max_eq_left h2, mul_zero]
  rw [hmax]
  field_simp

lemma integral_tent {b : ℝ} (hb : 0 < b) : (∫ t, tent b t) = 1 := by
  have heq : (∫ t, tent b t) = 2 * ∫ t in (0 : ℝ)..(2 * b), (1 / (2 * b)) * (1 - t / (2 * b)) := by
    have hsplit : (∫ t, tent b t) = ∫ t in Set.Icc (-(2 * b)) (2 * b), tent b t := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      apply tent_eq_zero_of_le hb
      simp only [Set.mem_Icc, not_and, not_le] at ht
      by_cases h1 : -(2 * b) ≤ t
      · exact (ht h1).le.trans (le_abs_self t)
      · push Not at h1
        exact (by linarith : 2 * b ≤ -t).trans (neg_le_abs t)
    rw [hsplit, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      ((tent_continuous b).intervalIntegrable _ _) ((tent_continuous b).intervalIntegrable _ _)]
    have hleft : (∫ t in -(2 * b)..0, tent b t) = ∫ t in 0..(2 * b), tent b t := by
      have := intervalIntegral.integral_comp_neg (f := tent b) (a := 0) (b := 2 * b)
      simp only [neg_zero] at this
      rw [← this]
      congr 1
      ext t
      exact tent_even b t
    rw [hleft, ← two_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    rcases ht with ⟨ht0, ht1⟩
    dsimp only [tent]
    rw [abs_of_nonneg ht0, max_eq_right]
    have : t / (2 * b) ≤ 1 := (div_le_one (by positivity)).2 ht1
    linarith
  rw [heq]
  have hcalc : (∫ t in (0 : ℝ)..(2 * b), (1 / (2 * b)) * (1 - t / (2 * b))) = 1 / 2 := by
    let F : ℝ → ℝ := fun t => (1 / (2 * b)) * (t - t ^ 2 / (4 * b))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * b),
        HasDerivAt F ((1 / (2 * b)) * (1 - t / (2 * b))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / (4 * b)) (1 - t / (2 * b)) t := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        have hdiv : HasDerivAt (fun x : ℝ => x ^ 2 / (4 * b)) (t / (2 * b)) t := by
          rw [show t / (2 * b) = 2 * t / (4 * b) by field_simp; ring]
          exact hp.div_const (4 * b)
        exact (hasDerivAt_id t).sub hdiv
      exact h1.const_mul (1 / (2 * b))
    have hint : IntervalIntegrable (fun t => (1 / (2 * b)) * (1 - t / (2 * b)))
        MeasureTheory.volume 0 (2 * b) :=
      (continuous_const.mul (continuous_const.sub (continuous_id.div_const _))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    field_simp
    ring
  rw [hcalc]
  ring

lemma tent_inner {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t, tent a t * tent b t) = (1 / (2 * b)) * (1 - a / (3 * b)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsplit : (∫ t, tent a t * tent b t) = ∫ t in Set.Icc (-(2 * a)) (2 * a), tent a t * tent b t := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hzero : tent a t = 0 := by
      apply tent_eq_zero_of_le ha
      simp only [Set.mem_Icc, not_and, not_le] at ht
      by_cases h1 : -(2 * a) ≤ t
      · exact (ht h1).le.trans (le_abs_self t)
      · push Not at h1
        exact (by linarith : 2 * a ≤ -t).trans (neg_le_abs t)
    rw [hzero, zero_mul]
  rw [hsplit, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous (fun t => tent a t * tent b t) := (tent_continuous a).mul (tent_continuous b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : (∫ t in -(2 * a)..0, tent a t * tent b t) = ∫ t in 0..(2 * a), tent a t * tent b t := by
    have := intervalIntegral.integral_comp_neg (f := fun t => tent a t * tent b t) (a := 0) (b := 2 * a)
    simp only [neg_zero] at this
    rw [← this]
    congr 1
    ext t
    rw [tent_even a t, tent_even b t]
  rw [hleft, ← two_mul]
  have hcongr : (∫ t in (0 : ℝ)..(2 * a), tent a t * tent b t) =
      ∫ t in (0 : ℝ)..(2 * a),
        (1 / (4 * a * b)) * (1 - (1 / (2 * a) + 1 / (2 * b)) * t + (1 / (4 * a * b)) * t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    rcases ht with ⟨ht0, ht1⟩
    dsimp only [tent]
    rw [abs_of_nonneg ht0]
    have ha1 : 0 ≤ 1 - t / (2 * a) := by
      have : t / (2 * a) ≤ 1 := (div_le_one (by positivity)).2 ht1
      linarith
    have hb1 : 0 ≤ 1 - t / (2 * b) := by
      have : t / (2 * b) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith
    rw [max_eq_right ha1, max_eq_right hb1]
    field_simp
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hpoly : (∫ t in (0 : ℝ)..(2 * a),
      (1 - (1 / (2 * a) + 1 / (2 * b)) * t + (1 / (4 * a * b)) * t ^ 2)) =
      2 * a - (1 / (2 * a) + 1 / (2 * b)) * ((2 * a) ^ 2 / 2) + (1 / (4 * a * b)) * ((2 * a) ^ 3 / 3) := by
    let F : ℝ → ℝ := fun t =>
      t - (1 / (2 * a) + 1 / (2 * b)) * (t ^ 2 / 2) + (1 / (4 * a * b)) * (t ^ 3 / 3)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * a),
        HasDerivAt F (1 - (1 / (2 * a) + 1 / (2 * b)) * t + (1 / (4 * a * b)) * t ^ 2) t := by
      intro t _
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        have h := hp.div_const 2
        rwa [show 2 * t / 2 = t by ring] at h
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
          simpa using (hasDerivAt_pow 3 t)
        have h := hp.div_const 3
        rwa [show 3 * t ^ 2 / 3 = t ^ 2 by ring] at h
      exact ((hasDerivAt_id t).sub (h2.const_mul _)).add (h3.const_mul _)
    have hint : IntervalIntegrable
        (fun t => 1 - (1 / (2 * a) + 1 / (2 * b)) * t + (1 / (4 * a * b)) * t ^ 2)
        MeasureTheory.volume 0 (2 * a) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    ring
  rw [hpoly]
  field_simp
  ring


lemma integral_mul_sq_le {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  set A := ∫ x, u x ^ 2 ∂μ
  set B := ∫ x, u x * v x ∂μ
  set C := ∫ x, v x ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg (fun x => sq_nonneg (u x))
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A - 2 * c * B + C := by
    intro c
    have h0 : 0 ≤ ∫ x, (c * u x - v x) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
    have h12 : Integrable (fun x => c ^ 2 * u x ^ 2 - 2 * c * (u x * v x)) μ :=
      (hu.const_mul (c ^ 2)).sub (huv.const_mul (2 * c))
    have hpt : (fun x => (c * u x - v x) ^ 2) =
        fun x => (c ^ 2 * u x ^ 2 - 2 * c * (u x * v x)) + v x ^ 2 := by
      ext x; ring
    rw [hpt, integral_add h12 hv, integral_sub (hu.const_mul _) (huv.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hAeq, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp
      linarith
    rw [hB0, ← hAeq]
    norm_num
  · have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp
      ring
    rw [hsimp] at hq
    have hnonneg : 0 ≤ A * C - B ^ 2 := (div_nonneg_iff.mp hq).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hApos))
    linarith

lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    ∫ x, u x * v x ∂μ ≤ Real.sqrt ((∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ)) :=
  Real.le_sqrt_of_sq_le (integral_mul_sq_le hu hv huv)

noncomputable def conv (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, h (t - x) * h x
noncomputable def corr (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, h (x + t) * h x

lemma conv_eq_zero_of_lt {h : ℝ → ℝ} (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0)
    {t : ℝ} (ht : 1 / 2 < |t|) : conv h t = 0 := by
  unfold conv
  have hzero : (fun x => h (t - x) * h x) = 0 := by
    ext x
    by_cases hx : 1 / 4 < |x|
    · simp [hh_supp x hx]
    · have htx : 1 / 4 < |t - x| := by
        have htri : |t| ≤ |t - x| + |x| := by
          simpa [sub_add_cancel] using abs_add_le (t - x) x
        linarith
      simp [hh_supp (t - x) htx]
  rw [hzero]
  simp

lemma corr_eq_zero_of_lt {h : ℝ → ℝ} (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0)
    {t : ℝ} (ht : 1 / 2 < |t|) : corr h t = 0 := by
  unfold corr
  have hzero : (fun x => h (x + t) * h x) = 0 := by
    ext x
    by_cases hx : 1 / 4 < |x|
    · simp [hh_supp x hx]
    · have hxt : 1 / 4 < |x + t| := by
        have htri : |t| ≤ |x + t| + |x| := by
          have : t = (x + t) - x := by ring
          calc |t| = |(x + t) - x| := by rw [← this]
            _ ≤ |x + t| + |x| := abs_sub (x + t) x
        linarith
      simp [hh_supp (x + t) hxt]
  rw [hzero]
  simp

lemma conv_nonneg {h : ℝ → ℝ} (hh0 : ∀ x, 0 ≤ h x) (t : ℝ) : 0 ≤ conv h t :=
  integral_nonneg (fun _ => mul_nonneg (hh0 _) (hh0 _))

lemma corr_nonneg {h : ℝ → ℝ} (hh0 : ∀ x, 0 ≤ h x) (t : ℝ) : 0 ≤ corr h t :=
  integral_nonneg (fun _ => mul_nonneg (hh0 _) (hh0 _))

lemma corr_even {h : ℝ → ℝ} (t : ℝ) : corr h (-t) = corr h t := by
  unfold corr
  have h1 := integral_add_right_eq_self (μ := volume) (fun x => h (x + (-t)) * h x) t
  rw [← h1]
  congr 1
  ext x
  ring_nf

lemma conv_integrable_mul {h : ℝ → ℝ} (hh_l2 : MemLp h 2) (t : ℝ) :
    Integrable (fun x => h (t - x) * h x) :=
  (hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hh_l2

lemma corr_integrable_mul {h : ℝ → ℝ} (hh_l2 : MemLp h 2) (t : ℝ) :
    Integrable (fun x => h (x + t) * h x) :=
  (hh_l2.comp_measurePreserving (measurePreserving_add_right volume t)).integrable_mul hh_l2

lemma conv_le_sq {h : ℝ → ℝ} (hh_l2 : MemLp h 2) (t : ℝ) :
    conv h t ≤ ∫ x, h x ^ 2 := by
  unfold conv
  have h1 : Integrable (fun x => h (t - x) ^ 2) :=
    (hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_sq
  have h2 : Integrable (fun x => h x ^ 2) := hh_l2.integrable_sq
  have hcs := integral_mul_le_sqrt_mul_sqrt h1 h2 (conv_integrable_mul hh_l2 t)
  have heq : (∫ x, h (t - x) ^ 2) = ∫ x, h x ^ 2 :=
    integral_sub_left_eq_self (fun x => h x ^ 2) volume t
  rw [heq, ← sq, Real.sqrt_sq (integral_nonneg (fun x => sq_nonneg (h x)))] at hcs
  exact hcs

lemma corr_le_sq {h : ℝ → ℝ} (hh_l2 : MemLp h 2) (t : ℝ) :
    corr h t ≤ ∫ x, h x ^ 2 := by
  unfold corr
  have h1 : Integrable (fun x => h (x + t) ^ 2) :=
    (hh_l2.comp_measurePreserving (measurePreserving_add_right volume t)).integrable_sq
  have h2 : Integrable (fun x => h x ^ 2) := hh_l2.integrable_sq
  have hcs := integral_mul_le_sqrt_mul_sqrt h1 h2 (corr_integrable_mul hh_l2 t)
  have heq : (∫ x, h (x + t) ^ 2) = ∫ x, h x ^ 2 :=
    integral_add_right_eq_self (fun x => h x ^ 2) t
  rw [heq, ← sq, Real.sqrt_sq (integral_nonneg (fun x => sq_nonneg (h x)))] at hcs
  exact hcs

lemma conv_measurable {h : ℝ → ℝ} (hh_meas : Measurable h) : Measurable (conv h) := by
  have hm : Measurable (fun p : ℝ × ℝ => h (p.1 - p.2) * h p.2) :=
    (hh_meas.comp (measurable_fst.sub measurable_snd)).mul (hh_meas.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

lemma corr_measurable {h : ℝ → ℝ} (hh_meas : Measurable h) : Measurable (corr h) := by
  have hm : Measurable (fun p : ℝ × ℝ => h (p.2 + p.1) * h p.2) :=
    (hh_meas.comp (measurable_snd.add measurable_fst)).mul (hh_meas.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

lemma conv_integrable {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) :
    Integrable (conv h) := by
  set C := ∫ x, h x ^ 2
  have hdom : Integrable (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => C)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  refine hdom.mono (conv_measurable hh_meas).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (conv_nonneg hh0 t)]
  by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (integral_nonneg (fun x => sq_nonneg _))]
    exact conv_le_sq hh_l2 t
  · have hlt : 1 / 2 < |t| := by
      simp only [Set.mem_Icc, not_and, not_le] at ht
      by_cases h1 : -1 / 2 ≤ t
      · exact (ht h1).trans_le (le_abs_self t)
      · push Not at h1
        exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
    rw [conv_eq_zero_of_lt hh_supp hlt]
    exact norm_nonneg _

lemma corr_integrable {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) :
    Integrable (corr h) := by
  set C := ∫ x, h x ^ 2
  have hdom : Integrable (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => C)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  refine hdom.mono (corr_measurable hh_meas).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (corr_nonneg hh0 t)]
  by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (integral_nonneg (fun x => sq_nonneg _))]
    exact corr_le_sq hh_l2 t
  · have hlt : 1 / 2 < |t| := by
      simp only [Set.mem_Icc, not_and, not_le] at ht
      by_cases h1 : -1 / 2 ≤ t
      · exact (ht h1).trans_le (le_abs_self t)
      · push Not at h1
        exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
    rw [corr_eq_zero_of_lt hh_supp hlt]
    exact norm_nonneg _

lemma conv_sq_integrable {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) :
    Integrable (fun t => conv h t ^ 2) := by
  set C := ∫ x, h x ^ 2
  refine ((conv_integrable hh_meas hh0 hh_supp hh_l2).const_mul C).mono
    ((conv_measurable hh_meas).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with t
  have h0 := conv_nonneg hh0 t
  have hC := conv_le_sq hh_l2 t
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (integral_nonneg (fun _ => sq_nonneg _)) h0)]
  nlinarith

lemma corr_sq_integrable {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) :
    Integrable (fun t => corr h t ^ 2) := by
  set C := ∫ x, h x ^ 2
  refine ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul C).mono
    ((corr_measurable hh_meas).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with t
  have h0 := corr_nonneg hh0 t
  have hC := corr_le_sq hh_l2 t
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (integral_nonneg (fun _ => sq_nonneg _)) h0)]
  nlinarith

lemma ofReal_conv_eq_lintegral {h : ℝ → ℝ} (hh0 : ∀ x, 0 ≤ h x) (hh_l2 : MemLp h 2) (t : ℝ) :
    ENNReal.ofReal (conv h t) = ∫⁻ x, ENNReal.ofReal (h (t - x)) * ENNReal.ofReal (h x) := by
  unfold conv
  rw [ofReal_integral_eq_lintegral_ofReal (conv_integrable_mul hh_l2 t)
    (ae_of_all _ (fun x => mul_nonneg (hh0 _) (hh0 _)))]
  congr 1
  ext x
  exact ENNReal.ofReal_mul (hh0 _)

lemma ofReal_corr_eq_lintegral {h : ℝ → ℝ} (hh0 : ∀ x, 0 ≤ h x) (hh_l2 : MemLp h 2) (t : ℝ) :
    ENNReal.ofReal (corr h t) = ∫⁻ x, ENNReal.ofReal (h (x + t)) * ENNReal.ofReal (h x) := by
  unfold corr
  rw [ofReal_integral_eq_lintegral_ofReal (corr_integrable_mul hh_l2 t)
    (ae_of_all _ (fun x => mul_nonneg (hh0 _) (hh0 _)))]
  congr 1
  ext x
  exact ENNReal.ofReal_mul (hh0 _)

lemma integral_conv {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2)
    (hh_int : Integrable h) (hh_one : ∫ x, h x = 1) :
    ∫ t, conv h t = 1 := by
  let e : ℝ → ENNReal := fun x => ENNReal.ofReal (h x)
  have he : Measurable e := ENNReal.measurable_ofReal.comp hh_meas
  have he_int : (∫⁻ x, e x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh0), hh_one, ENNReal.ofReal_one]
  have hof : ENNReal.ofReal (∫ t, conv h t) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (conv_integrable hh_meas hh0 hh_supp hh_l2)
      (ae_of_all _ (conv_nonneg hh0))]
    simp_rw [ofReal_conv_eq_lintegral hh0 hh_l2]
    change (∫⁻ t, ∫⁻ x, e (t - x) * e x) = 1
    rw [lintegral_lintegral_swap ((he.comp (measurable_fst.sub measurable_snd)).mul (he.comp measurable_snd)).aemeasurable]
    have hshift : ∀ x, (∫⁻ t, e (t - x) * e x) = (∫⁻ t, e t) * e x := by
      intro x
      have hm : Measurable (fun t => e (t - x)) := he.comp (measurable_sub_const x)
      rw [lintegral_mul_const (e x) hm]
      congr 1
      exact lintegral_sub_right_eq_self e x
    simp_rw [hshift, lintegral_const_mul _ he, he_int, one_mul]
  have h0 : 0 ≤ ∫ t, conv h t := integral_nonneg (conv_nonneg hh0)
  have h1 := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_one] at h1
  exact h1

lemma integral_corr {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2)
    (hh_int : Integrable h) (hh_one : ∫ x, h x = 1) :
    ∫ t, corr h t = 1 := by
  let e : ℝ → ENNReal := fun x => ENNReal.ofReal (h x)
  have he : Measurable e := ENNReal.measurable_ofReal.comp hh_meas
  have he_int : (∫⁻ x, e x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh0), hh_one, ENNReal.ofReal_one]
  have hof : ENNReal.ofReal (∫ t, corr h t) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (corr_integrable hh_meas hh0 hh_supp hh_l2)
      (ae_of_all _ (corr_nonneg hh0))]
    simp_rw [ofReal_corr_eq_lintegral hh0 hh_l2]
    change (∫⁻ t, ∫⁻ x, e (x + t) * e x) = 1
    rw [lintegral_lintegral_swap ((he.comp (measurable_snd.add measurable_fst)).mul (he.comp measurable_snd)).aemeasurable]
    have hshift : ∀ x, (∫⁻ t, e (x + t) * e x) = (∫⁻ t, e t) * e x := by
      intro x
      have hm : Measurable (fun t => e (x + t)) := he.comp (measurable_const_add x)
      rw [lintegral_mul_const (e x) hm]
      congr 1
      exact lintegral_add_left_eq_self e x
    simp_rw [hshift, lintegral_const_mul _ he, he_int, one_mul]
  have h0 : 0 ≤ ∫ t, corr h t := integral_nonneg (corr_nonneg hh0)
  have h1 := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_one] at h1
  exact h1

lemma integral_corr_sq_eq_conv_sq {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) :
    ∫ t, corr h t ^ 2 = ∫ t, conv h t ^ 2 := by
  let e : ℝ → ENNReal := fun x => ENNReal.ofReal (h x)
  have he : Measurable e := ENNReal.measurable_ofReal.comp hh_meas
  have hconv_of : ENNReal.ofReal (∫ t, conv h t ^ 2) =
      ∫⁻ x, e x * ∫⁻ y, e y * ENNReal.ofReal (corr h (y - x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (conv_sq_integrable hh_meas hh0 hh_supp hh_l2)
      (ae_of_all _ (fun t => sq_nonneg _))]
    have hsq : ∀ t, ENNReal.ofReal (conv h t ^ 2) =
        ∫⁻ x, ∫⁻ y, (e (t - x) * e (t - y)) * (e x * e y) := by
      intro t
      rw [sq, ENNReal.ofReal_mul (conv_nonneg hh0 t), ofReal_conv_eq_lintegral hh0 hh_l2]
      have hmx : Measurable (fun x => e (t - x) * e x) := (he.comp (measurable_const_sub t)).mul he
      have hmy : Measurable (fun y => e (t - y) * e y) := (he.comp (measurable_const_sub t)).mul he
      change (∫⁻ x, e (t - x) * e x) * (∫⁻ y, e (t - y) * e y) = _
      rw [← lintegral_mul_const (∫⁻ y, e (t - y) * e y) hmx]
      congr 1; ext x
      rw [← lintegral_const_mul (e (t - x) * e x) hmy]
      congr 1; ext y; ring
    simp_rw [hsq]
    have hswap1 : (∫⁻ t, ∫⁻ x, ∫⁻ y, (e (t - x) * e (t - y)) * (e x * e y)) =
        ∫⁻ x, ∫⁻ t, ∫⁻ y, (e (t - x) * e (t - y)) * (e x * e y) := by
      refine lintegral_lintegral_swap ?_
      refine Measurable.lintegral_prod_right ?_ |>.aemeasurable
      exact (((he.comp (measurable_fst.fst.sub measurable_fst.snd)).mul
        (he.comp (measurable_fst.fst.sub measurable_snd))).mul
        ((he.comp measurable_fst.snd).mul (he.comp measurable_snd)))
    rw [hswap1]
    congr 1; ext x
    have hswap2 : (∫⁻ t, ∫⁻ y, (e (t - x) * e (t - y)) * (e x * e y)) =
        ∫⁻ y, ∫⁻ t, (e (t - x) * e (t - y)) * (e x * e y) := by
      refine lintegral_lintegral_swap ?_
      exact (((he.comp (measurable_fst.sub_const x)).mul
        (he.comp (measurable_fst.sub measurable_snd))).mul
        (measurable_const.mul (he.comp measurable_snd))).aemeasurable
    rw [hswap2]
    simp_rw [show ∀ y t, (e (t - x) * e (t - y)) * (e x * e y) =
      e x * (e y * (e (t - x) * e (t - y))) by intro y t; ring]
    have hm_outer : Measurable (fun p : ℝ × ℝ =>
        e p.1 * (e (p.2 - x) * e (p.2 - p.1))) :=
      (he.comp measurable_fst).mul
        ((he.comp (measurable_snd.sub_const x)).mul (he.comp (measurable_snd.sub measurable_fst)))
    have hm_in : Measurable (fun y => ∫⁻ t, e y * (e (t - x) * e (t - y))) :=
      hm_outer.lintegral_prod_right
    have hm_t : ∀ y, Measurable (fun t => e y * (e (t - x) * e (t - y))) := fun y =>
      measurable_const.mul ((he.comp (measurable_sub_const x)).mul (he.comp (measurable_sub_const y)))
    simp_rw [lintegral_const_mul (e x) (hm_t _)]
    rw [lintegral_const_mul (e x) hm_in]
    congr 2; ext y
    have hm1 : Measurable (fun t => e (t - x) * e (t - y)) :=
      (he.comp (measurable_sub_const x)).mul (he.comp (measurable_sub_const y))
    rw [lintegral_const_mul (e y) hm1]
    congr 1
    rw [ofReal_corr_eq_lintegral hh0 hh_l2,
      ← lintegral_add_right_eq_self (fun t => e (t - x) * e (t - y)) y]
    congr 1; ext u
    have h1 : u + y - x = u + (y - x) := by ring
    have h2 : u + y - y = u := by ring
    rw [h1, h2]
  have hcorr_of : ENNReal.ofReal (∫ t, corr h t ^ 2) =
      ∫⁻ x, e x * ∫⁻ y, e y * ENNReal.ofReal (corr h (y - x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (corr_sq_integrable hh_meas hh0 hh_supp hh_l2)
      (ae_of_all _ (fun t => sq_nonneg _))]
    have hsq : ∀ t, ENNReal.ofReal (corr h t ^ 2) =
        ∫⁻ x, ∫⁻ y, (e (x + t) * e (y + t)) * (e x * e y) := by
      intro t
      rw [sq, ENNReal.ofReal_mul (corr_nonneg hh0 t), ofReal_corr_eq_lintegral hh0 hh_l2]
      have hmx : Measurable (fun x => e (x + t) * e x) := (he.comp (measurable_add_const t)).mul he
      have hmy : Measurable (fun y => e (y + t) * e y) := (he.comp (measurable_add_const t)).mul he
      change (∫⁻ x, e (x + t) * e x) * (∫⁻ y, e (y + t) * e y) = _
      rw [← lintegral_mul_const (∫⁻ y, e (y + t) * e y) hmx]
      congr 1; ext x
      rw [← lintegral_const_mul (e (x + t) * e x) hmy]
      congr 1; ext y; ring
    simp_rw [hsq]
    have hswap1 : (∫⁻ t, ∫⁻ x, ∫⁻ y, (e (x + t) * e (y + t)) * (e x * e y)) =
        ∫⁻ x, ∫⁻ t, ∫⁻ y, (e (x + t) * e (y + t)) * (e x * e y) := by
      refine lintegral_lintegral_swap ?_
      refine Measurable.lintegral_prod_right ?_ |>.aemeasurable
      exact (((he.comp (measurable_fst.snd.add measurable_fst.fst)).mul
        (he.comp (measurable_snd.add measurable_fst.fst))).mul
        ((he.comp measurable_fst.snd).mul (he.comp measurable_snd)))
    rw [hswap1]
    congr 1; ext x
    have hswap2 : (∫⁻ t, ∫⁻ y, (e (x + t) * e (y + t)) * (e x * e y)) =
        ∫⁻ y, ∫⁻ t, (e (x + t) * e (y + t)) * (e x * e y) := by
      refine lintegral_lintegral_swap ?_
      exact (((he.comp (measurable_const.add measurable_fst)).mul
        (he.comp (measurable_snd.add measurable_fst))).mul
        (measurable_const.mul (he.comp measurable_snd))).aemeasurable
    rw [hswap2]
    simp_rw [show ∀ y t, (e (x + t) * e (y + t)) * (e x * e y) =
      e x * (e y * (e (x + t) * e (y + t))) by intro y t; ring]
    have hm_outer : Measurable (fun p : ℝ × ℝ =>
        e p.1 * (e (x + p.2) * e (p.1 + p.2))) :=
      (he.comp measurable_fst).mul
        ((he.comp (measurable_const_add x)).comp measurable_snd |>.mul
          (he.comp (measurable_fst.add measurable_snd)))
    have hm_in : Measurable (fun y => ∫⁻ t, e y * (e (x + t) * e (y + t))) :=
      hm_outer.lintegral_prod_right
    have hm_t : ∀ y, Measurable (fun t => e y * (e (x + t) * e (y + t))) := fun y =>
      measurable_const.mul ((he.comp (measurable_const_add x)).mul (he.comp (measurable_const_add y)))
    simp_rw [lintegral_const_mul (e x) (hm_t _)]
    rw [lintegral_const_mul (e x) hm_in]
    congr 2; ext y
    have hm1 : Measurable (fun t => e (x + t) * e (y + t)) :=
      (he.comp (measurable_const_add x)).mul (he.comp (measurable_const_add y))
    rw [lintegral_const_mul (e y) hm1]
    congr 1
    rw [← corr_even (y - x), neg_sub, ofReal_corr_eq_lintegral hh0 hh_l2,
      ← lintegral_sub_right_eq_self (fun t => e (x + t) * e (y + t)) y]
    congr 1; ext u
    have h1 : x + (u - y) = u + (x - y) := by ring
    have h2 : y + (u - y) = u := by ring
    rw [h1, h2]
  have hofeq : ENNReal.ofReal (∫ t, corr h t ^ 2) = ENNReal.ofReal (∫ t, conv h t ^ 2) :=
    hcorr_of.trans hconv_of.symm
  have h1 := congrArg ENNReal.toReal hofeq
  rwa [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] at h1

lemma one_le_integral_conv_sq {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2)
    (hh_int : Integrable h) (hh_one : ∫ x, h x = 1) :
    1 ≤ ∫ t, conv h t ^ 2 := by
  let S := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let ind : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hind_int : Integrable ind :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hind_sq : (fun t => ind t ^ 2) = ind := by
    ext t; by_cases ht : t ∈ S <;> simp [ind, ht]
  have hind_sq_int : Integrable (fun t => ind t ^ 2) := by
    rw [hind_sq]; exact hind_int
  have hconv_ind_eq : (fun t => conv h t * ind t) = conv h := by
    ext t
    by_cases ht : t ∈ S
    · simp [ind, ht]
    · have hlt : 1 / 2 < |t| := by
        simp only [S, Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1
          exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      simp [ind, ht, conv_eq_zero_of_lt hh_supp hlt]
  have hcs := integral_mul_sq_le
    (conv_sq_integrable hh_meas hh0 hh_supp hh_l2)
    hind_sq_int
    (by rw [hconv_ind_eq]; exact conv_integrable hh_meas hh0 hh_supp hh_l2)
  rw [hconv_ind_eq, integral_conv hh_meas hh0 hh_supp hh_l2 hh_int hh_one, one_pow] at hcs
  have hvol : (∫ t, ind t ^ 2) = 1 := by
    rw [hind_sq, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
    norm_num
  rw [hvol, mul_one] at hcs
  exact hcs

lemma eq1_bound {h K : ℝ → ℝ} (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0)
    (hK0 : ∀ t, 0 ≤ K t) (hK_int : Integrable K) (hK_one : ∫ t, K t = 1)
    {M_sup : ℝ} (hM_bdd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ M_sup)
    (hint : Integrable (fun t => conv h t * K t)) :
    ∫ t, conv h t * K t ≤ M_sup := by
  have hle : ∀ t, conv h t * K t ≤ M_sup * K t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · exact mul_le_mul_of_nonneg_right (hM_bdd t ht) (hK0 t)
    · have hlt : 1 / 2 < |t| := by
        simp only [Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1
          exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      rw [conv_eq_zero_of_lt hh_supp hlt, zero_mul]
      have hM0 : 0 ≤ M_sup := (conv_nonneg hh0 0).trans (hM_bdd 0 ⟨by norm_num, by norm_num⟩)
      exact mul_nonneg hM0 (hK0 t)
  calc ∫ t, conv h t * K t
      ≤ ∫ t, M_sup * K t := integral_mono hint (hK_int.const_mul M_sup) hle
    _ = M_sup * ∫ t, K t := integral_const_mul M_sup K
    _ = M_sup := by rw [hK_one, mul_one]

lemma eq2_bound {h K : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2)
    (hh_int : Integrable h) (hh_one : ∫ x, h x = 1)
    (hK_int : Integrable K) (hK_sq : Integrable (fun t => K t ^ 2))
    (hK_one : ∫ t, K t = 1) (hK_supp : ∀ t, 1 / 2 < |t| → K t = 0)
    (hint : Integrable (fun t => corr h t * K t)) :
    ∫ t, corr h t * K t ≤ 1 + Real.sqrt (((∫ t, conv h t ^ 2) - 1) * ((∫ t, K t ^ 2) - 1)) := by
  let S := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let u : ℝ → ℝ := S.indicator (fun t => corr h t - 1)
  let v : ℝ → ℝ := S.indicator (fun t => K t - 1)
  let ind : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hind_int : Integrable ind :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hind_val : ∫ t, ind t = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
    norm_num
  have hcorr_ind : ∀ t, corr h t * ind t = corr h t := by
    intro t
    by_cases ht : t ∈ S
    · simp [ind, ht]
    · have hlt : 1 / 2 < |t| := by
        simp only [S, Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1
          exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      simp [ind, ht, corr_eq_zero_of_lt hh_supp hlt]
  have hK_ind : ∀ t, K t * ind t = K t := by
    intro t
    by_cases ht : t ∈ S
    · simp [ind, ht]
    · have hlt : 1 / 2 < |t| := by
        simp only [S, Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1
          exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      simp [ind, ht, hK_supp t hlt]
  have hu_eq : u = fun t => corr h t - ind t := by
    ext t
    by_cases ht : t ∈ S
    · simp [u, ind, ht]
    · simp only [u, ind, Set.indicator_of_notMem ht, sub_zero]
      have hlt : 1 / 2 < |t| := by
        simp only [S, Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1
          exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      exact (corr_eq_zero_of_lt hh_supp hlt).symm
  have hv_eq : v = fun t => K t - ind t := by
    ext t
    by_cases ht : t ∈ S
    · simp [v, ind, ht]
    · simp only [v, ind, Set.indicator_of_notMem ht, sub_zero]
      have hlt : 1 / 2 < |t| := by
        simp only [S, Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1
          exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      exact (hK_supp t hlt).symm
  have hu_int : Integrable u := by
    rw [hu_eq]; exact (corr_integrable hh_meas hh0 hh_supp hh_l2).sub hind_int
  have hv_int : Integrable v := by
    rw [hv_eq]; exact hK_int.sub hind_int
  have hind_sq : (fun t => ind t ^ 2) = ind := by
    ext t; by_cases ht : t ∈ S <;> simp [ind, ht]
  have hu_sq_eq : (fun t => u t ^ 2) = fun t => corr h t ^ 2 - 2 * corr h t + ind t := by
    ext t
    rw [hu_eq]
    have hc := hcorr_ind t
    have hi : ind t ^ 2 = ind t := congrFun hind_sq t
    linear_combination -2 * hc + hi
  have hv_sq_eq : (fun t => v t ^ 2) = fun t => K t ^ 2 - 2 * K t + ind t := by
    ext t
    rw [hv_eq]
    have hk := hK_ind t
    have hi : ind t ^ 2 = ind t := congrFun hind_sq t
    linear_combination -2 * hk + hi
  have hu_sq_int : Integrable (fun t => u t ^ 2) := by
    rw [hu_sq_eq]
    exact ((corr_sq_integrable hh_meas hh0 hh_supp hh_l2).sub
      ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul 2)).add hind_int
  have hv_sq_int : Integrable (fun t => v t ^ 2) := by
    rw [hv_sq_eq]
    exact (hK_sq.sub (hK_int.const_mul 2)).add hind_int
  have huv_eq : (fun t => u t * v t) = fun t => corr h t * K t - corr h t - K t + ind t := by
    ext t
    rw [hu_eq, hv_eq]
    have hc := hcorr_ind t
    have hk := hK_ind t
    have hi : ind t ^ 2 = ind t := congrFun hind_sq t
    linear_combination -hc - hk + hi
  have huv_int : Integrable (fun t => u t * v t) := by
    rw [huv_eq]
    exact ((hint.sub (corr_integrable hh_meas hh0 hh_supp hh_l2)).sub hK_int).add hind_int
  have hu_sq_val : ∫ t, u t ^ 2 = (∫ t, conv h t ^ 2) - 1 := by
    have hsub : Integrable (fun t => corr h t ^ 2 - 2 * corr h t) :=
      (corr_sq_integrable hh_meas hh0 hh_supp hh_l2).sub
        ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul 2)
    rw [hu_sq_eq,
      integral_add (f := fun t => corr h t ^ 2 - 2 * corr h t) (g := ind) hsub hind_int,
      integral_sub (f := fun t => corr h t ^ 2) (g := fun t => 2 * corr h t)
        (corr_sq_integrable hh_meas hh0 hh_supp hh_l2)
        ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul 2),
      integral_const_mul, integral_corr hh_meas hh0 hh_supp hh_l2 hh_int hh_one,
      hind_val, integral_corr_sq_eq_conv_sq hh_meas hh0 hh_supp hh_l2]
    ring
  have hv_sq_val : ∫ t, v t ^ 2 = (∫ t, K t ^ 2) - 1 := by
    have hsub : Integrable (fun t => K t ^ 2 - 2 * K t) :=
      hK_sq.sub (hK_int.const_mul 2)
    rw [hv_sq_eq,
      integral_add (f := fun t => K t ^ 2 - 2 * K t) (g := ind) hsub hind_int,
      integral_sub (f := fun t => K t ^ 2) (g := fun t => 2 * K t) hK_sq (hK_int.const_mul 2),
      integral_const_mul, hK_one, hind_val]
    ring
  have huv_val : ∫ t, u t * v t = (∫ t, corr h t * K t) - 1 := by
    have hsub1 : Integrable (fun t => corr h t * K t - corr h t) :=
      hint.sub (corr_integrable hh_meas hh0 hh_supp hh_l2)
    have hsub2 : Integrable (fun t => corr h t * K t - corr h t - K t) :=
      hsub1.sub hK_int
    rw [huv_eq,
      integral_add (f := fun t => corr h t * K t - corr h t - K t) (g := ind) hsub2 hind_int,
      integral_sub (f := fun t => corr h t * K t - corr h t) (g := K) hsub1 hK_int,
      integral_sub (f := fun t => corr h t * K t) (g := corr h) hint
        (corr_integrable hh_meas hh0 hh_supp hh_l2),
      integral_corr hh_meas hh0 hh_supp hh_l2 hh_int hh_one, hK_one, hind_val]
    ring
  have hcs := integral_mul_le_sqrt_mul_sqrt hu_sq_int hv_sq_int huv_int
  rw [huv_val, hu_sq_val, hv_sq_val] at hcs
  linarith


lemma integrable_comp_neg' {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x => f (-x)) :=
  (memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (Measure.measurePreserving_neg volume)))

lemma integrable_h_add_neg {h : ℝ → ℝ} (hh_int : Integrable h) :
    Integrable (fun x => h x + h (-x)) :=
  hh_int.add (integrable_comp_neg' hh_int)

lemma integral_h_add_neg {h : ℝ → ℝ} (hh_int : Integrable h) (hh_one : ∫ x, h x = 1) :
    ∫ x, (h x + h (-x)) = 2 := by
  rw [integral_add hh_int (integrable_comp_neg' hh_int), integral_neg_eq_self h volume, hh_one]
  norm_num

noncomputable def symmSmooth (h : ℝ → ℝ) (b t : ℝ) : ℝ :=
  ∫ x, (h x + h (-x)) * box b (t - x)

lemma symmSmooth_nonneg {h : ℝ → ℝ} (hh0 : ∀ x, 0 ≤ h x) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    0 ≤ symmSmooth h b t :=
  integral_nonneg (fun x => mul_nonneg (add_nonneg (hh0 x) (hh0 (-x))) (box_nonneg hb (t - x)))

lemma symmSmooth_measurable {h : ℝ → ℝ} (hh_meas : Measurable h) (b : ℝ) :
    Measurable (symmSmooth h b) := by
  have hm : Measurable (fun p : ℝ × ℝ => (h p.2 + h (-p.2)) * box b (p.1 - p.2)) :=
    ((hh_meas.comp measurable_snd).add (hh_meas.comp measurable_snd.neg)).mul
      ((box_measurable b).comp (measurable_fst.sub measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

lemma symmSmooth_eq_zero_of_lt {h : ℝ → ℝ} (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0)
    {b : ℝ} (_hb0 : 0 < b) (hb8 : b ≤ 1 / 8) {t : ℝ} (ht : 3 / 8 < |t|) :
    symmSmooth h b t = 0 := by
  unfold symmSmooth
  have hz : (fun x => (h x + h (-x)) * box b (t - x)) = 0 := by
    ext x
    by_cases hx : 1 / 4 < |x|
    · have hnx : 1 / 4 < |-x| := by rwa [abs_neg]
      simp [hh_supp x hx, hh_supp (-x) hnx]
    · push Not at hx
      have htb : b < |t - x| := by
        have htri : |t| ≤ |t - x| + |x| := by
          simpa [sub_add_cancel] using abs_add_le (t - x) x
        linarith
      simp [box_eq_zero_of_lt htb]
  rw [hz]
  simp

lemma box_le_inv {b : ℝ} (hb : 0 < b) (y : ℝ) : box b y ≤ 1 / (2 * b) := by
  unfold box
  by_cases hy : y ∈ Set.Icc (-b) b
  · simp [hy]
  · simp [hy]; positivity

lemma symmSmooth_mul_integrable {h : ℝ → ℝ} (hh0 : ∀ x, 0 ≤ h x)
    (hh_int : Integrable h) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (fun x => (h x + h (-x)) * box b (t - x)) := by
  have hdom : Integrable (fun x => (1 / (2 * b)) * (h x + h (-x))) :=
    (integrable_h_add_neg hh_int).const_mul _
  refine hdom.mono
    (((hh_int.aestronglyMeasurable.add
      (integrable_comp_neg' hh_int).aestronglyMeasurable).mul
      ((box_measurable b).comp (measurable_const_sub t)).aestronglyMeasurable)) ?_
  filter_upwards with x
  have h1 : 0 ≤ (h x + h (-x)) * box b (t - x) :=
    mul_nonneg (add_nonneg (hh0 x) (hh0 (-x))) (box_nonneg hb (t - x))
  have h2 : 0 ≤ (1 / (2 * b)) * (h x + h (-x)) :=
    mul_nonneg (by positivity) (add_nonneg (hh0 x) (hh0 (-x)))
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  calc (h x + h (-x)) * box b (t - x)
      ≤ (h x + h (-x)) * (1 / (2 * b)) :=
        mul_le_mul_of_nonneg_left (box_le_inv hb (t - x)) (add_nonneg (hh0 x) (hh0 (-x)))
    _ = (1 / (2 * b)) * (h x + h (-x)) := mul_comm _ _

lemma symmSmooth_le {h : ℝ → ℝ} (hh0 : ∀ x, 0 ≤ h x) (hh_int : Integrable h)
    (hh_one : ∫ x, h x = 1) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    symmSmooth h b t ≤ 1 / b := by
  unfold symmSmooth
  have hle : ∀ x, (h x + h (-x)) * box b (t - x) ≤ (1 / (2 * b)) * (h x + h (-x)) := by
    intro x
    calc (h x + h (-x)) * box b (t - x)
        ≤ (h x + h (-x)) * (1 / (2 * b)) :=
          mul_le_mul_of_nonneg_left (box_le_inv hb (t - x)) (add_nonneg (hh0 x) (hh0 (-x)))
      _ = (1 / (2 * b)) * (h x + h (-x)) := mul_comm _ _
  calc ∫ x, (h x + h (-x)) * box b (t - x)
      ≤ ∫ x, (1 / (2 * b)) * (h x + h (-x)) :=
        integral_mono (symmSmooth_mul_integrable hh0 hh_int hb t)
          ((integrable_h_add_neg hh_int).const_mul _) hle
    _ = (1 / (2 * b)) * ∫ x, (h x + h (-x)) := integral_const_mul _ _
    _ = (1 / (2 * b)) * 2 := by rw [integral_h_add_neg hh_int hh_one]
    _ = 1 / b := by field_simp

lemma symmSmooth_integrable {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_int : Integrable h) (hh_one : ∫ x, h x = 1)
    {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) :
    Integrable (symmSmooth h b) := by
  have hdom : Integrable (Set.indicator (Set.Icc (-3 / 8 : ℝ) (3 / 8)) (fun _ => 1 / b)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  refine hdom.mono (symmSmooth_measurable hh_meas b).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (symmSmooth_nonneg hh0 hb0 t)]
  by_cases ht : t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8)
  · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (by positivity)]
    exact symmSmooth_le hh0 hh_int hh_one hb0 t
  · have hlt : 3 / 8 < |t| := by
      simp only [Set.mem_Icc, not_and, not_le] at ht
      by_cases h1 : -3 / 8 ≤ t
      · exact (ht h1).trans_le (le_abs_self t)
      · push Not at h1
        exact (by linarith : 3 / 8 < -t).trans_le (neg_le_abs t)
    rw [symmSmooth_eq_zero_of_lt hh_supp hb0 hb8 hlt]
    exact norm_nonneg _

lemma symmSmooth_sq_integrable {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_int : Integrable h) (hh_one : ∫ x, h x = 1)
    {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) :
    Integrable (fun t => symmSmooth h b t ^ 2) := by
  refine ((symmSmooth_integrable hh_meas hh0 hh_supp hh_int hh_one hb0 hb8).const_mul (1 / b)).mono
    ((symmSmooth_measurable hh_meas b).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with t
  have h0 := symmSmooth_nonneg hh0 hb0 t
  have h1 := symmSmooth_le hh0 hh_int hh_one hb0 t
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (by positivity) h0)]
  nlinarith

lemma symmSmooth_interval_eq_integral {h : ℝ → ℝ} (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0)
    {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) (g : ℝ → ℝ) :
    (∫ t in (-3 / 8 : ℝ)..(3 / 8), symmSmooth h b t * g t) =
      ∫ t, symmSmooth h b t * g t := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hlt : 3 / 8 < |t| := by
    simp only [Set.mem_Icc, not_and, not_le] at ht
    by_cases h1 : -3 / 8 ≤ t
    · exact (ht h1).trans_le (le_abs_self t)
    · push Not at h1
      exact (by linarith : 3 / 8 < -t).trans_le (neg_le_abs t)
  rw [symmSmooth_eq_zero_of_lt hh_supp hb0 hb8 hlt, zero_mul]

lemma integral_symmSmooth {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_int : Integrable h) (hh_one : ∫ x, h x = 1)
    {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) :
    ∫ t, symmSmooth h b t = 2 := by
  let eh : ℝ → ENNReal := fun x => ENNReal.ofReal (h x + h (-x))
  let eb : ℝ → ENNReal := fun t => ENNReal.ofReal (box b t)
  have heh : Measurable eh := ENNReal.measurable_ofReal.comp (hh_meas.add (hh_meas.comp measurable_neg))
  have heb : Measurable eb := ENNReal.measurable_ofReal.comp (box_measurable b)
  have heh_int : ∫⁻ x, eh x = 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_h_add_neg hh_int)
      (ae_of_all _ (fun x => add_nonneg (hh0 x) (hh0 (-x)))),
      integral_h_add_neg hh_int hh_one]
    norm_num
  have heb_int : ∫⁻ t, eb t = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (box_integrable b) (ae_of_all _ (box_nonneg hb0)),
      integral_box hb0, ENNReal.ofReal_one]
  have hof : ENNReal.ofReal (∫ t, symmSmooth h b t) = 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (symmSmooth_integrable hh_meas hh0 hh_supp hh_int hh_one hb0 hb8)
      (ae_of_all _ (symmSmooth_nonneg hh0 hb0))]
    have hpt : ∀ t, ENNReal.ofReal (symmSmooth h b t) = ∫⁻ x, eh x * eb (t - x) := by
      intro t
      unfold symmSmooth
      rw [ofReal_integral_eq_lintegral_ofReal (symmSmooth_mul_integrable hh0 hh_int hb0 t)
        (ae_of_all _ (fun x => mul_nonneg (add_nonneg (hh0 x) (hh0 (-x))) (box_nonneg hb0 (t - x))))]
      congr 1; ext x
      exact ENNReal.ofReal_mul (add_nonneg (hh0 x) (hh0 (-x)))
    simp_rw [hpt]
    rw [lintegral_lintegral_swap
      ((heh.comp measurable_snd).mul (heb.comp (measurable_fst.sub measurable_snd))).aemeasurable]
    have hshift : ∀ x, (∫⁻ t, eh x * eb (t - x)) = eh x * 1 := by
      intro x
      have hm : Measurable (fun t => eb (t - x)) := heb.comp (measurable_sub_const x)
      rw [lintegral_const_mul (eh x) hm, lintegral_sub_right_eq_self eb x, heb_int]
    simp_rw [hshift, mul_one, heh_int]
  have h1 := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (integral_nonneg (symmSmooth_nonneg hh0 hb0)),
    show ENNReal.toReal 2 = (2 : ℝ) by norm_num] at h1

lemma conv_tent_integrable {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) {b : ℝ} (hb0 : 0 < b) :
    Integrable (fun s => conv h s * tent b s) := by
  refine ((conv_integrable hh_meas hh0 hh_supp hh_l2).const_mul (1 / (2 * b))).mono
    ((conv_measurable hh_meas).mul (tent_continuous b).measurable).aestronglyMeasurable ?_
  filter_upwards with s
  have hc0 := conv_nonneg hh0 s
  have ht0 := tent_nonneg hb0 s
  have hle : tent b s ≤ 1 / (2 * b) := by
    unfold tent
    have : max 0 (1 - |s| / (2 * b)) ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ |s| / (2 * b) := by positivity
      linarith)
    calc (1 / (2 * b)) * max 0 (1 - |s| / (2 * b))
        ≤ (1 / (2 * b)) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / (2 * b) := mul_one _
  rw [Real.norm_of_nonneg (mul_nonneg hc0 ht0),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hc0)]
  nlinarith

lemma corr_tent_integrable {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) {b : ℝ} (hb0 : 0 < b) :
    Integrable (fun s => corr h s * tent b s) := by
  refine ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul (1 / (2 * b))).mono
    ((corr_measurable hh_meas).mul (tent_continuous b).measurable).aestronglyMeasurable ?_
  filter_upwards with s
  have hc0 := corr_nonneg hh0 s
  have ht0 := tent_nonneg hb0 s
  have hle : tent b s ≤ 1 / (2 * b) := by
    unfold tent
    have : max 0 (1 - |s| / (2 * b)) ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ |s| / (2 * b) := by positivity
      linarith)
    calc (1 / (2 * b)) * max 0 (1 - |s| / (2 * b))
        ≤ (1 / (2 * b)) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / (2 * b) := mul_one _
  rw [Real.norm_of_nonneg (mul_nonneg hc0 ht0),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hc0)]
  nlinarith

lemma lintegral_box_conv {b : ℝ} (hb0 : 0 < b) (x y : ℝ) :
    (∫⁻ t, ENNReal.ofReal (box b (t - x)) * ENNReal.ofReal (box b (t - y))) =
      ENNReal.ofReal (tent b (x - y)) := by
  have hshift := lintegral_add_right_eq_self (μ := volume)
    (fun t => ENNReal.ofReal (box b (t - x)) * ENNReal.ofReal (box b (t - y))) y
  rw [← hshift]
  have hpt : (fun u => ENNReal.ofReal (box b (u + y - x)) * ENNReal.ofReal (box b (u + y - y))) =
      fun u => ENNReal.ofReal (box b u * box b ((x - y) - u)) := by
    ext u
    rw [ENNReal.ofReal_mul (box_nonneg hb0 u)]
    have h1 : u + y - x = -((x - y) - u) := by ring
    have h2 : u + y - y = u := by ring
    rw [h1, h2, box_even, mul_comm]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ (fun u => mul_nonneg (box_nonneg hb0 _) (box_nonneg hb0 _))),
    box_conv_box hb0 (x - y)]
  exact (box_integrable b).mul_bdd
    ((box_measurable b).comp (measurable_const_sub (x - y))).aestronglyMeasurable
    (ae_of_all _ (fun u => by
      rw [Real.norm_of_nonneg (box_nonneg hb0 _)]
      exact box_le_inv hb0 _))

lemma integral_symmSmooth_sq {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) (hh_int : Integrable h)
    (hh_one : ∫ x, h x = 1) {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) :
    ∫ t, symmSmooth h b t ^ 2 = 2 * ∫ s, (conv h s + corr h s) * tent b s := by
  let e : ℝ → ENNReal := fun x => ENNReal.ofReal (h x)
  let eh : ℝ → ENNReal := fun x => ENNReal.ofReal (h x + h (-x))
  let eb : ℝ → ENNReal := fun t => ENNReal.ofReal (box b t)
  let et : ℝ → ENNReal := fun s => ENNReal.ofReal (tent b s)
  have he : Measurable e := ENNReal.measurable_ofReal.comp hh_meas
  have heh : Measurable eh := ENNReal.measurable_ofReal.comp (hh_meas.add (hh_meas.comp measurable_neg))
  have heb : Measurable eb := ENNReal.measurable_ofReal.comp (box_measurable b)
  have het : Measurable et := ENNReal.measurable_ofReal.comp (tent_continuous b).measurable
  have heh_eq : ∀ x, eh x = e x + e (-x) := fun x => ENNReal.ofReal_add (hh0 x) (hh0 (-x))
  have hof_lhs : ENNReal.ofReal (∫ t, symmSmooth h b t ^ 2) =
      ∫⁻ x, ∫⁻ y, eh x * eh y * et (x - y) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (symmSmooth_sq_integrable hh_meas hh0 hh_supp hh_int hh_one hb0 hb8)
      (ae_of_all _ (fun _ => sq_nonneg _))]
    have hsq : ∀ t, ENNReal.ofReal (symmSmooth h b t ^ 2) =
        ∫⁻ x, ∫⁻ y, (eb (t - x) * eb (t - y)) * (eh x * eh y) := by
      intro t
      rw [sq, ENNReal.ofReal_mul (symmSmooth_nonneg hh0 hb0 t)]
      have h1 : ENNReal.ofReal (symmSmooth h b t) = ∫⁻ x, eh x * eb (t - x) := by
        unfold symmSmooth
        rw [ofReal_integral_eq_lintegral_ofReal (symmSmooth_mul_integrable hh0 hh_int hb0 t)
          (ae_of_all _ (fun x => mul_nonneg (add_nonneg (hh0 x) (hh0 (-x))) (box_nonneg hb0 (t - x))))]
        congr 1; ext x
        exact ENNReal.ofReal_mul (add_nonneg (hh0 x) (hh0 (-x)))
      rw [h1]
      have hmx : Measurable (fun x => eh x * eb (t - x)) := heh.mul (heb.comp (measurable_const_sub t))
      have hmy : Measurable (fun y => eh y * eb (t - y)) := heh.mul (heb.comp (measurable_const_sub t))
      rw [← lintegral_mul_const (∫⁻ y, eh y * eb (t - y)) hmx]
      congr 1; ext x
      rw [← lintegral_const_mul (eh x * eb (t - x)) hmy]
      congr 1; ext y; ring
    simp_rw [hsq]
    have hswap1 : (∫⁻ t, ∫⁻ x, ∫⁻ y, (eb (t - x) * eb (t - y)) * (eh x * eh y)) =
        ∫⁻ x, ∫⁻ t, ∫⁻ y, (eb (t - x) * eb (t - y)) * (eh x * eh y) := by
      refine lintegral_lintegral_swap ?_
      refine Measurable.lintegral_prod_right ?_ |>.aemeasurable
      exact (((heb.comp (measurable_fst.fst.sub measurable_fst.snd)).mul
        (heb.comp (measurable_fst.fst.sub measurable_snd))).mul
        ((heh.comp measurable_fst.snd).mul (heh.comp measurable_snd)))
    rw [hswap1]
    congr 1; ext x
    have hswap2 : (∫⁻ t, ∫⁻ y, (eb (t - x) * eb (t - y)) * (eh x * eh y)) =
        ∫⁻ y, ∫⁻ t, (eb (t - x) * eb (t - y)) * (eh x * eh y) := by
      refine lintegral_lintegral_swap ?_
      exact (((heb.comp (measurable_fst.sub_const x)).mul
        (heb.comp (measurable_fst.sub measurable_snd))).mul
        (measurable_const.mul (heh.comp measurable_snd))).aemeasurable
    rw [hswap2]
    congr 1; ext y
    have hm1 : Measurable (fun t => eb (t - x) * eb (t - y)) :=
      (heb.comp (measurable_sub_const x)).mul (heb.comp (measurable_sub_const y))
    rw [lintegral_mul_const (eh x * eh y) hm1, lintegral_box_conv hb0 x y]
    ring
  have hT_even : ∀ s, et (-s) = et s := fun s => by simp [et, tent_even]
  have hm_prod : ∀ {f1 f2 : ℝ → ENNReal} (hf1 : Measurable f1) (hf2 : Measurable f2)
      {g : ℝ × ℝ → ENNReal} (hg : Measurable g),
      Measurable (fun p : ℝ × ℝ => f1 p.1 * f2 p.2 * g p) := by
    intro f1 f2 hf1 hf2 g hg
    exact ((hf1.comp measurable_fst).mul (hf2.comp measurable_snd)).mul hg
  have hT_sub_meas : Measurable (fun p : ℝ × ℝ => et (p.1 - p.2)) :=
    het.comp (measurable_fst.sub measurable_snd)
  have hterm_corr : (∫⁻ x, ∫⁻ y, e x * e y * et (x - y)) =
      ∫⁻ s, ENNReal.ofReal (corr h s * tent b s) := by
    rw [lintegral_lintegral_swap (hm_prod he he hT_sub_meas).aemeasurable]
    have hshift : ∀ y, (∫⁻ x, e x * e y * et (x - y)) =
        ∫⁻ s, e (s + y) * e y * et s := by
      intro y
      rw [← lintegral_add_right_eq_self (fun x => e x * e y * et (x - y)) y]
      congr 1; ext s
      have hsub : s + y - y = s := by ring
      rw [hsub]
    simp_rw [hshift]
    rw [lintegral_lintegral_swap
      ((((he.comp (measurable_snd.add measurable_fst)).mul (he.comp measurable_fst)).mul
        (het.comp measurable_snd))).aemeasurable]
    congr 1; ext s
    have hm_y : Measurable (fun y => e (y + s) * e y) := (he.comp (measurable_add_const s)).mul he
    have hpt : (fun y => e (s + y) * e y * et s) = fun y => (e (y + s) * e y) * et s := by
      ext y; rw [add_comm s y]
    rw [hpt, lintegral_mul_const (et s) hm_y, ← ofReal_corr_eq_lintegral hh0 hh_l2 s,
      ← ENNReal.ofReal_mul (corr_nonneg hh0 s)]
  have hterm_corr_neg : (∫⁻ x, ∫⁻ y, e (-x) * e (-y) * et (x - y)) =
      ∫⁻ s, ENNReal.ofReal (corr h s * tent b s) := by
    rw [← lintegral_neg_eq_self (fun x => ∫⁻ y, e (-x) * e (-y) * et (x - y))]
    have hpt : (fun x => ∫⁻ y, e (- -x) * e (-y) * et (-x - y)) =
        fun x => ∫⁻ y, e x * e y * et (x - y) := by
      ext x
      rw [← lintegral_neg_eq_self (fun y => e (- -x) * e (-y) * et (-x - y))]
      congr 1; ext y
      have heq : -x - -y = -(x - y) := by ring
      rw [neg_neg, neg_neg, heq, hT_even]
    rw [hpt, hterm_corr]
  have hterm_conv : (∫⁻ x, ∫⁻ y, e x * e (-y) * et (x - y)) =
      ∫⁻ s, ENNReal.ofReal (conv h s * tent b s) := by
    have hneg : (∫⁻ x, ∫⁻ y, e x * e (-y) * et (x - y)) =
        ∫⁻ x, ∫⁻ y, e x * e y * et (x + y) := by
      congr 1; ext x
      rw [← lintegral_neg_eq_self (fun y => e x * e (-y) * et (x - y))]
      congr 1; ext y
      rw [neg_neg, sub_neg_eq_add]
    rw [hneg]
    have hT_add_meas : Measurable (fun p : ℝ × ℝ => et (p.1 + p.2)) :=
      het.comp (measurable_fst.add measurable_snd)
    rw [lintegral_lintegral_swap (hm_prod he he hT_add_meas).aemeasurable]
    have hshift : ∀ y, (∫⁻ x, e x * e y * et (x + y)) =
        ∫⁻ s, e (s - y) * e y * et s := by
      intro y
      rw [← lintegral_sub_right_eq_self (fun x => e x * e y * et (x + y)) y]
      congr 1; ext s
      have hsub : s - y + y = s := by ring
      rw [hsub]
    simp_rw [hshift]
    rw [lintegral_lintegral_swap
      ((((he.comp (measurable_snd.sub measurable_fst)).mul (he.comp measurable_fst)).mul
        (het.comp measurable_snd))).aemeasurable]
    congr 1; ext s
    have hm_y : Measurable (fun y => e (s - y) * e y) := (he.comp (measurable_const_sub s)).mul he
    rw [lintegral_mul_const (et s) hm_y, ← ofReal_conv_eq_lintegral hh0 hh_l2 s,
      ← ENNReal.ofReal_mul (conv_nonneg hh0 s)]
  have hterm_conv_neg : (∫⁻ x, ∫⁻ y, e (-x) * e y * et (x - y)) =
      ∫⁻ s, ENNReal.ofReal (conv h s * tent b s) := by
    rw [← lintegral_neg_eq_self (fun x => ∫⁻ y, e (-x) * e y * et (x - y))]
    have hpt : (fun x => ∫⁻ y, e (- -x) * e y * et (-x - y)) =
        fun x => ∫⁻ y, e x * e (-y) * et (x - y) := by
      ext x
      rw [← lintegral_neg_eq_self (fun y => e (- -x) * e y * et (-x - y))]
      congr 1; ext y
      have heq : -x - -y = -(x - y) := by ring
      rw [neg_neg, heq, hT_even]
    rw [hpt, hterm_conv]
  have hm1 : Measurable (fun x => ∫⁻ y, e x * e y * et (x - y)) :=
    (hm_prod he he hT_sub_meas).lintegral_prod_right
  have hm2 : Measurable (fun x => ∫⁻ y, e (-x) * e (-y) * et (x - y)) :=
    (hm_prod (he.comp measurable_neg) (he.comp measurable_neg) hT_sub_meas).lintegral_prod_right
  have hm3 : Measurable (fun x => ∫⁻ y, e x * e (-y) * et (x - y)) :=
    (hm_prod he (he.comp measurable_neg) hT_sub_meas).lintegral_prod_right
  have hm4 : Measurable (fun x => ∫⁻ y, e (-x) * e y * et (x - y)) :=
    (hm_prod (he.comp measurable_neg) he hT_sub_meas).lintegral_prod_right
  have hsplit : (∫⁻ x, ∫⁻ y, eh x * eh y * et (x - y)) =
      (∫⁻ x, ∫⁻ y, e x * e y * et (x - y)) +
      (∫⁻ x, ∫⁻ y, e (-x) * e (-y) * et (x - y)) +
      (∫⁻ x, ∫⁻ y, e x * e (-y) * et (x - y)) +
      (∫⁻ x, ∫⁻ y, e (-x) * e y * et (x - y)) := by
    have hin : ∀ x, (∫⁻ y, eh x * eh y * et (x - y)) =
        (∫⁻ y, e x * e y * et (x - y)) +
        (∫⁻ y, e (-x) * e (-y) * et (x - y)) +
        (∫⁻ y, e x * e (-y) * et (x - y)) +
        (∫⁻ y, e (-x) * e y * et (x - y)) := by
      intro x
      have hexp : ∀ y, eh x * eh y * et (x - y) =
          e x * e y * et (x - y) + e (-x) * e (-y) * et (x - y) +
          e x * e (-y) * et (x - y) + e (-x) * e y * et (x - y) := by
        intro y; rw [heh_eq x, heh_eq y]; ring
      simp_rw [hexp]
      have ma : Measurable (fun y => e x * e y * et (x - y)) :=
        (measurable_const.mul he).mul (het.comp (measurable_const_sub x))
      have mb : Measurable (fun y => e (-x) * e (-y) * et (x - y)) :=
        (measurable_const.mul (he.comp measurable_neg)).mul (het.comp (measurable_const_sub x))
      have mc : Measurable (fun y => e x * e (-y) * et (x - y)) :=
        (measurable_const.mul (he.comp measurable_neg)).mul (het.comp (measurable_const_sub x))
      have md : Measurable (fun y => e (-x) * e y * et (x - y)) :=
        (measurable_const.mul he).mul (het.comp (measurable_const_sub x))
      have mab : Measurable (fun y => e x * e y * et (x - y) + e (-x) * e (-y) * et (x - y)) := ma.add mb
      have mabc : Measurable (fun y => (e x * e y * et (x - y) + e (-x) * e (-y) * et (x - y)) +
          e x * e (-y) * et (x - y)) := mab.add mc
      rw [lintegral_add_left mabc _, lintegral_add_left mab _, lintegral_add_left ma _]
    simp_rw [hin]
    have hm12 : Measurable (fun x => (∫⁻ y, e x * e y * et (x - y)) +
        ∫⁻ y, e (-x) * e (-y) * et (x - y)) := hm1.add hm2
    have hm123 : Measurable (fun x => ((∫⁻ y, e x * e y * et (x - y)) +
        ∫⁻ y, e (-x) * e (-y) * et (x - y)) + ∫⁻ y, e x * e (-y) * et (x - y)) := hm12.add hm3
    rw [lintegral_add_left hm123 _, lintegral_add_left hm12 _, lintegral_add_left hm1 _]
  have hof_rhs : (∫⁻ x, ∫⁻ y, eh x * eh y * et (x - y)) =
      ENNReal.ofReal (2 * ∫ s, (conv h s + corr h s) * tent b s) := by
    rw [hsplit, hterm_corr, hterm_corr_neg, hterm_conv, hterm_conv_neg]
    have hadd_int : Integrable (fun s => (conv h s + corr h s) * tent b s) := by
      have : (fun s => (conv h s + corr h s) * tent b s) =
          fun s => conv h s * tent b s + corr h s * tent b s := by
        ext s; ring
      rw [this]
      exact (conv_tent_integrable hh_meas hh0 hh_supp hh_l2 hb0).add
        (corr_tent_integrable hh_meas hh0 hh_supp hh_l2 hb0)
    rw [ENNReal.ofReal_mul (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hadd_int (ae_of_all _ (fun s =>
        mul_nonneg (add_nonneg (conv_nonneg hh0 s) (corr_nonneg hh0 s)) (tent_nonneg hb0 s)))]
    have hpt : ∀ s, ENNReal.ofReal ((conv h s + corr h s) * tent b s) =
        ENNReal.ofReal (conv h s * tent b s) + ENNReal.ofReal (corr h s * tent b s) := by
      intro s
      rw [add_mul, ENNReal.ofReal_add
        (mul_nonneg (conv_nonneg hh0 s) (tent_nonneg hb0 s))
        (mul_nonneg (corr_nonneg hh0 s) (tent_nonneg hb0 s))]
    simp_rw [hpt]
    have hm_c : Measurable (fun s => ENNReal.ofReal (conv h s * tent b s)) :=
      ENNReal.measurable_ofReal.comp ((conv_measurable hh_meas).mul (tent_continuous b).measurable)
    rw [lintegral_add_left hm_c _, show ENNReal.ofReal 2 = (2 : ENNReal) by norm_num]
    ring
  have hofeq : ENNReal.ofReal (∫ t, symmSmooth h b t ^ 2) =
      ENNReal.ofReal (2 * ∫ s, (conv h s + corr h s) * tent b s) :=
    hof_lhs.trans hof_rhs
  have h1 := congrArg ENNReal.toReal hofeq
  rwa [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg (fun s =>
      mul_nonneg (add_nonneg (conv_nonneg hh0 s) (corr_nonneg hh0 s)) (tent_nonneg hb0 s))))] at h1



noncomputable def tentMix (m : ℕ) (bs lam : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, lam i * tent (bs i) t

lemma tentMix_nonneg {m : ℕ} {bs lam : ℕ → ℝ}
    (hbs : ∀ i < m, 0 < bs i) (hlam : ∀ i < m, 0 ≤ lam i) (t : ℝ) :
    0 ≤ tentMix m bs lam t :=
  Finset.sum_nonneg (fun i hi => mul_nonneg (hlam i (Finset.mem_range.mp hi))
    (tent_nonneg (hbs i (Finset.mem_range.mp hi)) t))

lemma tentMix_supp {m : ℕ} {bs lam : ℕ → ℝ}
    (hbs0 : ∀ i < m, 0 < bs i) (hbs8 : ∀ i < m, bs i ≤ 1 / 8)
    {t : ℝ} (ht : 1 / 2 < |t|) : tentMix m bs lam t = 0 := by
  unfold tentMix
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have h2b : 2 * bs i ≤ |t| := by linarith [hbs8 i hi']
  rw [tent_eq_zero_of_le (hbs0 i hi') h2b, mul_zero]

lemma tentMix_integrable {m : ℕ} {bs lam : ℕ → ℝ} (hbs0 : ∀ i < m, 0 < bs i) :
    Integrable (tentMix m bs lam) := by
  unfold tentMix
  exact integrable_finsetSum _ (fun i hi => (tent_integrable (hbs0 i (Finset.mem_range.mp hi))).const_mul _)

lemma tentMix_continuous {m : ℕ} (bs lam : ℕ → ℝ) : Continuous (tentMix m bs lam) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (tent_continuous (bs i)))

lemma tentMix_sq_integrable {m : ℕ} {bs lam : ℕ → ℝ}
    (hbs0 : ∀ i < m, 0 < bs i) (hbs8 : ∀ i < m, bs i ≤ 1 / 8) :
    Integrable (fun t => tentMix m bs lam t ^ 2) := by
  have heq : (fun t => tentMix m bs lam t ^ 2) =
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun t => tentMix m bs lam t ^ 2) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hlt : 1 / 2 < |t| := by
        simp only [Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1
          exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      rw [tentMix_supp hbs0 hbs8 hlt, sq, mul_zero]
  rw [heq]
  exact ((tentMix_continuous bs lam).pow 2).integrableOn_Icc.integrable_indicator measurableSet_Icc

lemma integral_tentMix {m : ℕ} {bs lam : ℕ → ℝ}
    (hbs0 : ∀ i < m, 0 < bs i) (hsum : ∑ i ∈ Finset.range m, lam i = 1) :
    ∫ t, tentMix m bs lam t = 1 := by
  unfold tentMix
  rw [integral_finsetSum _ (fun i hi => (tent_integrable (hbs0 i (Finset.mem_range.mp hi))).const_mul _)]
  simp_rw [integral_const_mul]
  have h1 : ∀ i ∈ Finset.range m, lam i * ∫ t, tent (bs i) t = lam i := fun i hi => by
    rw [integral_tent (hbs0 i (Finset.mem_range.mp hi)), mul_one]
  rw [Finset.sum_congr rfl h1, hsum]

lemma one_le_integral_tentMix_sq {m : ℕ} {bs lam : ℕ → ℝ}
    (hbs0 : ∀ i < m, 0 < bs i) (hbs8 : ∀ i < m, bs i ≤ 1 / 8)
    (hsum : ∑ i ∈ Finset.range m, lam i = 1) :
    1 ≤ ∫ t, tentMix m bs lam t ^ 2 := by
  let S := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let ind : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hind_int : Integrable ind :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hind_sq : (fun t => ind t ^ 2) = ind := by
    ext t; by_cases ht : t ∈ S <;> simp [ind, ht]
  have hK_ind : (fun t => tentMix m bs lam t * ind t) = tentMix m bs lam := by
    ext t
    by_cases ht : t ∈ S
    · simp [ind, ht]
    · have hlt : 1 / 2 < |t| := by
        simp only [S, Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1
          exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      simp [ind, ht, tentMix_supp hbs0 hbs8 hlt]
  have hcs := integral_mul_sq_le
    (tentMix_sq_integrable hbs0 hbs8)
    (by rw [hind_sq]; exact hind_int)
    (by rw [hK_ind]; exact tentMix_integrable hbs0)
  rw [hK_ind, integral_tentMix hbs0 hsum, one_pow] at hcs
  have hvol : (∫ t, ind t ^ 2) = 1 := by
    rw [hind_sq, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
    norm_num
  rw [hvol, mul_one] at hcs
  exact hcs

lemma integral_conv_sq_le_M_sup {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2)
    (hh_int : Integrable h) (hh_one : ∫ x, h x = 1)
    {M_sup : ℝ} (hM_bdd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ M_sup) :
    ∫ t, conv h t ^ 2 ≤ M_sup := by
  have hle : ∀ t, conv h t ^ 2 ≤ M_sup * conv h t := by
    intro t
    have hc0 := conv_nonneg hh0 t
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [sq]; exact mul_le_mul_of_nonneg_right (hM_bdd t ht) hc0
    · have hlt : 1 / 2 < |t| := by
        simp only [Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1
          exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      rw [conv_eq_zero_of_lt hh_supp hlt, sq, mul_zero, mul_zero]
  calc ∫ t, conv h t ^ 2
      ≤ ∫ t, M_sup * conv h t :=
        integral_mono (conv_sq_integrable hh_meas hh0 hh_supp hh_l2)
          ((conv_integrable hh_meas hh0 hh_supp hh_l2).const_mul _) hle
    _ = M_sup * ∫ t, conv h t := integral_const_mul _ _
    _ = M_sup := by rw [integral_conv hh_meas hh0 hh_supp hh_l2 hh_int hh_one, mul_one]

lemma C1a_set_bddAbove : BddAbove
    {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
      C * (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
        sSup {∫ x, f (t - x) * f x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}} := by
  refine ⟨2, fun C hC => ?_⟩
  let f0 : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ => (1 : ℝ))
  have hf0_0 : 0 ≤ f0 := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hf0_int : Integrable f0 :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hf0_sq : (fun x => f0 x ^ 2) = f0 := by
    ext x
    by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    · simp only [f0, Set.indicator_of_mem hx, one_pow]
    · simp only [f0, Set.indicator_of_notMem hx, zero_pow (by norm_num : 2 ≠ 0)]
  have hf0_l2 : MemLp f0 2 :=
    (memLp_two_iff_integrable_sq (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable).mpr
      (by rw [hf0_sq]; exact hf0_int)
  have hI : (∫ x in (-1 / 4 : ℝ)..(1 / 4), f0 x) = 1 / 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Set.inter_self, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
    norm_num
  have hconv_le : ∀ t, (∫ x, f0 (t - x) * f0 x) ≤ 1 / 2 := by
    intro t
    calc (∫ x, f0 (t - x) * f0 x) ≤ ∫ x, f0 x ^ 2 := conv_le_sq hf0_l2 t
      _ = ∫ x, f0 x := by rw [hf0_sq]
      _ = 1 / 2 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const,
            Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
          norm_num
  have hsup_le : sSup {∫ x, f0 (t - x) * f0 x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} ≤ 1 / 2 := by
    have hne : {∫ x, f0 (t - x) * f0 x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}.Nonempty :=
      ⟨∫ x, f0 (0 - x) * f0 x, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    apply csSup_le hne
    rintro y ⟨t, _, rfl⟩
    exact hconv_le t
  have hC0 := hC hf0_0 hf0_l2
  rw [hI] at hC0
  linarith

lemma C1a_ge_of_normalized_bound {C0 : ℝ} (_hC0_nonneg : 0 ≤ C0)
    (hbound : ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, 1 / 4 < |x| → h x = 0) →
      MemLp h 2 → Integrable h → (∫ x, h x = 1) →
      ∀ M_sup : ℝ, (∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ M_sup) → C0 ≤ M_sup) :
    C0 ≤ Constant1a.C1a := by
  unfold Constant1a.C1a
  apply le_csSup C1a_set_bddAbove
  intro f hf0 hfl2
  let S_f : Set ℝ := {∫ x, f (t - x) * f x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
  have hSf_ne : S_f.Nonempty := ⟨∫ x, f (0 - x) * f x, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hSf_bdd : BddAbove S_f := by
    refine ⟨∫ x, f x ^ 2, ?_⟩
    rintro y ⟨t, _, rfl⟩
    exact conv_le_sq hfl2 t
  have hSf_nonneg : 0 ≤ sSup S_f := by
    have h0 : 0 ≤ ∫ x, f (0 - x) * f x := integral_nonneg (fun x => mul_nonneg (hf0 _) (hf0 _))
    exact h0.trans (le_csSup hSf_bdd ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)
  set I := ∫ x in (-1 / 4 : ℝ)..(1 / 4), f x
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => hf0 x)
  rcases eq_or_lt_of_le hI0 with hIeq | hIpos
  · rw [← hIeq, zero_pow (by norm_num), mul_zero]
    exact hSf_nonneg
  · let g0 := hfl2.aestronglyMeasurable.mk f
    let g : ℝ → ℝ := fun x => max 0 (g0 x)
    have hg_meas : Measurable g :=
      measurable_const.max hfl2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hfg : f =ᵐ[volume] g := by
      filter_upwards [hfl2.aestronglyMeasurable.ae_eq_mk] with x hx
      dsimp only [g, g0]
      rw [← hx]
      exact (max_eq_right (hf0 x)).symm
    have hgl2 : MemLp g 2 := hfl2.ae_eq hfg
    let h : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun x => (1 / I) * g x)
    have hh_meas : Measurable h := ((hg_meas.const_mul (1 / I)).indicator measurableSet_Icc)
    have hh0 : ∀ x, 0 ≤ h x := fun x =>
      Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (le_max_left _ _)) x
    have hh_supp : ∀ x, 1 / 4 < |x| → h x = 0 := by
      intro x hx
      have hn : x ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
        simp only [Set.mem_Icc, not_and, not_le]
        intro _
        rcases le_or_gt 0 x with h1 | h1
        · rwa [abs_of_nonneg h1] at hx
        · rw [abs_of_neg h1] at hx; linarith
      exact Set.indicator_of_notMem hn _
    have hhg_le : ∀ x, h x ≤ (1 / I) * g x := fun x => by
      by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      · exact (Set.indicator_of_mem hx _).le
      · rw [show h x = 0 from Set.indicator_of_notMem hx _]
        exact mul_nonneg (by positivity) (le_max_left _ _)
    have hh_l2 : MemLp h 2 :=
      (hgl2.const_mul (1 / I)).mono' hh_meas.aestronglyMeasurable (ae_of_all _ (fun x => by
        rw [Real.norm_of_nonneg (hh0 x)]
        exact hhg_le x))
    have hh_int : Integrable h := by
      let ind : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ => (1 : ℝ))
      have hind_int : Integrable ind :=
        (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
      have hind_add : Integrable (fun x => ind x + h x ^ 2) := hind_int.add hh_l2.integrable_sq
      refine hind_add.mono hh_meas.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (hh0 x)]
      have hsq0 : 0 ≤ h x ^ 2 := sq_nonneg _
      have hind0 : 0 ≤ ind x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
      rw [Real.norm_of_nonneg (add_nonneg hind0 hsq0)]
      by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      · have hind_x : ind x = 1 := Set.indicator_of_mem hx _
        rw [hind_x]
        nlinarith [hh0 x]
      · have hx0 : h x = 0 := Set.indicator_of_notMem hx _
        rw [hx0]
        linarith
    have hh_one : ∫ x, h x = 1 := by
      have hg_eq_f : (∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), g x) =
          ∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), f x :=
        setIntegral_congr_ae measurableSet_Icc (by filter_upwards [hfg] with x hx _; exact hx.symm)
      have hg_int_Icc : (∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), g x) = I := by
        rw [hg_eq_f, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      rw [integral_indicator measurableSet_Icc, integral_const_mul, hg_int_Icc]
      field_simp
    have hM_bdd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ sSup S_f / I ^ 2 := by
      intro t ht
      have hfg_sub : (fun x => f (t - x)) =ᵐ[volume] (fun x => g (t - x)) :=
        (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae_eq_comp hfg
      have hint_fg : (∫ x, g (t - x) * g x) = ∫ x, f (t - x) * f x :=
        integral_congr_ae (hfg_sub.mul hfg).symm
      have hpt_le : ∀ x, (I * h (t - x)) * (I * h x) ≤ g (t - x) * g x := by
        intro x
        have h1 : I * h (t - x) ≤ g (t - x) := by
          have := mul_le_mul_of_nonneg_left (hhg_le (t - x)) hI0
          rwa [← mul_assoc, mul_one_div_cancel hIpos.ne', one_mul] at this
        have h2 : I * h x ≤ g x := by
          have := mul_le_mul_of_nonneg_left (hhg_le x) hI0
          rwa [← mul_assoc, mul_one_div_cancel hIpos.ne', one_mul] at this
        exact mul_le_mul h1 h2 (mul_nonneg hI0 (hh0 x)) (le_max_left _ _)
      have hint_h : Integrable (fun x => (I * h (t - x)) * (I * h x)) := by
        have : (fun x => (I * h (t - x)) * (I * h x)) = fun x => I ^ 2 * (h (t - x) * h x) := by
          ext x; ring
        rw [this]
        exact (conv_integrable_mul hh_l2 t).const_mul _
      have hint_g : Integrable (fun x => g (t - x) * g x) := conv_integrable_mul hgl2 t
      have hconv_mul : I ^ 2 * conv h t ≤ sSup S_f := by
        calc I ^ 2 * conv h t
            = ∫ x, (I * h (t - x)) * (I * h x) := by
                unfold conv; rw [← integral_const_mul]; congr 1; ext x; ring
          _ ≤ ∫ x, g (t - x) * g x := integral_mono hint_h hint_g hpt_le
          _ = ∫ x, f (t - x) * f x := hint_fg
          _ ≤ sSup S_f := le_csSup hSf_bdd ⟨t, ht, rfl⟩
      exact (le_div_iff₀ (sq_pos_of_pos hIpos)).mpr (by linarith)
    have hC0_le := hbound h hh_meas hh0 hh_supp hh_l2 hh_int hh_one (sSup S_f / I ^ 2) hM_bdd
    exact (le_div_iff₀ (sq_pos_of_pos hIpos)).mp hC0_le


lemma tent_inner_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t, tent a t * tent b t) =
      if a ≤ b then (1 / (2 * b)) * (1 - a / (3 * b)) else (1 / (2 * a)) * (1 - b / (3 * a)) := by
  split_ifs with h
  · exact tent_inner ha h
  · have hba : b ≤ a := le_of_not_ge h
    rw [show (fun t => tent a t * tent b t) = fun t => tent b t * tent a t by ext t; ring]
    exact tent_inner hb hba



/- ### Block D: Fast Pure-Int Sequential Certificate & Kernel-Checked Bounds -/

def ksTentList : List Nat := [128, 96, 64, 40, 24, 14, 8, 4, 1]
def lamsIntList : List Nat := [4979, 2152, 818, 816, 496, 307, 199, 133, 100]
def cIntList : List Int := [54893475, 42179200, 36073800, 92123136, 155545600, 282931200, 561657600, 1501516800, 18063360000]
def cCoshNum : Int := 748
def cCoshDen : Int := 1000000
def D_w : Int := 1000000
def denK : Int := 7056000000
def m1_num : Int := 3999873
def m1_den : Int := 4000000
def D15_nat : Nat := 1000000000000000
def r_lo_num : Nat := 1015747708586685
def r_hi_num : Nat := 1015747708586686
def rn_lo_num : Nat := 984496437005408
def rn_hi_num : Nat := 984496437005409
def D12_nat : Nat := 1000000000000
def D12 : Int := 1000000000000
def E_lo_num : Int := 3197300623571
def mu_lo_num : Int := 860640229745
def mu_hi_num : Int := 860640229876
def K1_sq_num : Int := 107496364672577
def K1_sq_den : Int := 26460000000000
def N_hi_num : Int := 4136688439317
def w1List : List Int := [
  1040, 0, 2055, 0, 2033, 0, 2017, 0, 2006, 0, 1996, 0,
  1987, 0, 1979, 0, 1973, 0, 1965, 0, 1959, 0, 1953, 0,
  1948, 0, 1943, 0, 1940, 0, 1936, 0, 1932, 0, 1928, 0,
  1925, 0, 1922, 0, 1919, 0, 1917, 0, 1915, 0, 1914, 0,
  1913, 0, 1911, 0, 1910, 0, 1909, 0, 1908, 0, 1908, 0,
  1908, 0, 1908, 0, 1903, 0, 1878, 0, 1862, 0, 1852, 0,
  1844, 0, 1838, 0, 1833, 0, 1829, 0, 1825, 0, 1822, 0,
  1819, 0, 1817, 0, 1815, 0, 1814, 0, 1814, 0, 1813, 0,
  1814, 0, 1814, 0, 1815, 0, 1817, 0, 1819, 0, 1821, 0,
  1825, 0, 1828, 0, 1832, 0, 1837, 0, 1841, 0, 1847, 0,
  1853, 0, 1859, 0, 1867, 0, 1874, 0, 1877, 0, 1862, 0,
  1856, 0, 1854, 0, 1856, 0, 1859, 0, 1864, 0, 1870, 0,
  1877, 0, 1884, 0, 1893, 0, 1902, 0, 1912, 0, 1923, 0,
  1936, 0, 1950, 0, 1964, 0, 1977, 0, 1993, 0, 2011, 0,
  2030, 0, 2049, 0, 2072, 0, 2096, 0, 2106, 0, 2075, 0,
  2065, 0, 2066, 0, 2075, 0, 2088, 0, 2107, 0, 2129, 0,
  2154, 0, 2180, 0, 2211, 0, 2247, 0, 2286, 0, 2325, 0,
  2373, 0, 2424, 0, 2457, 0, 2423, 0, 2427, 0, 2454, 0,
  2499, 0, 2558, 0, 2629, 0, 2709, 0, 2808, 0, 2916, 0,
  3004, 0, 2982, 0, 3042, 0, 3158, 0, 3342, 0, 3569, 0,
  3774, 0, 3795, 0, 4074, 0, 4555, 0, 5112, 0, 5440, 0,
  6910, 0, 9935, 0, 15378
]
def w2List : List Int := [
  28193, -45406, 55115, -45430, 54026, -45462, 53232, -45498, 52660, -45537, 52105, -45577,
  51609, -45618, 51195, -45660, 50834, -45703, 50447, -45745, 50073, -45788, 49737, -45830,
  49448, -45871, 49196, -45912, 48969, -45952, 48735, -45990, 48510, -46028, 48299, -46064,
  48101, -46099, 47910, -46133, 47747, -46165, 47615, -46196, 47514, -46225, 47431, -46253,
  47342, -46280, 47224, -46305, 47132, -46330, 47071, -46352, 47018, -46373, 46954, -46391,
  46961, -46408, 46965, -46421, 46678, -46438, 45423, -46472, 44622, -46516, 44075, -46569,
  43651, -46626, 43273, -46689, 42956, -46757, 42688, -46828, 42442, -46903, 42192, -46982,
  41967, -47065, 41776, -47150, 41618, -47237, 41485, -47326, 41371, -47417, 41272, -47510,
  41191, -47605, 41125, -47700, 41076, -47797, 41042, -47896, 41038, -47995, 41069, -48094,
  41134, -48193, 41224, -48291, 41323, -48390, 41425, -48487, 41570, -48584, 41757, -48679,
  41962, -48772, 42167, -48863, 42443, -48951, 42721, -49037, 42745, -49123, 41931, -49224,
  41519, -49333, 41349, -49446, 41311, -49562, 41342, -49678, 41453, -49795, 41634, -49910,
  41867, -50024, 42130, -50135, 42427, -50244, 42753, -50349, 43145, -50449, 43611, -50544,
  44147, -50632, 44732, -50713, 45335, -50786, 45942, -50850, 46661, -50904, 47493, -50947,
  48384, -50976, 49298, -50992, 50410, -50991, 51555, -50973, 52108, -50946, 50591, -50943,
  50092, -50948, 50164, -50953, 50595, -50951, 51245, -50940, 52162, -50915, 53300, -50872,
  54570, -50810, 55918, -50725, 57536, -50615, 59419, -50473, 61457, -50297, 63576, -50086,
  66144, -49831, 68912, -49529, 70871, -49192, 69524, -48870, 70051, -48536, 71706, -48170,
  74313, -47758, 77629, -47287, 81603, -46746, 86111, -46127, 91627, -45411, 97680, -44589,
  102836, -43673, 102679, -42745, 106602, -41741, 113359, -40615, 123558, -39311, 136086, -37790,
  147735, -36062, 150497, -34263, 166093, -32191, 191920, -29681, 221943, -26659, 241208, -23287,
  317134, -18668, 470989, -11557, 746639
]
def V1Cert : List Int := [
  7056021678836640, 7056035579057310, 7056049479277980, 7056041371716301, 7056033264154622, 7056023190284939, 7056013116415256, 7056013358297879,
  7056013600180502, 7056027553876417, 7056041507572332, 7056050073170336, 7056058638768340, 7056054505032716, 7056050371297092, 7056062618795931,
  7056074866294770, 7056057291275165, 7056039716255560, 7056055848849992, 7056071981444424, 7056074042337736, 7056076103231048, 7056078079631244,
  7056080056031440, 7056067254596202, 7056054453160964, 7056070292328310, 7056086131495656, 7056084337301582, 7056082543107508, 7056076369815046,
  7056070196522584, 7056058670144538, 7056047143766492, 7056049471588541, 7056051799410590, 7056050894892280, 7056049990373970, 7056037974684930,
  7056025958995890, 7056020837103049, 7056015715210208, 7055998564189259, 7055981413168310, 7055979855150968, 7055978297133626, 7055981646040373,
  7055984994947120, 7055981843897480, 7055978692847840, 7055986858866086, 7055995024884332, 7055990725750989, 7055986426617646, 7055979622999072,
  7055972819380498, 7055991156046542, 7056009492712586, 7056000034245411, 7055990575778236, 7055983560585838, 7055976545393440, 7055988759058526,
  7056000972723612, 7056003224610582, 7056005476497552, 7055996719613049, 7055987962728546, 7055991818760784, 7055995674793022, 7055987748279444,
  7055979821765866, 7055990700080393, 7056001578394920, 7056006478120601, 7056011377846282, 7056014231249696, 7056017084653110, 7056009103006791,
  7056001121360472, 7056011961027537, 7056022800694602, 7056020804713735, 7056018808732868, 7056020102073319, 7056021395413770, 7056007257601730,
  7055993119789690, 7055986928670866, 7055980737552042, 7055984987269455, 7055989236986868, 7055967872441472, 7055946507896076, 7055957561007869,
  7055968614119662, 7055954481269791, 7055940348419920, 7055939346870231, 7055938345320542, 7055952537152987, 7055966728985432, 7055965835997312,
  7055964943009192, 7055948251039382, 7055931559069572, 7055939253779766, 7055946948489960, 7055924399818171, 7055901851146382, 7055896079914317,
  7055890308682252, 7055905084649554, 7055919860616856, 7055897425467482, 7055874990318108, 7055877115319528, 7055879240320948, 7055875685477543,
  7055872130634138, 7055871046198847, 7055869961763556, 7055882695289929, 7055895428816302, 7055890498350169, 7055885567884036, 7055903417848293,
  7055921267812550, 7055917811681608, 7055914355550666, 7055919688601334, 7055925021652002, 7055909974699095, 7055894927746188, 7055903820350686,
  7055912712955184, 7055914523731977, 7055916334508770, 7055922896785566, 7055929459062362, 7055927131311857, 7055924803561352, 7055920128833194,
  7055915454105036, 7055899694879680, 7055883935654324, 7055894652037204, 7055905368420084, 7055905791275169, 7055906214130254, 7055899876954694,
  7055893539779134, 7055879626931831, 7055865714084528, 7055863294216650, 7055860874348772, 7055862130608227, 7055863386867682, 7055859597201615,
  7055855807535548, 7055833621432387, 7055811435329226, 7055806547555658, 7055801659782090, 7055796663340974, 7055791666899858, 7055790486804342,
  7055789306708826, 7055786368763047, 7055783430817268, 7055786184325630, 7055788937833992, 7055805751165259, 7055822564496526, 7055805852892059,
  7055789141287592, 7055794579850180, 7055800018412768, 7055801730265585, 7055803442118402, 7055790327528104, 7055777212937806, 7055779589006618,
  7055781965075430, 7055778976000476, 7055775986925522, 7055789125513388, 7055802264101254, 7055792810177216, 7055783356253178, 7055787701521760,
  7055792046790342, 7055794148196213, 7055796249602084, 7055798993125127, 7055801736648170, 7055810331261847, 7055818925875524, 7055837910440659,
  7055856895005794, 7055856196999545, 7055855498993296, 7055866681263496, 7055877863533696, 7055884575000052, 7055891286466408, 7055884905536825,
  7055878524607242, 7055887773975752, 7055897023344262, 7055899174751848, 7055901326159434, 7055911308457667, 7055921290755900, 7055918115127664,
  7055914939499428, 7055922013805355, 7055929088111282, 7055932141986907, 7055935195862532, 7055930002847198, 7055924809831864, 7055923747960452,
  7055922686089040, 7055923492193824, 7055924298298608, 7055931510144264, 7055938721989920, 7055938966599236, 7055939211208552, 7055928139203061,
  7055917067197570, 7055908501619087, 7055899936040604, 7055906775934448, 7055913615828292, 7055911220357633, 7055908824886974, 7055913684132172,
  7055918543377370, 7055932349123219, 7055946154869068, 7055941849768924, 7055937544668780, 7055934462457681, 7055931380246582, 7055925435014469,
  7055919489782356, 7055906461219709, 7055893432657062, 7055886957440874, 7055880482224686, 7055884611131945, 7055888740039204, 7055886168222874,
  7055883596406544, 6607398347387714, 6158913098368884, 6000176872792779, 5841440647216674, 5697053605026284, 5552666562835894, 5427476689295155,
  5302286815754416, 5204838728975727, 5107390642197038, 5014852146907817, 4922313651618596, 4835580654895752, 4748847658172908, 4669639194746833,
  4590430731320758, 4521900297844802, 4453369864368846, 4387035261134945, 4320700657901044, 4256735890183364, 4192771122465684, 4131268797072471,
  4069766471679258, 4011155424925041, 3952544378170824, 3897702193192732, 3842860008214640, 3793360026114176, 3743860044013712, 3695391599208512,
  3646923154403312, 3599521501443364, 3552119848483416, 3505785371025196, 3459450893566976, 3414227812005003, 3369004730443030, 3324970918541951,
  3280937106640872, 3238183953921182, 3195430801201492, 3154015421858665, 3112600042515838, 3072758517951780, 3032916993387722, 2995128156308638,
  2957339319229554, 2922459399088033, 2887579478946512, 2853225427625692, 2818871376304872, 2785051053726046, 2751230731147220, 2717942344856921,
  2684653958566622, 2651903558798935, 2619153159031248, 2586952154104549, 2554751149177850, 2523117512584963, 2491483875992076, 2460439608562873,
  2429395341133670, 2398960082026256, 2368524822918842, 2338699439612998, 2308874056307154, 2279684238074824, 2250494419842494, 2221985143275744,
  2193475866708994, 2165699496483376, 2137923126257758, 2110911082816830, 2083899039375902, 2057788411700609, 2031677784025316, 2006749117867158,
  1981820451709000, 1958576439413125, 1935332427117250, 1912355303163025, 1889378179208800, 1866668302823800, 1843958426438800, 1821517041441475,
  1799075656444150, 1776904698160550, 1754733739876950, 1732835745739000, 1710937751601050, 1689315831178150, 1667693910755250, 1646351485566725,
  1625009060378200, 1603950347132525, 1582891633886850, 1562121076884025, 1541350519881200, 1520872023376300, 1500393526871400, 1480207166253375,
  1460020805635350, 1440129656523950, 1420238507412550, 1400647665560325, 1381056823708100, 1361774116389750, 1342491409071400, 1323526202020750,
  1304560994970100, 1285921324682050, 1267281654394000, 1248967245330525, 1230652836267050, 1212673550800250, 1194694265333450, 1177067826501175,
  1159441387668900, 1142188597551400, 1124935807433900, 1108069375928025, 1091202944422150, 1074777140566500, 1058351336710850, 1042476595947150,
  1026601855183450, 1011475746365525, 996349637547600, 981417691036125, 966485744524650, 951748938513975, 937012132503300, 922471875657675,
  907931618812050, 893589665907225, 879247713002400, 865105873707600, 850964034412800, 837024607797000, 823085181181200, 809350647744450,
  795616114307700, 782088250217925, 768560386128150, 755238141546875, 741915896965600, 728799934650900, 715683972336200, 702775925167750,
  689867877999300, 677170192975850, 664472507952400, 651988277474975, 639504046997550, 627236979404525, 614969911811500, 602924149947525,
  590878388083550, 579058876198075, 567239364312600, 555651371374400, 544063378436200, 532711494510475, 521359610584750, 510243895811650,
  499128181038550, 488252209146100, 477376237253650, 466745944005075, 456115650756500, 445740059674525, 435364468592550, 425254471798975,
  415144475005400, 405309268170975, 395474061336550, 385912828526750, 376351595716950, 367075555993825, 357799516270700, 348829012722925,
  339858509175150, 331217529658400, 322576550141650, 314279643048700, 305982735955750, 298092947686625, 290203159417500, 282849289708650,
  275495419999800, 268908422573700, 262321425147600, 255854095497000, 249386765846400, 243040805669025, 236694845491650, 230472230952600,
  224249616413550, 218152488358350, 212055360303150, 206085859577325, 200116358851500, 194277120341850, 188437881832200, 182731705105950,
  177025528379700, 171454224921525, 165882921463350, 160444624895100, 155006328326850, 149701258222425, 144396188118000, 139225826601225,
  134055465084450, 129022282361700, 123989099638950, 119096334425250, 114203569211550, 109455118943625, 104706668675700, 100106924831550,
  95507180987400, 91061578021050, 86615975054700, 82330441461450, 78044907868200, 73924274273850, 69803640679500, 65846699427600,
  61889758175700, 58099802874750, 54309847573800, 50693245866900, 47076644160000, 43643496446550, 40210348733100, 36973115831925,
  33735882930750, 30705818004225, 27675753077700, 24854008888800, 22032264699900, 19434156528150, 16836048356400, 14487979963275,
  12139911570150, 10072458621225, 8005005672300, 6236173227375, 4467340782450, 3077822249775, 1688303717100, 844151858550,
  0, 0
]
def V2Cert : List Int := [
  7059720123961332, 7060580504350323, 7063155831656055, 7067448472404912, 7073481421326225, 7081241915232144, 7090724220566158, 7101945897090932,
  7114896337927101, 7129582395469659, 7146022187488340, 7164184193116271, 7184088184769859, 7205775561369072, 7229209512592052, 7254388266380737,
  7281332138042364, 7310041944890752, 7340563201736620, 7372884720259744, 7406980624893245, 7442892126127022, 7480626908446242, 7520193491908429,
  7561600850108917, 7604833736964515, 7649907200243208, 7696868674330354, 7745716488889625, 7796439012059854, 7849086149942524, 7903657964068152,
  7960133152927679, 8018553729634051, 8078941422348066, 8141310229030844, 8205657865975248, 8271986081416479, 8340327558041883, 8410720284939834,
  8483179842350077, 8557696814758985, 8634293563042293, 8712990473971093, 8793823510177373, 8876813001031354, 8961958551870195, 9049289926518374,
  9138826952573279, 9230602244627065, 9324650304020168, 9420976149829519, 9519572629654519, 9620481864781783, 9723760192506137, 9829427553826849,
  9937477128210918, 10047947460809490, 10160896259966481, 10276316813985253, 10394214761559726, 10514658863356993, 10637701092822621, 10763346740767885,
  10891587131934893, 11022469129749671, 11156055616339461, 11292370740543245, 11431463085032980, 11573341279524277, 11718009386529770, 11865544580812476,
  12016008892445679, 12169406258008065, 12325757492071356, 12485105109957189, 12647489270104664, 12812968099032135, 12981592854967303, 13153385611696452,
  13328382810497083, 13506627066350946, 13688160406695588, 13873026565494183, 14061264380869577, 14252939538923079, 14448110156971835, 14646822020861069,
  14849117995889083, 15055029485511485, 15264616939192108, 15477915675087044, 15694989687250968, 15915912625863689, 16140713387613610, 16369437249276397,
  16602146270290966, 16838907758389970, 17079806098042345, 17324884535242238, 17574175993397963, 17827764945399681, 18085686985737837, 18348004696433430,
  18614817103974972, 18886180931438201, 19162161356857353, 19442815156239838, 19728215177862819, 20018444509848893, 20313572548463176, 20613651851581441,
  20918732856544476, 21228930064927310, 21544338077911506, 21865000001672614, 22190978656534307, 22522373634651467, 22859274319376121, 23201769750531115,
  23549933096549081, 23903823561713152, 24263553108348325, 24629206190365375, 25000874311745884, 25378651187113460, 25762605191251742, 26152848053350835,
  26549496605108165, 26952636365228548, 27362337537409870, 27778704192274113, 28201850916851759, 28631891529788900, 29068925929387066, 29513036483387751,
  29964337064460156, 30422974630233285, 30889064449784237, 31362682243854528, 31843938489890727, 32332966254421214, 32829905269508722, 33334868180353093,
  33847951284861706, 34369282497855950, 34899015259783233, 35437266653574264, 35984151713160894, 36539833985115268, 37104449943674856, 37678115600372197,
  38260991369695487, 38853226865672445, 39454933844625969, 40066242999275753, 40687335965115586, 41318391345239389, 41959520296171948, 42610874892559642,
  43272631387582399, 43944957762846383, 44628030650726569, 45321999515983935, 46027033729311606, 46743299000480920, 47470957768431256, 48210203028615777,
  48961236281909141, 49724234260906903, 50499359589493031, 51286796597243251, 52086756203634452, 52899437443247638, 53725022314915016, 54563727678565280,
  55415763399583113, 56281328419108600, 57160633906002319, 58053894197749436, 58961335797569724, 59883165939085624, 60819607861333113, 61770901943225781,
  62737294941894609, 63718989913613540, 64716227841552398, 65729277095779275, 66758373682213148, 67803778246698931, 68865742072306996, 69944518103021650,
  71040349613026662, 72153506913733712, 73284305560184167, 74433003143256001, 75599845565907953, 76785143941535108, 77989207657748844, 79212308466725464,
  80454748014925171, 81716815060375406, 82998813500002383, 84301092454025125, 85623962688663241, 86967734162557537, 88332730511510504, 89719297973534263,
  91127763109866228, 92558495986437201, 94011848139773695, 95488127628066602, 96987698004748310, 98510946222762630, 100058264295505954, 101630013003786335,
  103226564089402025, 104848306617845350, 106495658216157744, 108169014283003862, 109868784103508461, 111595382527833577, 113349200092925385, 115130687025756000,
  116940294557083949, 118778474433134266, 120645647233523311, 122542249416572201, 124468773385377889, 126425694603129532, 128413488371801997, 130432616569887032,
  132483587275176668, 134566926999391180, 136683123503464880, 138832677204791853, 141016127965351872, 143234006396098282, 145486847928591907, 147775203933845317,
  150099638861754414, 152460717843580651, 154859028291275256, 157295142603977864, 159769649855506308, 162283177560078877, 164836312660419429, 167429677296830064,
  170063928414009014, 172739695630434542, 175457628779297882, 178218400094419774, 181022687891918818, 183871159386609224, 186764528696785500, 189703482961959323,
  192688750537863622, 173603746232829301, 154218775620700274, 148818299520469448, 143332995428552124, 138469178093224262, 133528960036875622, 129457853572180286,
  125322800194607992, 122490894334640518, 119614516402418433, 116935090259423143, 114213581529698338, 111735630891038640, 109218757981012752, 107033416983201489,
  104813747449731534, 103085796539391449, 101330701849733679, 99656320976840482, 97955632529016810, 96345084083161909, 94709225900440268, 93169092696085286,
  91604751548165126, 90158406777644518, 88689323776622993, 87383011130722904, 86056157328820119, 84971888915415593, 83870566296208251, 82802789351738666,
  81718213676915487, 80669182081702214, 79603642858065529, 78573960771567933, 77528072254918817, 76520528314852412, 75497123043605886, 74516250183598426,
  73519932535642271, 72571080434892109, 71607284581256284, 70694283374199128, 69766899849397240, 68902524335214710, 68024529075452649, 67233929130165609,
  66430867527031322, 65758604773263157, 65075739278440296, 64408036943981115, 63729802238187155, 63067188744604191, 62394121620390749, 61736668381377976,
  61068841606955483, 60417011401985812, 59754895149953990, 59109426524928542, 58453771153914129, 57815748079158279, 57167654643869133, 56538400620862258,
  55899213566758968, 55279970138948688, 54650950544796326, 54042074423341081, 53423584804861068, 52826672431411753, 52220334395347762, 51637983598318516,
  51046435814621779, 50481689723633315, 49908023369367877, 49362990458229602, 48809347183524620, 48291411811348762, 47765292123467681, 47289146718467304,
  46805474231624675, 46397236762634100, 45982540110315200, 45574444528060700, 45159892359765750, 44751960448618325, 44337574846388425, 43929872469210525,
  43515720509199575, 43108353679714575, 42694543136149800, 42287649698506800, 41874320645000550, 41468068404892325, 41055391357770825, 40649972985115725,
  40238143613521175, 39833792887159950, 39423048696738350, 39020023486066525, 38610626549649000, 38209162226558575, 37801351618979375, 37401501187856925,
  36995330700572475, 36597299269355475, 36192977342420850, 35797078475706800, 35394923623052700, 35001610218651650, 34602082476270925, 34211901350306400,
  33815556134277050, 33429006517911725, 33036350851392350, 32653532033660650, 32264666864411625, 31886188063068150, 31501732119557875, 31128607523967975,
  30749590905673150, 30383018111393675, 30010657288698100, 29651473921417250, 29286619635238875, 28937735572739525, 28583343440079050, 28250534925912250,
  27912471955242875, 27605991231064575, 27294670849561850, 26988010782864950, 26676509099834650, 26369713361444075, 26058074663043325, 25751212000825150,
  25439506165080525, 25132660240776025, 24820972198841175, 24514235147768975, 24202658511234525, 23896147274924050, 23584800786310750, 23278646385666000,
  22967663158087200, 22661967437709425, 22351450846931850, 22046179384956825, 21736094541108675, 21431293357863550, 21121686897209325, 20817451799006975,
  20508421097167850, 20204893237197200, 19896581662072675, 19593938375403175, 19286526025102875, 18984979006301000, 18678680912189725, 18378470406093350,
  18073530487240900, 17774943917635975, 17471654128358500, 17175006319365475, 16873686448819900, 16579265502922500, 16280208167372100, 15988088805706675,
  15691369836266425, 15401803219798975, 15107677751562725, 14821039813789825, 14529889639731725, 14246718223341975, 13959089627237300, 13680031062847450,
  13396580461388425, 13122221593236700, 12843545055797225, 12573993477213875, 12300200274404000, 12036162465409425, 11767970153023350, 11510626548981175,
  11249234036872125, 10999980238316300, 10746805107022950, 10506616952329575, 10262650296989300, 10034923453504775, 9803614307435025, 9595096922811575,
  9383299532313525, 9205990314455025, 9025891959131775, 8848863137143575, 8669049843636000, 8492394901106025, 8312961525338925, 8136789864962850,
  7957847566223100, 7782278855776425, 7603949168217675, 7429109388225525, 7251520213644525, 7077561913073925, 6900868215750600, 6727957337576475,
  6552327640479075, 6380588298848400, 6206148637395525, 6035525389898550, 5862219498278325, 5692758949475325, 5520634090969725, 5352445423982475,
  5181612538304475, 5014858951434150, 4845483761984775, 4680369898106175, 4512660286475250, 4349430147084750, 4183633957311900, 4022564699564775,
  3858963370496325, 3700391765861700, 3539327393633850, 3383625016044000, 3225474993297375, 3072969995945850, 2918067635860650, 2768801682894975,
  2617189308340425, 2471428688007825, 2323376759135250, 2181547499695200, 2037488741768025, 1900212511824900, 1760778364486050, 1628814450586050,
  1494776112265800, 1368847461474675, 1240939242188100, 1121292326208600, 999764595095175, 887354285924925, 773176900900950, 669534671598975,
  564263149065525, 471174849054000, 376623143892450, 295312184048700, 212722919852625, 147542242957200, 81336814670475, 40985609280525,
  0, 0
]
def eLoList : List Nat := [
  1000000000000, 1015747708586, 1031743407498, 1047991002015, 1064494458916, 1081257807447,
  1098285140305, 1115580614639, 1133148453063, 1150992944687, 1169118446165, 1187529382758,
  1206230249415, 1225225611871, 1244520107759, 1264118447746, 1284025416680, 1304245874759,
  1324784758720, 1345647083040, 1366837941164, 1388362506746, 1410226034914, 1432433863553,
  1454991414605, 1477904195398, 1501177799986, 1524817910516, 1548830298618, 1573220826810,
  1597995449933, 1623160216601, 1648721270681, 1674684852792, 1701057301828, 1727845056506,
  1755054656938, 1782692746229, 1810766072096, 1839281488518, 1868245957408, 1897666550313,
  1927550450142, 1957904952916, 1988737469554, 2020055527679, 2051866773457, 2084178973464,
  2117000016580, 2150337915919, 2184200810781, 2218596968643, 2253534787176, 2289022796294,
  2325069660238, 2361684179691, 2398875293926, 2436652082990, 2475023769920, 2513999722993,
  2553589458017, 2593802640651, 2634649088767, 2676138774845, 2718281828408, 2761088538498,
  2804569356184, 2848734897116, 2893595944116, 2939163449811, 2985448539307, 3032462512904,
  3080216848857, 3128723206176, 3177993427475, 3228039541861, 3278873767872, 3330508516460,
  3382956394022, 3436230205476, 3490342957388, 3545307861148, 3601138336195, 3657848013293,
  3715450737860, 3773960573348, 3833391804674, 3893758941712, 3955076722832, 4017360118501,
  4080624334934, 4144884817812, 4210157256048, 4276457585620, 4343801993461, 4412206921412,
  4481689070234, 4552265403688, 4623953152674, 4696769819440, 4770733181855, 4845861297747,
  4922172509315, 4999685447605, 5078419037058, 5158392500134, 5239625362001, 5322137455305,
  5405948925009, 5491080233314, 5577552164654, 5665385830770, 5754602675864, 5845224481835,
  5937273373598, 6030771824484, 6125742661728, 6222209072041, 6320194607272, 6419723190158,
  6520819120163, 6623507079413, 6727812138721, 6833759763707, 6941375821017, 7050686584637,
  7161718742307, 7274499402040, 7389056098737, 7505416800910, 7623609917512, 7743664304871,
  7865609273737, 7989474596436, 8115290514141, 8243087744253, 8372897487903, 8504751437568,
  8638681784809, 8774721228129, 8912902980958, 9053260779763, 9195828892281, 9340642125889,
  9487735836100, 9637145935194, 9788908900988, 9943061785742, 10099642225203, 10258688447795,
  10420239283952, 10584334175599, 10751013185780, 10920317008441, 11092286978364, 11266965081259,
  11444393964015, 11624616945111, 11807678025194, 11993621897820, 12182493960365, 12374340325111,
  12569207830503, 12767144052583, 12968197316607, 13172416708843, 13379852088556, 13590554100179,
  13804574185680, 14021964597119, 14242778409407, 14467069533263, 14694892728376, 14926303616775,
  15161358696408, 15400115354937, 15642631883747, 15888967492181, 16139182321991, 16393337462025,
  16651494963140, 16913717853352, 17180070153223, 17450616891494, 17725424120959, 18004558934591,
  18288089481924, 18576084985692, 18868615758728, 19165753221130, 19467569917700, 19774139535654,
  20085536922613, 20401838104877, 20723120305985, 21049461965570, 21380942758510, 21717643614379,
  22059646737207, 22407035625549, 22759895092871, 23118311288257, 23482371717440, 23852165264170,
  24227782211911, 24609314265885, 24996854575462, 25390497756900, 25790339916446, 26196478673801,
  26609013185953, 27028044171384, 27453673934663, 27886006391419, 28325147093717, 28771203255823,
  29224283780383, 29684499285011, 30151962129293, 30626786442221, 31109088150059, 31598985004643,
  32096596612131, 32602044462203, 33115451957723, 33636944444869, 34166649243733, 34704695679406,
  35251215113554, 35806340976488, 36370208799741, 36942956249156, 37524723158498, 38115651563594,
  38715885737009, 39325572223270, 39944859874646, 40573899887487, 41212845839140, 41861853725442,
  42521081998808, 43190691606915, 43870846031998, 44561711330761, 45263456174921, 45976251892389,
  46700272509098, 47435694791490, 48182698289673, 48941465381258, 49712181315887, 50495034260458,
  51290215345066, 52097918709668, 52918341551480, 53751684173123, 54598150031524
]
def eHiList : List Nat := [
  1000000000000, 1015747708587, 1031743407500, 1047991002018, 1064494458920, 1081257807452,
  1098285140311, 1115580614646, 1133148453071, 1150992944696, 1169118446175, 1187529382769,
  1206230249427, 1225225611884, 1244520107773, 1264118447761, 1284025416696, 1304245874777,
  1324784758739, 1345647083060, 1366837941185, 1388362506769, 1410226034939, 1432433863579,
  1454991414633, 1477904195427, 1501177800016, 1524817910548, 1548830298652, 1573220826846,
  1597995449970, 1623160216639, 1648721270721, 1674684852833, 1701057301870, 1727845056550,
  1755054656984, 1782692746276, 1810766072144, 1839281488567, 1868245957458, 1897666550365,
  1927550450195, 1957904952971, 1988737469611, 2020055527738, 2051866773518, 2084178973527,
  2117000016645, 2150337915986, 2184200810850, 2218596968715, 2253534787250, 2289022796370,
  2325069660316, 2361684179771, 2398875294008, 2436652083074, 2475023770006, 2513999723082,
  2553589458109, 2593802640746, 2634649088864, 2676138774944, 2718281828510, 2761088538602,
  2804569356290, 2848734897225, 2893595944228, 2939163449926, 2985448539425, 3032462513025,
  3080216848981, 3128723206303, 3177993427605, 3228039541994, 3278873768008, 3330508516600,
  3382956394165, 3436230205622, 3490342957537, 3545307861300, 3601138336350, 3657848013452,
  3715450738023, 3773960573514, 3833391804844, 3893758941886, 3955076723010, 4017360118682,
  4080624335119, 4144884818001, 4210157256241, 4276457585817, 4343801993662, 4412206921617,
  4481689070443, 4552265403901, 4623953152891, 4696769819662, 4770733182081, 4845861297978,
  4922172509551, 4999685447845, 5078419037303, 5158392500384, 5239625362256, 5322137455565,
  5405948925274, 5491080233584, 5577552164929, 5665385831050, 5754602676149, 5845224482126,
  5937273373895, 6030771824787, 6125742662037, 6222209072356, 6320194607593, 6419723190485,
  6520819120496, 6623507079753, 6727812139067, 6833759764059, 6941375821375, 7050686585001,
  7161718742678, 7274499402418, 7389056099122, 7505416801302, 7623609917911, 7743664305277,
  7865609274150, 7989474596857, 8115290514570, 8243087744690, 8372897488348, 8504751438021,
  8638681785270, 8774721228598, 8912902981436, 9053260780250, 9195828892777, 9340642126394,
  9487735836613, 9637145935716, 9788908901520, 9943061786283, 10099642225753, 10258688448354,
  10420239284521, 10584334176178, 10751013186369, 10920317009040, 11092286978973, 11266965081878,
  11444393964644, 11624616945751, 11807678025845, 11993621898482, 12182493961039, 12374340325797,
  12569207831201, 12767144053293, 12968197317329, 13172416709577, 13379852089302, 13590554100938,
  13804574186452, 14021964597904, 14242778410205, 14467069534074, 14694892729200, 14926303617613,
  15161358697260, 15400115355803, 15642631884628, 15888967493076, 16139182322901, 16393337462950,
  16651494964080, 16913717854308, 17180070154196, 17450616892484, 17725424121965, 18004558935614,
  18288089482964, 18576084986749, 18868615759802, 19165753222222, 19467569918810, 19774139536783,
  20085536923761, 20401838106044, 20723120307171, 21049461966776, 21380942759736, 21717643615625,
  22059646738474, 22407035626837, 22759895094180, 23118311289587, 23482371718792, 23852165265544,
  24227782213308, 24609314267305, 24996854576905, 25390497758366, 25790339917936, 26196478675316,
  26609013187493, 27028044172949, 27453673936253, 27886006393036, 28325147095360, 28771203257493,
  29224283782081, 29684499286736, 30151962131046, 30626786444003, 31109088151870, 31598985006484,
  32096596614002, 32602044464104, 33115451959655, 33636944446833, 34166649245729, 34704695681435,
  35251215115616, 35806340978584, 36370208801871, 36942956251320, 37524723160697, 38115651565828,
  38715885739279, 39325572225577, 39944859876991, 40573899889870, 41212845841562, 41861853727903,
  42521082001309, 43190691609457, 43870846034581, 44561711333385, 45263456177588, 45976251895099,
  46700272511852, 47435694794288, 48182698292516, 48941465384147, 49712181318822, 50495034263440,
  51290215348096, 52097918712747, 52918341554609, 53751684176302, 54598150034754
]
def eInvLoList : List Nat := [
  1000000000000, 984496437005, 969233234475, 954206665967, 939413062811, 924848813213,
  910510361376, 896394206631, 882496902580, 868815056258, 855345327302, 842084427138,
  829029118175, 816176213017, 803522573683, 791065110844, 778800783065, 766726596064,
  754839601982, 743136898661, 731615628939, 720272979947, 709106182429, 698112510059,
  687289278781, 676633846151, 666143610692, 655816011260, 645648526416, 635638673814,
  625784009592, 616082127778, 606530659700, 597127273409, 587869673109, 578755598599,
  569782824717, 560949160800, 552252450148, 543690569498, 535261428504, 526962969228,
  518793165638, 510750023113, 502831577955, 495035896910, 487361076697, 479805243543,
  472366552724, 465043188117, 457833361754, 450735313389, 443747310063, 436867645687,
  430094640621, 423426641266, 416862019659, 410399173077, 404036523644, 397772517947,
  391605626657, 385534344155, 379557188163, 373672699386, 367879441151, 362175999060,
  356560980643, 351033015018, 345590752556, 340232864553, 334958042904, 329764999785,
  324652467337, 319619197358, 314663960997, 309785548455, 304982768689, 300254449122,
  295599435355, 291016590887, 286504796837, 282062951670, 277689970930, 273384786972,
  269146348705, 264973621333, 260865586102, 256821240054, 252839595780, 248919681179,
  245060539221, 241261227713, 237520819070, 233838400089, 230213071722, 226643948862,
  223130160123, 219670847629, 216265166804, 212912286166, 209611387125, 206361663780,
  203162322725, 200012582856, 196911675177, 193858842616, 190853339837, 187894433060,
  184981399880, 182113529094, 179290120523, 176510484845, 173773943423, 171079828144,
  168427481251, 165816255185, 163245512427, 160714625341, 158222976022, 155769956146,
  153354966818, 150977418429, 148636730511, 146332331596, 144063659074, 141830159060,
  139631286254, 137466503811, 135335283209, 133237104120, 131171454283, 129137829378,
  127135732905, 125164676061, 123224177620, 121313763819, 119432968239, 117581331692,
  115758402109, 113963734429, 112196890493, 110457438933, 108744955070, 107059020808,
  105399224534, 103765161016, 102156431305, 100572642636, 99013408335, 97478347721,
  95967086016, 94479254252, 93014489182, 91572433189, 90152734202, 88755045608,
  87379026167, 86024339930, 84690656156, 83377649233, 82084998595, 80812388648,
  79559508689, 78326052834, 77111719939, 75916213531, 74739241732, 73580517189,
  72439757005, 71316682668, 70211019985, 69122499013, 68050853995, 66995823293,
  65957149326, 64934578506, 63927861177, 62936751554, 61961007661, 61000391275,
  60054667866, 59123606539, 58206979980, 57304564399, 56416139474, 55541488301,
  54680397338, 53832656353, 52998058374, 52176399637, 51367479538, 50571100583,
  49787068339, 49015191388, 48255281280, 47507152486, 46770622354, 46045511064,
  45331641582, 44628839621, 43936933594, 43255754576, 42585136260, 41924914917,
  41274929357, 40635020889, 40005033282, 39384812728, 38774207802, 38173069428,
  37581250841, 36998607551, 36424997308, 35860280067, 35304317955, 34756975237,
  34218118281, 33687615528, 33165337458, 32651156559, 32144947296, 31646586080,
  31155951239, 30672922986, 30197383392, 29729216356, 29268307577, 28814544526,
  28367816419, 27928014190, 27495030462, 27068759525, 26649097306, 26235941347,
  25829190777, 25428746290, 25034510120, 24646386015, 24264279216, 23888096434,
  23517745826, 23153136972, 22794180854, 22440789835, 22092877636, 21750359315,
  21413151249, 21081171109, 20754337844, 20432571659, 20115793997, 19803927517,
  19496896079, 19194624722, 18897039648, 18604068203, 18315638859
]
def eInvHiList : List Nat := [
  1000000000000, 984496437006, 969233234477, 954206665970, 939413062815, 924848813218,
  910510361382, 896394206638, 882496902588, 868815056267, 855345327312, 842084427148,
  829029118185, 816176213027, 803522573694, 791065110856, 778800783078, 766726596078,
  754839601997, 743136898677, 731615628955, 720272979964, 709106182446, 698112510077,
  687289278800, 676633846171, 666143610713, 655816011281, 645648526438, 635638673837,
  625784009616, 616082127802, 606530659724, 597127273433, 587869673134, 578755598624,
  569782824743, 560949160827, 552252450176, 543690569526, 535261428532, 526962969257,
  518793165668, 510750023143, 502831577985, 495035896941, 487361076729, 479805243575,
  472366552757, 465043188150, 457833361788, 450735313423, 443747310098, 436867645723,
  430094640658, 423426641303, 416862019696, 410399173114, 404036523681, 397772517984,
  391605626694, 385534344192, 379557188201, 373672699424, 367879441190, 362175999100,
  356560980683, 351033015058, 345590752596, 340232864593, 334958042944, 329764999825,
  324652467377, 319619197398, 314663961037, 309785548495, 304982768730, 300254449163,
  295599435396, 291016590929, 286504796880, 282062951714, 277689970974, 273384787017,
  269146348750, 264973621378, 260865586148, 256821240101, 252839595827, 248919681226,
  245060539268, 241261227760, 237520819118, 233838400137, 230213071770, 226643948910,
  223130160171, 219670847677, 216265166852, 212912286215, 209611387174, 206361663829,
  203162322775, 200012582906, 196911675228, 193858842667, 190853339888, 187894433111,
  184981399931, 182113529145, 179290120574, 176510484896, 173773943475, 171079828196,
  168427481303, 165816255237, 163245512479, 160714625393, 158222976075, 155769956199,
  153354966871, 150977418482, 148636730564, 146332331649, 144063659128, 141830159114,
  139631286308, 137466503865, 135335283263, 133237104174, 131171454337, 129137829432,
  127135732959, 125164676115, 123224177675, 121313763874, 119432968294, 117581331747,
  115758402164, 113963734484, 112196890548, 110457438988, 108744955125, 107059020863,
  105399224589, 103765161072, 102156431361, 100572642693, 99013408392, 97478347778,
  95967086073, 94479254309, 93014489239, 91572433246, 90152734259, 88755045665,
  87379026224, 86024339987, 84690656213, 83377649290, 82084998652, 80812388705,
  79559508746, 78326052891, 77111719996, 75916213588, 74739241789, 73580517246,
  72439757062, 71316682726, 70211020043, 69122499071, 68050854053, 66995823351,
  65957149384, 64934578564, 63927861235, 62936751612, 61961007719, 61000391333,
  60054667924, 59123606597, 58206980038, 57304564457, 56416139533, 55541488360,
  54680397397, 53832656412, 52998058433, 52176399696, 51367479597, 50571100642,
  49787068398, 49015191447, 48255281339, 47507152545, 46770622413, 46045511123,
  45331641641, 44628839680, 43936933653, 43255754635, 42585136319, 41924914976,
  41274929416, 40635020948, 40005033341, 39384812787, 38774207861, 38173069487,
  37581250900, 36998607610, 36424997367, 35860280126, 35304318015, 34756975297,
  34218118341, 33687615588, 33165337518, 32651156619, 32144947356, 31646586140,
  31155951299, 30672923046, 30197383452, 29729216416, 29268307637, 28814544586,
  28367816479, 27928014250, 27495030522, 27068759585, 26649097366, 26235941407,
  25829190837, 25428746350, 25034510180, 24646386075, 24264279276, 23888096494,
  23517745886, 23153137032, 22794180914, 22440789895, 22092877696, 21750359375,
  21413151309, 21081171169, 20754337904, 20432571719, 20115794057, 19803927577,
  19496896139, 19194624782, 18897039708, 18604068263, 18315638919
]
def sqLoList : List Nat := [
  1015747708586, 1031743407497, 1064494458913, 1133148453056,
  1284025416663, 1648721270636, 2718281828247, 7389056097777,
  54598150016095, 2980957985180014, 8886110509408488566
]
def sqHiList : List Nat := [
  1015747708587, 1031743407500, 1064494458920, 1133148453072,
  1284025416700, 1648721270732, 2718281828565, 7389056099507,
  54598150041662, 2980957987971837, 8886110526053102705
]
def sqnLoList : List Nat := [
  984496437005, 969233234475, 939413062810, 882496902578,
  778800783059, 606530659693, 367879441147, 135335283218,
  18315638883, 335462627, 112535
]
def sqnHiList : List Nat := [
  984496437006, 969233234478, 939413062817, 882496902592,
  778800783085, 606530659734, 367879441198, 135335283257,
  18315638895, 335462629, 112536
]

def addList : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: addList xs ys

def wPad (w : List Int) : List Int :=
  let tail := w.drop 1
  let mid := match w with | w0 :: _ => 2 * w0 | [] => 0
  tail.reverse ++ [mid] ++ tail ++ List.replicate 512 0

def tentStencil (k : Nat) (c : Int) (wp : List Int) : List Int :=
  let a := (wp.drop (257 - 2 * k)).take 512
  let b := (wp.drop 257).take 512
  let d := (wp.drop (257 + 2 * k)).take 512
  let comb := addList a (addList (b.map (fun x => -2 * x)) d)
  comb.map (fun x => c * x)

def stencil9 (wp : List Int) : List Int :=
  let zero512 : List Int := List.replicate 512 0
  (List.zip ksTentList cIntList).foldl
    (fun acc p => addList acc (tentStencil p.1 p.2 wp)) zero512

def checkD2 : List Int → List Int → Bool
  | v0 :: v1 :: v2 :: vs, r :: rs =>
    (v0 - 2 * v1 + v2 == r) && checkD2 (v1 :: v2 :: vs) rs
  | [_, _], [] => true
  | _, _ => false

def checkV1Ge (m1n m1d denKDw : Int) : List Int → Bool
  | [] => true
  | v :: vs => decide (m1n * denKDw ≤ v * m1d) && checkV1Ge m1n m1d denKDw vs

def checkV2Ge (denKDw D12_i : Int) : List Int → List Nat → List Nat → Bool
  | [], [], [] => true
  | v :: vs, eh :: ehs, eih :: eihs =>
    decide ((((eh + eih : Nat) : Int)) * denKDw ≤ v * (2 * D12_i)) &&
      checkV2Ge denKDw D12_i vs ehs eihs
  | _, _, _ => false

def dotOverlap : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotOverlap xs ys

def checkMulHi (r D : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a * r ≤ b * D) && checkMulHi r D (b :: rest)

def checkMulLo (r D : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b * D ≤ a * r) && checkMulLo r D (b :: rest)

def checkSqHi (D : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a * a ≤ b * D) && checkSqHi D (b :: rest)

def checkSqLo (D : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b * D ≤ a * a) && checkSqLo D (b :: rest)

theorem w1List_len : w1List.length = 257 := by decide +kernel
theorem w2List_len : w2List.length = 257 := by decide +kernel
theorem V1Cert_tail : V1Cert.drop 512 = [0, 0] := by decide +kernel
theorem V2Cert_tail : V2Cert.drop 512 = [0, 0] := by decide +kernel

theorem V1Cert_d2_ok : checkD2 V1Cert (stencil9 (wPad w1List)) = true := by decide +kernel
theorem V2Cert_d2_ok : checkD2 V2Cert (stencil9 (wPad w2List)) = true := by decide +kernel

theorem V1Cert_ge_m1 : checkV1Ge m1_num m1_den (denK * D_w) (V1Cert.take 257) = true := by
  decide +kernel

theorem V2Cert_ge_cosh :
    checkV2Ge (denK * D_w) D12 (V2Cert.take 257) eHiList eInvHiList = true := by
  decide +kernel

theorem eHi_steps_ok : checkMulHi r_hi_num D15_nat eHiList = true := by decide +kernel
theorem eInvHi_steps_ok : checkMulHi rn_hi_num D15_nat eInvHiList = true := by decide +kernel
theorem eLo_steps_ok : checkMulLo r_lo_num D15_nat eLoList = true := by decide +kernel
theorem eInvLo_steps_ok : checkMulLo rn_lo_num D15_nat eInvLoList = true := by decide +kernel
theorem sqHi_steps_ok : checkSqHi D12_nat sqHiList = true := by decide +kernel
theorem sqLo_steps_ok : checkSqLo D12_nat sqLoList = true := by decide +kernel
theorem sqnHi_steps_ok : checkSqHi D12_nat sqnHiList = true := by decide +kernel
theorem sqnLo_steps_ok : checkSqLo D12_nat sqnLoList = true := by decide +kernel

def Q11_int : Int := dotOverlap w1List (V1Cert.take 257)
def Q12_int : Int := dotOverlap w1List (V2Cert.take 257)
def Q22_int : Int := dotOverlap w2List (V2Cert.take 257)
def D_Q_int : Int := denK * D_w * D_w
def Delta_int : Int := Q11_int * Q22_int - Q12_int * Q12_int

theorem cert_Delta_pos : 0 < Delta_int := by decide +kernel
theorem cert_cQ22_lt : cCoshNum * Q22_int < cCoshDen * D_Q_int := by decide +kernel
theorem cert_denom_pos : 0 < cCoshDen * Q11_int * D_Q_int - cCoshNum * Delta_int := by decide +kernel

theorem cert_E_lo_ok :
    E_lo_num * (cCoshDen * Q11_int * D_Q_int - cCoshNum * Delta_int) * (m1_den * m1_den) ≤
      D12 * (cCoshDen * D_Q_int - cCoshNum * Q22_int) * D_Q_int * (m1_num * m1_num) := by
  decide +kernel

theorem cert_mu_lo_pos : 0 < mu_lo_num := by decide +kernel

theorem cert_mu_lo_ok :
    mu_lo_num * (16 * cCoshDen) ≤
      16 * cCoshDen * D12 - cCoshNum * ((sqHiList.getD 9 0 : Int) - (sqnLoList.getD 9 0 : Int)) := by
  decide +kernel

theorem cert_mu_hi_ok :
    16 * cCoshDen * D12 - cCoshNum * ((sqLoList.getD 9 0 : Int) - (sqnHiList.getD 9 0 : Int)) ≤
      mu_hi_num * (16 * cCoshDen) := by
  decide +kernel

def cross_num_int : Int :=
  (List.zip ksTentList cIntList).foldl
    (fun acc p =>
      let k := p.1
      let ci := p.2
      let s := (eLoList.getD (2 * k) 0 : Int) + (eInvLoList.getD (2 * k) 0 : Int) - 2 * D12
      acc + 4 * ci * s) 0

theorem cert_N_hi_ok :
    K1_sq_num * (cCoshDen * cCoshDen * 64 * denK * D12) -
      2 * cCoshNum * cross_num_int * (K1_sq_den * cCoshDen * 64) +
      cCoshNum * cCoshNum * (32 * D12 + (sqHiList.getD 10 0 : Int) - (sqnLoList.getD 10 0 : Int)) *
        (K1_sq_den * denK) ≤
      N_hi_num * (K1_sq_den * cCoshDen * cCoshDen * 64 * denK) := by
  decide +kernel

theorem cert_K1_sq_eq :
    (∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
      ((lamsIntList.getD i 0 : ℚ) / 10000) * ((lamsIntList.getD j 0 : ℚ) / 10000) *
        (1 / (2 * (((max (ksTentList.getD i 1) (ksTentList.getD j 1) : ℕ) : ℚ) / 1024))) *
        (1 - (((min (ksTentList.getD i 1) (ksTentList.getD j 1) : ℕ) : ℚ) / 1024) /
          (3 * (((max (ksTentList.getD i 1) (ksTentList.getD j 1) : ℕ) : ℚ) / 1024)))) =
      (K1_sq_num : ℚ) / (K1_sq_den : ℚ) := by
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [ksTentList, lamsIntList, K1_sq_num, K1_sq_den]

theorem cert_gap_lin : 131 * D12 + 100 * mu_hi_num < 100 * E_lo_num := by decide +kernel

theorem cert_gap_sq :
    3100 * (N_hi_num * D12 - mu_lo_num * mu_lo_num) <
      (100 * E_lo_num - 131 * D12 - 100 * mu_hi_num) ^ 2 := by
  decide +kernel




lemma cosh_le_seg (a b x : ℝ) (ha : a ≤ x) (hx : x ≤ b) (hab : a < b) :
    Real.cosh x ≤ ((b - x) / (b - a)) * Real.cosh a + ((x - a) / (b - a)) * Real.cosh b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h1 : 0 ≤ (b - x) / (b - a) := by positivity
  have h2 : 0 ≤ (x - a) / (b - a) := by positivity
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
  have hx_eq : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul]; field_simp; ring
  have hconv : ConvexOn ℝ Set.univ Real.cosh := by
    have hsum_fn : Real.cosh = fun t => (1 / 2 : ℝ) • (Real.exp t + Real.exp (-t)) := by
      ext t; simp [Real.cosh_eq, div_eq_mul_inv, mul_comm]
    rw [hsum_fn]
    refine (convexOn_exp.add (convexOn_exp.comp_linearMap (-LinearMap.id))).smul (by norm_num)
  have hc := hconv.2 (Set.mem_univ a) (Set.mem_univ b) h1 h2 hsum
  rw [hx_eq, smul_eq_mul, smul_eq_mul] at hc
  exact hc

lemma integral_cosh_alpha (a : ℝ) (ha : a ≠ 0) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.cosh (a * t) = 2 * Real.sinh (a / 2) / a := by
  have hd : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun t => Real.sinh (a * t) / a) (Real.cosh (a * x)) x := fun x _ => by
    have h0 : HasDerivAt (fun t => a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
    exact (((Real.hasDerivAt_sinh (a * x)).comp x h0).div_const a).congr_deriv
      (by field_simp)
  have hcont : Continuous (fun t => Real.cosh (a * t)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hneg : a * (-1 / 2 : ℝ) = -(a / 2) := by ring
  have hpos : a * (1 / 2 : ℝ) = a / 2 := by ring
  rw [hpos, hneg, Real.sinh_neg]
  ring

lemma integral_cosh_sq_alpha (a : ℝ) (ha : a ≠ 0) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.cosh (a * t) ^ 2 = 1 / 2 + Real.sinh a / (2 * a) := by
  have heq : (fun t => Real.cosh (a * t) ^ 2) = fun t => (1 + Real.cosh (2 * a * t)) / 2 := by
    ext t
    have h := Real.cosh_two_mul (a * t)
    have h2 : 2 * (a * t) = 2 * a * t := by ring
    rw [h2] at h
    have hsq := Real.cosh_sq (a * t)
    linarith
  rw [heq]
  have hd : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun t => t / 2 + Real.sinh (2 * a * t) / (4 * a))
        ((1 + Real.cosh (2 * a * x)) / 2) x := fun x _ => by
    have h0 : HasDerivAt (fun t => 2 * a * t) (2 * a) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * a)
    have h1 := ((Real.hasDerivAt_sinh (2 * a * x)).comp x h0).div_const (4 * a)
    have h2 := (hasDerivAt_id x).div_const (2 : ℝ)
    exact (h2.add h1).congr_deriv (by field_simp; ring)
  have hcont : Continuous (fun t => (1 + Real.cosh (2 * a * t)) / 2) :=
    (continuous_const.add (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hneg : 2 * a * (-1 / 2 : ℝ) = -a := by ring
  have hpos : 2 * a * (1 / 2 : ℝ) = a := by ring
  rw [hpos, hneg, Real.sinh_neg]
  ring

lemma integral_tent_cosh_alpha {b a : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) (ha : a ≠ 0) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      ((1 / (2 * b)) * max 0 (1 - |t| / (2 * b))) * Real.cosh (a * t) =
      (Real.cosh (2 * a * b) - 1) / (2 * a ^ 2 * b ^ 2) := by
  have hb2 : 2 * b ≤ 1 / 2 := by linarith
  have hn2b : -1 / 2 ≤ -(2 * b) := by linarith
  let f : ℝ → ℝ := fun t => ((1 / (2 * b)) * max 0 (1 - |t| / (2 * b))) * Real.cosh (a * t)
  have hf_cont : Continuous f :=
    (continuous_const.mul (continuous_const.max (continuous_const.sub (continuous_abs.div_const _)))).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
  have hf_ii : ∀ u v, IntervalIntegrable f MeasureTheory.volume u v :=
    fun u v => hf_cont.intervalIntegrable u v
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hf_ii (-1/2) (-(2*b))) (hf_ii (-(2*b)) (1/2))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hf_ii (-(2*b)) 0) (hf_ii 0 (1/2))
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals (hf_ii 0 (2*b)) (hf_ii (2*b) (1/2))
  have hzero1 : ∫ t in (-1 / 2 : ℝ)..(-(2 * b)), f t = 0 := by
    rw [← intervalIntegral.integral_zero (μ := MeasureTheory.volume) (a := (-1 / 2 : ℝ)) (b := -(2 * b))]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hn2b] at ht
    have hle : 1 - |t| / (2 * b) ≤ 0 := by
      have : 2 * b ≤ -t := by linarith [ht.2]
      have : 2 * b ≤ |t| := this.trans (neg_le_abs t)
      have : 1 ≤ |t| / (2 * b) := (one_le_div (by positivity)).2 this
      linarith
    simp [f, max_eq_left hle]
  have hzero2 : ∫ t in (2 * b)..(1 / 2 : ℝ), f t = 0 := by
    rw [← intervalIntegral.integral_zero (μ := MeasureTheory.volume) (a := (2 * b : ℝ)) (b := 1 / 2)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb2] at ht
    have hle : 1 - |t| / (2 * b) ≤ 0 := by
      have : 2 * b ≤ t := ht.1
      have : 2 * b ≤ |t| := this.trans (le_abs_self t)
      have : 1 ≤ |t| / (2 * b) := (one_le_div (by positivity)).2 this
      linarith
    simp [f, max_eq_left hle]
  have hright : ∫ t in (0 : ℝ)..(2 * b), f t =
      (Real.cosh (2 * a * b) - 1) / (4 * a ^ 2 * b ^ 2) := by
    have hcongr : ∫ t in (0 : ℝ)..(2 * b), f t =
        ∫ t in (0 : ℝ)..(2 * b), (1 / (2 * b) - t / (4 * b ^ 2)) * Real.cosh (a * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by positivity)] at ht
      have ht0 : 0 ≤ t := ht.1
      have htb : t ≤ 2 * b := ht.2
      have h1 : 0 ≤ 1 - t / (2 * b) := by
        have : t / (2 * b) ≤ 1 := (div_le_one (by positivity)).2 htb
        linarith
      dsimp [f]
      rw [abs_of_nonneg ht0, max_eq_right h1]
      field_simp; ring
    rw [hcongr]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * b),
        HasDerivAt (fun t => (1 / (2 * b) - t / (4 * b ^ 2)) * (Real.sinh (a * t) / a) +
          Real.cosh (a * t) / (4 * a ^ 2 * b ^ 2))
          ((1 / (2 * b) - x / (4 * b ^ 2)) * Real.cosh (a * x)) x := fun x _ => by
      have hL : HasDerivAt (fun t => 1 / (2 * b) - t / (4 * b ^ 2)) (-(1 / (4 * b ^ 2))) x := by
        exact ((hasDerivAt_const x (1 / (2 * b))).sub ((hasDerivAt_id x).div_const (4 * b ^ 2))).congr_deriv
          (by ring)
      have h0 : HasDerivAt (fun t => a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
      have hR : HasDerivAt (fun t => Real.sinh (a * t) / a) (Real.cosh (a * x)) x :=
        (((Real.hasDerivAt_sinh (a * x)).comp x h0).div_const a).congr_deriv (by field_simp)
      have hC : HasDerivAt (fun t => Real.cosh (a * t) / (4 * a ^ 2 * b ^ 2))
          (Real.sinh (a * x) / (4 * a * b ^ 2)) x :=
        (((Real.hasDerivAt_cosh (a * x)).comp x h0).div_const (4 * a ^ 2 * b ^ 2)).congr_deriv
          (by field_simp)
      exact ((hL.mul hR).add hC).congr_deriv (by field_simp; ring)
    have hcont2 : Continuous (fun t => (1 / (2 * b) - t / (4 * b ^ 2)) * Real.cosh (a * t)) :=
      (continuous_const.sub (continuous_id.div_const _)).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont2.intervalIntegrable _ _)]
    have hsub : 1 / (2 * b) - 2 * b / (4 * b ^ 2) = 0 := by field_simp; ring
    rw [mul_zero, zero_div, Real.sinh_zero, Real.cosh_zero]
    have hmul : a * (2 * b) = 2 * a * b := by ring
    rw [hmul, hsub, zero_mul, zero_add]
    field_simp; ring
  have hleft : ∫ t in (-(2 * b))..(0 : ℝ), f t = ∫ t in (0 : ℝ)..(2 * b), f t := by
    have hcn := intervalIntegral.integral_comp_neg f (a := -(2 * b)) (b := (0 : ℝ))
    simp only [neg_neg, neg_zero] at hcn
    have hfe : (fun t => f (-t)) = f := by
      ext t; simp only [f, abs_neg, mul_neg, Real.cosh_neg]
    rw [hfe] at hcn
    exact hcn
  change ∫ t in (-1 / 2 : ℝ)..(1 / 2), f t = (Real.cosh (2 * a * b) - 1) / (2 * a ^ 2 * b ^ 2)
  rw [← hsplit1, hzero1, zero_add, ← hsplit2, hleft, ← hsplit3, hzero2, add_zero, hright]
  ring



lemma tent_affine_on_grid (k : ℕ) (hk : 1 ≤ k) (m : ℤ) (j : ℤ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let x0 : ℝ := ((j : ℝ) - (m : ℝ)) / 1024
    let x1 : ℝ := (((j + 1 : ℤ) : ℝ) - (m : ℝ)) / 1024
    let b : ℝ := (k : ℝ) / 1024
    (1 / (2 * b)) * max 0 (1 - |((1 - t) * x0 + t * x1)| / (2 * b)) =
      (1 - t) * ((1 / (2 * b)) * max 0 (1 - |x0| / (2 * b))) +
        t * ((1 / (2 * b)) * max 0 (1 - |x1| / (2 * b))) := by
  intro x0 x1 b
  have hb : 0 < b := by dsimp [b]; positivity
  have hpos_x : (1 - t) * x0 + t * x1 = ((j - m : ℤ) : ℝ) / 1024 + t / 1024 := by
    dsimp [x0, x1]; push_cast; ring
  have hx0_eq : x0 = ((j - m : ℤ) : ℝ) / 1024 := by dsimp [x0]; push_cast; ring
  have hx1_eq : x1 = (((j - m : ℤ) : ℝ) + 1) / 1024 := by dsimp [x1]; push_cast; ring
  set d : ℤ := j - m
  rcases le_or_gt (2 * (k : ℤ)) d with h | h
  · have hdR : (2 * k : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hx0_nn : 0 ≤ x0 := by rw [hx0_eq]; linarith
    have hx1_nn : 0 ≤ x1 := by rw [hx1_eq]; linarith
    have hxt_nn : 0 ≤ (1 - t) * x0 + t * x1 := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hx0_nn) (mul_nonneg ht0 hx1_nn)
    have ha0 : 2 * b ≤ |x0| := by rw [abs_of_nonneg hx0_nn, hx0_eq]; dsimp [b]; linarith
    have ha1 : 2 * b ≤ |x1| := by rw [abs_of_nonneg hx1_nn, hx1_eq]; dsimp [b]; linarith
    have hat : 2 * b ≤ |((1 - t) * x0 + t * x1)| := by rw [abs_of_nonneg hxt_nn, hpos_x]; dsimp [b]; linarith
    have hle : ∀ y, 2 * b ≤ |y| → max 0 (1 - |y| / (2 * b)) = 0 := fun y hy =>
      max_eq_left (by have := (one_le_div (by positivity)).2 hy; linarith)
    rw [hle _ hat, hle _ ha0, hle _ ha1]; ring
  · rcases le_or_gt 0 d with h0 | h0
    · have hd0 : (0 : ℝ) ≤ d := by exact_mod_cast h0
      have hd1 : (d : ℝ) + 1 ≤ 2 * k := by exact_mod_cast (by omega : d + 1 ≤ 2 * (k : ℤ))
      have ha0 : |x0| = x0 := abs_of_nonneg (by rw [hx0_eq]; positivity)
      have ha1 : |x1| = x1 := abs_of_nonneg (by rw [hx1_eq]; positivity)
      have hat : |((1 - t) * x0 + t * x1)| = (1 - t) * x0 + t * x1 :=
        abs_of_nonneg (by rw [hpos_x]; positivity)
      have hm0 : 0 ≤ 1 - x0 / (2 * b) := by
        rw [sub_nonneg, div_le_one (by positivity), hx0_eq]; dsimp [b]; linarith
      have hm1 : 0 ≤ 1 - x1 / (2 * b) := by
        rw [sub_nonneg, div_le_one (by positivity), hx1_eq]; dsimp [b]; linarith
      have hmt : 0 ≤ 1 - ((1 - t) * x0 + t * x1) / (2 * b) := by
        have hlin : 1 - ((1 - t) * x0 + t * x1) / (2 * b) =
            (1 - t) * (1 - x0 / (2 * b)) + t * (1 - x1 / (2 * b)) := by ring
        rw [hlin]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hm0) (mul_nonneg ht0 hm1)
      rw [hat, ha0, ha1, max_eq_right hmt, max_eq_right hm0, max_eq_right hm1]; ring
    · rcases le_or_gt (-2 * (k : ℤ)) d with h2 | h2
      · have hd0 : (d : ℝ) ≤ 0 := by exact_mod_cast h0.le
        have hd1 : (d : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : d + 1 ≤ 0)
        have hdk0 : -(2 * (k : ℝ)) ≤ d := by exact_mod_cast h2
        have hdk1 : -(2 * (k : ℝ)) ≤ d + 1 := by exact_mod_cast (by omega : -2 * (k : ℤ) ≤ d + 1)
        have hx0_neg : x0 ≤ 0 := by rw [hx0_eq]; linarith
        have hx1_neg : x1 ≤ 0 := by rw [hx1_eq]; linarith
        have ha0 : |x0| = -x0 := abs_of_nonpos hx0_neg
        have ha1 : |x1| = -x1 := abs_of_nonpos hx1_neg
        have hat : |((1 - t) * x0 + t * x1)| = -((1 - t) * x0 + t * x1) :=
          abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hx0_neg)
            (mul_nonpos_of_nonneg_of_nonpos ht0 hx1_neg))
        have hm0 : 0 ≤ 1 - (-x0) / (2 * b) := by
          rw [sub_nonneg, div_le_one (by positivity), hx0_eq]; dsimp [b]; linarith
        have hm1 : 0 ≤ 1 - (-x1) / (2 * b) := by
          rw [sub_nonneg, div_le_one (by positivity), hx1_eq]; dsimp [b]; linarith
        have hmt : 0 ≤ 1 - (-((1 - t) * x0 + t * x1)) / (2 * b) := by
          have hlin : 1 - (-((1 - t) * x0 + t * x1)) / (2 * b) =
              (1 - t) * (1 - (-x0) / (2 * b)) + t * (1 - (-x1) / (2 * b)) := by ring
          rw [hlin]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hm0) (mul_nonneg ht0 hm1)
        rw [hat, ha0, ha1, max_eq_right hmt, max_eq_right hm0, max_eq_right hm1]; ring
      · have hdk0 : (d : ℝ) ≤ -(2 * (k : ℝ)) := by exact_mod_cast (by omega : d ≤ -2 * (k : ℤ))
        have hdk1 : (d : ℝ) + 1 ≤ -(2 * (k : ℝ)) := by exact_mod_cast (by omega : d + 1 ≤ -2 * (k : ℤ))
        have hx0_le : x0 ≤ -(2 * b) := by rw [hx0_eq]; dsimp [b]; linarith
        have hx1_le : x1 ≤ -(2 * b) := by rw [hx1_eq]; dsimp [b]; linarith
        have hxt_le : (1 - t) * x0 + t * x1 ≤ -(2 * b) := by nlinarith
        have ha0 : 2 * b ≤ |x0| := (by linarith : 2 * b ≤ -x0).trans (neg_le_abs _)
        have ha1 : 2 * b ≤ |x1| := (by linarith : 2 * b ≤ -x1).trans (neg_le_abs _)
        have hat : 2 * b ≤ |((1 - t) * x0 + t * x1)| :=
          (by linarith : 2 * b ≤ -((1 - t) * x0 + t * x1)).trans (neg_le_abs _)
        have hle : ∀ y, 2 * b ≤ |y| → max 0 (1 - |y| / (2 * b)) = 0 := fun y hy =>
          max_eq_left (by have := (one_le_div (by positivity)).2 hy; linarith)
        rw [hle _ hat, hle _ ha0, hle _ ha1]; ring


lemma exp_bracket_of_taylor {x lo hi : ℝ} (hx : |x| ≤ 1)
    (hlo : lo ≤ ∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ) - |x| ^ 10 * (11 / ((Nat.factorial 10 * 10 : ℕ) : ℝ)))
    (hhi : ∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ) + |x| ^ 10 * (11 / ((Nat.factorial 10 * 10 : ℕ) : ℝ)) ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi := by
  have hb := Real.exp_bound hx (n := 10) (by norm_num)
  have hcast : ((Nat.succ 10 : ℕ) : ℝ) / ((Nat.factorial 10 : ℝ) * ((10 : ℕ) : ℝ)) =
      11 / ((Nat.factorial 10 * 10 : ℕ) : ℝ) := by
    push_cast; norm_num
  rw [hcast] at hb
  have ha := abs_le.mp hb
  exact ⟨by linarith, by linarith⟩

lemma checkMulHi_sound (r D_r D_l : ℕ) (hDr : 0 < (D_r : ℝ)) (hDl : 0 < (D_l : ℝ))
    (val : ℝ) (hval : val ≤ (r : ℝ) / D_r) (hval0 : 0 ≤ val) :
    ∀ (l : List ℕ) (j : ℕ) (f0 : ℝ), j < l.length →
      0 ≤ f0 → f0 ≤ (l.getD 0 0 : ℝ) / D_l →
      checkMulHi r D_r l = true →
      f0 * val ^ j ≤ (l.getD j 0 : ℝ) / D_l
  | [], _, _, hj, _, _, _ => by simp at hj
  | _ :: [], 0, f0, _, _, hf0, _ => by simpa [pow_zero, mul_one] using hf0
  | _ :: [], j + 1, _, hj, _, _, _ => by simp at hj
  | _ :: _ :: _, 0, f0, _, _, hf0, _ => by simpa [pow_zero, mul_one] using hf0
  | a :: b :: rest, j + 1, f0, hj, hf0_nonneg, hf0, hchk => by
    simp only [checkMulHi, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hab : (a : ℝ) * (r : ℝ) ≤ (b : ℝ) * (D_r : ℝ) := by exact_mod_cast hchk.1
    have hstep : f0 * val ≤ (b : ℝ) / D_l := by
      have h1 : f0 * val ≤ ((a : ℝ) / D_l) * ((r : ℝ) / D_r) :=
        mul_le_mul hf0 hval hval0 (by positivity)
      have h2 : ((a : ℝ) / D_l) * ((r : ℝ) / D_r) ≤ (b : ℝ) / D_l := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hDl hDr) hDl]
        nlinarith
      exact h1.trans h2
    have hj' : j < (b :: rest).length := by simpa using Nat.lt_of_succ_lt_succ hj
    have hrec := checkMulHi_sound r D_r D_l hDr hDl val hval hval0 (b :: rest) j (f0 * val) hj'
      (mul_nonneg hf0_nonneg hval0) (by simpa using hstep) hchk.2
    simpa [pow_succ', mul_assoc] using hrec

lemma checkMulLo_sound (r D_r D_l : ℕ) (hDr : 0 < (D_r : ℝ)) (hDl : 0 < (D_l : ℝ))
    (val : ℝ) (hval : (r : ℝ) / D_r ≤ val) :
    ∀ (l : List ℕ) (j : ℕ) (f0 : ℝ), j < l.length →
      (l.getD 0 0 : ℝ) / D_l ≤ f0 →
      checkMulLo r D_r l = true →
      (l.getD j 0 : ℝ) / D_l ≤ f0 * val ^ j
  | [], _, _, hj, _, _ => by simp at hj
  | _ :: [], 0, f0, _, hf0, _ => by simpa [pow_zero, mul_one] using hf0
  | _ :: [], j + 1, _, hj, _, _ => by simp at hj
  | _ :: _ :: _, 0, f0, _, hf0, _ => by simpa [pow_zero, mul_one] using hf0
  | a :: b :: rest, j + 1, f0, hj, hf0, hchk => by
    simp only [checkMulLo, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hab : (b : ℝ) * (D_r : ℝ) ≤ (a : ℝ) * (r : ℝ) := by exact_mod_cast hchk.1
    have hval0 : 0 ≤ (r : ℝ) / D_r := by positivity
    have ha0 : 0 ≤ (a : ℝ) / D_l := by positivity
    have hstep : (b : ℝ) / D_l ≤ f0 * val := by
      have h1 : (b : ℝ) / D_l ≤ ((a : ℝ) / D_l) * ((r : ℝ) / D_r) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hDl (mul_pos hDl hDr)]
        nlinarith
      have h2 : ((a : ℝ) / D_l) * ((r : ℝ) / D_r) ≤ f0 * val :=
        mul_le_mul hf0 hval hval0 (ha0.trans hf0)
      exact h1.trans h2
    have hj' : j < (b :: rest).length := by simpa using Nat.lt_of_succ_lt_succ hj
    have hrec := checkMulLo_sound r D_r D_l hDr hDl val hval (b :: rest) j (f0 * val) hj'
      (by simpa using hstep) hchk.2
    simpa [pow_succ', mul_assoc] using hrec

lemma checkSqHi_sound (D : ℕ) (hD : 0 < (D : ℝ)) :
    ∀ (l : List ℕ) (k : ℕ) (f0 : ℝ), k < l.length →
      0 ≤ f0 → f0 ≤ (l.getD 0 0 : ℝ) / D →
      checkSqHi D l = true →
      f0 ^ (2 ^ k) ≤ (l.getD k 0 : ℝ) / D
  | [], _, _, hk, _, _, _ => by simp at hk
  | _ :: [], 0, f0, _, _, hf0, _ => by simpa [pow_zero, pow_one] using hf0
  | _ :: [], k + 1, _, hk, _, _, _ => by simp at hk
  | _ :: _ :: _, 0, f0, _, _, hf0, _ => by simpa [pow_zero, pow_one] using hf0
  | a :: b :: rest, k + 1, f0, hk, hf0_nonneg, hf0, hchk => by
    simp only [checkSqHi, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hab : (a : ℝ) * (a : ℝ) ≤ (b : ℝ) * (D : ℝ) := by exact_mod_cast hchk.1
    have hstep : f0 ^ 2 ≤ (b : ℝ) / D := by
      have h1 : f0 ^ 2 ≤ ((a : ℝ) / D) ^ 2 := pow_le_pow_left₀ hf0_nonneg hf0 2
      have h2 : ((a : ℝ) / D) ^ 2 ≤ (b : ℝ) / D := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hD) hD]
        nlinarith
      exact h1.trans h2
    have hk' : k < (b :: rest).length := by simpa using Nat.lt_of_succ_lt_succ hk
    have hrec := checkSqHi_sound D hD (b :: rest) k (f0 ^ 2) hk' (sq_nonneg _)
      (by simpa using hstep) hchk.2
    have hpow : f0 ^ (2 ^ (k + 1)) = (f0 ^ 2) ^ (2 ^ k) := by
      rw [pow_succ', pow_mul]
    simpa [hpow] using hrec

lemma checkSqLo_sound (D : ℕ) (hD : 0 < (D : ℝ)) :
    ∀ (l : List ℕ) (k : ℕ) (f0 : ℝ), k < l.length →
      (l.getD 0 0 : ℝ) / D ≤ f0 →
      checkSqLo D l = true →
      (l.getD k 0 : ℝ) / D ≤ f0 ^ (2 ^ k)
  | [], _, _, hk, _, _ => by simp at hk
  | _ :: [], 0, f0, _, hf0, _ => by simpa [pow_zero, pow_one] using hf0
  | _ :: [], k + 1, _, hk, _, _ => by simp at hk
  | _ :: _ :: _, 0, f0, _, hf0, _ => by simpa [pow_zero, pow_one] using hf0
  | a :: b :: rest, k + 1, f0, hk, hf0, hchk => by
    simp only [checkSqLo, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hab : (b : ℝ) * (D : ℝ) ≤ (a : ℝ) * (a : ℝ) := by exact_mod_cast hchk.1
    have ha0 : 0 ≤ (a : ℝ) / D := by positivity
    have hstep : (b : ℝ) / D ≤ f0 ^ 2 := by
      have h1 : (b : ℝ) / D ≤ ((a : ℝ) / D) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hD (sq_pos_of_pos hD)]
        nlinarith
      have h2 : ((a : ℝ) / D) ^ 2 ≤ f0 ^ 2 := pow_le_pow_left₀ ha0 hf0 2
      exact h1.trans h2
    have hk' : k < (b :: rest).length := by simpa using Nat.lt_of_succ_lt_succ hk
    have hrec := checkSqLo_sound D hD (b :: rest) k (f0 ^ 2) hk'
      (by simpa using hstep) hchk.2
    have hpow : f0 ^ (2 ^ (k + 1)) = (f0 ^ 2) ^ (2 ^ k) := by
      rw [pow_succ', pow_mul]
    simpa [hpow] using hrec


lemma schur_2x2 {Q11 Q12 Q22 c X Y L : ℝ}
    (hΔ : 0 < Q11 * Q22 - Q12 ^ 2)
    (hden : 0 < Q11 - c * (Q11 * Q22 - Q12 ^ 2))
    (hB : ∀ β₁ β₂ : ℝ, 2 * β₁ * X + 2 * β₂ * Y - (β₁ ^ 2 * Q11 + 2 * β₁ * β₂ * Q12 + β₂ ^ 2 * Q22) ≤ L) :
    ((1 - c * Q22) / (Q11 - c * (Q11 * Q22 - Q12 ^ 2))) * X ^ 2 ≤ L - c * Y ^ 2 := by
  set Δ := Q11 * Q22 - Q12 ^ 2
  set A := Q11 - c * Δ
  have h1 := hB ((Q22 * X - Q12 * Y) / Δ) ((Q11 * Y - Q12 * X) / Δ)
  have hquad :
      (2 * ((Q22 * X - Q12 * Y) / Δ) * X + 2 * ((Q11 * Y - Q12 * X) / Δ) * Y -
        (((Q22 * X - Q12 * Y) / Δ) ^ 2 * Q11 +
          2 * ((Q22 * X - Q12 * Y) / Δ) * ((Q11 * Y - Q12 * X) / Δ) * Q12 +
          ((Q11 * Y - Q12 * X) / Δ) ^ 2 * Q22)) - c * Y ^ 2 -
        ((1 - c * Q22) / A) * X ^ 2 =
      (A * Y - Q12 * X) ^ 2 / (A * Δ) := by
    have hΔ0 : Δ ≠ 0 := hΔ.ne'
    have hA0 : A ≠ 0 := hden.ne'
    have hQ : Q11 = A + c * Δ := by dsimp [A]; ring
    have hD : Q11 * Q22 - Q12 ^ 2 = Δ := rfl
    field_simp [hΔ0, hA0]
    linear_combination (Y ^ 2 * Δ + X ^ 2 * Q22) * hD + (-X ^ 2 * c * Δ - Y ^ 2 * Δ) * hQ
  have hnn : 0 ≤ (A * Y - Q12 * X) ^ 2 / (A * Δ) := div_nonneg (sq_nonneg _) (mul_pos hden hΔ).le
  linarith

-- Downward induction lemma: if a list V of length 514 has V[512]=V[513]=0,
-- matches V_true at 512, 513, and satisfies V[j] - 2*V[j+1] + V[j+2] = V_true(j) - 2*V_true(j+1) + V_true(j+2)
-- for all j < 512, then V[j] = V_true(j) for all j ≤ 513!
lemma d2_backward_eq (V : ℕ → ℤ) (Vt : ℕ → ℤ)
    (h512 : V 512 = Vt 512) (h513 : V 513 = Vt 513)
    (hd2 : ∀ j < 512, V j - 2 * V (j + 1) + V (j + 2) = Vt j - 2 * Vt (j + 1) + Vt (j + 2)) :
    ∀ j ≤ 513, V j = Vt j := by
  have hstrong : ∀ k, k ≤ 513 → V (513 - k) = Vt (513 - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      match k with
      | 0 => exact h513
      | 1 => exact h512
      | k + 2 =>
        have hj : 513 - (k + 2) < 512 := by omega
        have h1 : V (513 - (k + 1)) = Vt (513 - (k + 1)) := ih (k + 1) (by omega) (by omega)
        have h2 : V (513 - k) = Vt (513 - k) := ih k (by omega) (by omega)
        have hd := hd2 (513 - (k + 2)) hj
        have hs1 : 513 - (k + 2) + 1 = 513 - (k + 1) := by omega
        have hs2 : 513 - (k + 2) + 2 = 513 - k := by omega
        rw [hs1, hs2, h1, h2] at hd
        linarith
  intro j hj
  simpa [show 513 - (513 - j) = j by omega] using hstrong (513 - j) (by omega)

-- Part E5: Analytic Lemmas (eq2_bound_psi, corr_cosh_le, two_witness_bessel_symm)
-- Appended after lines 1..1414 of c1a_131_base.lean during modular testing.

lemma eq2_bound_psi {h K : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2)
    (hh_int : Integrable h) (hh_one : ∫ x, h x = 1)
    (hK_int : Integrable K) (hK_sq : Integrable (fun t => K t ^ 2))
    {μ : ℝ} (hK_mu : ∫ t, K t = μ) (hK_supp : ∀ t, 1 / 2 < |t| → K t = 0)
    (hint : Integrable (fun t => corr h t * K t)) :
    ∫ t, corr h t * K t ≤ μ + Real.sqrt (((∫ t, conv h t ^ 2) - 1) * ((∫ t, K t ^ 2) - μ ^ 2)) := by
  let S := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let ind : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  let u : ℝ → ℝ := fun t => corr h t - ind t
  let v : ℝ → ℝ := fun t => K t - μ * ind t
  have hind_int : Integrable ind :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hind_val : ∫ t, ind t = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
    norm_num
  have hind_sq : (fun t => ind t ^ 2) = ind := by
    ext t; by_cases ht : t ∈ S <;> simp [ind, ht]
  have hcorr_ind : ∀ t, corr h t * ind t = corr h t := by
    intro t
    by_cases ht : t ∈ S
    · simp [ind, ht]
    · have hlt : 1 / 2 < |t| := by
        simp only [S, Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1; exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      simp [ind, ht, corr_eq_zero_of_lt hh_supp hlt]
  have hK_ind : ∀ t, K t * ind t = K t := by
    intro t
    by_cases ht : t ∈ S
    · simp [ind, ht]
    · have hlt : 1 / 2 < |t| := by
        simp only [S, Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1; exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      simp [ind, ht, hK_supp t hlt]
  have hu_int : Integrable u := (corr_integrable hh_meas hh0 hh_supp hh_l2).sub hind_int
  have hv_int : Integrable v := hK_int.sub (hind_int.const_mul μ)
  have hu_sq_eq : (fun t => u t ^ 2) = fun t => corr h t ^ 2 - 2 * corr h t + ind t := by
    ext t
    have hc := hcorr_ind t
    have hi : ind t ^ 2 = ind t := congrFun hind_sq t
    dsimp [u]
    linear_combination -2 * hc + hi
  have hv_sq_eq : (fun t => v t ^ 2) = fun t => K t ^ 2 - 2 * μ * K t + μ ^ 2 * ind t := by
    ext t
    have hk := hK_ind t
    have hi : ind t ^ 2 = ind t := congrFun hind_sq t
    dsimp [v]
    linear_combination -2 * μ * hk + μ ^ 2 * hi
  have hu_sq_int : Integrable (fun t => u t ^ 2) := by
    rw [hu_sq_eq]
    exact ((corr_sq_integrable hh_meas hh0 hh_supp hh_l2).sub
      ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul 2)).add hind_int
  have hv_sq_int : Integrable (fun t => v t ^ 2) := by
    rw [hv_sq_eq]
    exact (hK_sq.sub (hK_int.const_mul (2 * μ))).add (hind_int.const_mul (μ ^ 2))
  have huv_eq : (fun t => u t * v t) = fun t => corr h t * K t - μ * corr h t - K t + μ * ind t := by
    ext t
    have hc := hcorr_ind t
    have hk := hK_ind t
    have hi : ind t ^ 2 = ind t := congrFun hind_sq t
    dsimp [u, v]
    linear_combination -μ * hc - hk + μ * hi
  have huv_int : Integrable (fun t => u t * v t) := by
    rw [huv_eq]
    exact ((hint.sub ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul μ)).sub hK_int).add
      (hind_int.const_mul μ)
  have hu_sq_val : ∫ t, u t ^ 2 = (∫ t, conv h t ^ 2) - 1 := by
    have hsub : Integrable (fun t => corr h t ^ 2 - 2 * corr h t) :=
      (corr_sq_integrable hh_meas hh0 hh_supp hh_l2).sub
        ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul 2)
    rw [hu_sq_eq, integral_add hsub hind_int,
      integral_sub (corr_sq_integrable hh_meas hh0 hh_supp hh_l2)
        ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul 2),
      integral_const_mul, integral_corr hh_meas hh0 hh_supp hh_l2 hh_int hh_one,
      hind_val, integral_corr_sq_eq_conv_sq hh_meas hh0 hh_supp hh_l2]
    ring
  have hv_sq_val : ∫ t, v t ^ 2 = (∫ t, K t ^ 2) - μ ^ 2 := by
    have hsub : Integrable (fun t => K t ^ 2 - 2 * μ * K t) :=
      hK_sq.sub (hK_int.const_mul (2 * μ))
    rw [hv_sq_eq, integral_add hsub (hind_int.const_mul (μ ^ 2)),
      integral_sub hK_sq (hK_int.const_mul (2 * μ)),
      integral_const_mul, integral_const_mul, hK_mu, hind_val]
    ring
  have huv_val : ∫ t, u t * v t = (∫ t, corr h t * K t) - μ := by
    have hsub1 : Integrable (fun t => corr h t * K t - μ * corr h t) :=
      hint.sub ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul μ)
    have hsub2 : Integrable (fun t => corr h t * K t - μ * corr h t - K t) := hsub1.sub hK_int
    rw [huv_eq, integral_add hsub2 (hind_int.const_mul μ), integral_sub hsub1 hK_int,
      integral_sub hint ((corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul μ),
      integral_const_mul, integral_const_mul, integral_corr hh_meas hh0 hh_supp hh_l2 hh_int hh_one,
      hK_mu, hind_val]
    ring
  have hcs := integral_mul_le_sqrt_mul_sqrt hu_sq_int hv_sq_int huv_int
  rw [huv_val, hu_sq_val, hv_sq_val] at hcs
  linarith

-- Part E6: corr_cosh_le and two_witness_bessel_symm

lemma cosh_le_cosh_of_abs_le {u v : ℝ} (h : |u| ≤ v) : Real.cosh u ≤ Real.cosh v := by
  have h1 : Real.cosh u = Real.cosh |u| := (Real.cosh_abs u).symm
  rw [h1, Real.cosh_eq, Real.cosh_eq]
  have h0 : 0 ≤ |u| := abs_nonneg u
  have hv0 : 0 ≤ v := h0.trans h
  have he1 : Real.exp |u| ≤ Real.exp v := Real.exp_le_exp.mpr h
  have hmul : Real.exp (-v) * Real.exp (-|u|) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hinv1 : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hinv2 : Real.exp |u| * Real.exp (-|u|) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos : 0 ≤ (Real.exp v - Real.exp |u|) * (1 - Real.exp (-v) * Real.exp (-|u|)) :=
    mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hmul)
  have hid : (Real.exp v + Real.exp (-v)) - (Real.exp |u| + Real.exp (-|u|)) =
      (Real.exp v - Real.exp |u|) * (1 - Real.exp (-v) * Real.exp (-|u|)) := by
    linear_combination Real.exp (-|u|) * hinv1 - Real.exp (-v) * hinv2
  have hdiff : Real.exp |u| + Real.exp (-|u|) ≤ Real.exp v + Real.exp (-v) := by
    linarith [hid, hpos]
  linarith

lemma corr_cosh_le {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) (hh_int : Integrable h) :
    ∫ t, corr h t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t ≤
      (∫ x, h x * Real.cosh (16 * x)) ^ 2 := by
  have hind_eq : (fun t => corr h t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2))
      (fun s => Real.cosh (16 * s)) t) = fun t => corr h t * Real.cosh (16 * t) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht]
    · have hlt : 1 / 2 < |t| := by
        simp only [Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1; exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      rw [Set.indicator_of_notMem ht, corr_eq_zero_of_lt hh_supp hlt, mul_zero, zero_mul]
  rw [hind_eq]
  have hF_meas : Measurable (Function.uncurry fun t x => h (x + t) * h x * Real.cosh (16 * t)) :=
    (((hh_meas.comp (measurable_snd.add measurable_fst)).mul (hh_meas.comp measurable_snd)).mul
      (Real.continuous_cosh.measurable.comp ((measurable_const_mul 16).comp measurable_fst)))
  have hF_int : Integrable (Function.uncurry fun t x => h (x + t) * h x * Real.cosh (16 * t))
      (volume.prod volume) := by
    refine (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun t => ?_), ?_⟩
    · simp only [Function.uncurry_apply_pair]
      by_cases ht : |t| ≤ 1 / 2
      · exact (corr_integrable_mul hh_l2 t).mul_const _
      · push Not at ht
        have hz : (fun x => h (x + t) * h x * Real.cosh (16 * t)) = 0 := by
          ext x
          by_cases hx : 1 / 4 < |x|
          · simp [hh_supp x hx]
          · push Not at hx
            have hxt : 1 / 4 < |x + t| := by
              have htri : |t| ≤ |x + t| + |x| := by
                have := abs_add_le (x + t) (-x)
                simpa [abs_neg] using this
              linarith
            simp [hh_supp (x + t) hxt]
        rw [hz]; exact integrable_zero _ _ _
    · simp only [Function.uncurry_apply_pair]
      have hdom : Integrable (fun t => Real.cosh 8 * corr h t) :=
        (corr_integrable hh_meas hh0 hh_supp hh_l2).const_mul _
      have hmeas_norm : AEStronglyMeasurable
          (fun t => ∫ x, ‖h (x + t) * h x * Real.cosh (16 * t)‖) volume :=
        (hF_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      refine hdom.mono hmeas_norm ?_
      refine ae_of_all _ (fun t => ?_)
      have hnn : 0 ≤ ∫ x, ‖h (x + t) * h x * Real.cosh (16 * t)‖ :=
        integral_nonneg (fun _ => norm_nonneg _)
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos 8).le (corr_nonneg hh0 t))]
      by_cases ht : |t| ≤ 1 / 2
      · have hcosh_le : Real.cosh (16 * t) ≤ Real.cosh 8 := by
          apply cosh_le_cosh_of_abs_le
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
          linarith
        calc ∫ x, ‖h (x + t) * h x * Real.cosh (16 * t)‖
            = ∫ x, (h (x + t) * h x) * Real.cosh (16 * t) := by
              refine integral_congr_ae (ae_of_all _ (fun x => ?_))
              dsimp only
              rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hh0 _) (hh0 _)) (Real.cosh_pos _).le)]
          _ = corr h t * Real.cosh (16 * t) := by unfold corr; rw [integral_mul_const]
          _ ≤ Real.cosh 8 * corr h t := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right hcosh_le (corr_nonneg hh0 t)
      · push Not at ht
        have hz : (fun x => ‖h (x + t) * h x * Real.cosh (16 * t)‖) = 0 := by
          ext x
          by_cases hx : 1 / 4 < |x|
          · simp [hh_supp x hx]
          · push Not at hx
            have hxt : 1 / 4 < |x + t| := by
              have htri : |t| ≤ |x + t| + |x| := by
                have := abs_add_le (x + t) (-x)
                simpa [abs_neg] using this
              linarith
            simp [hh_supp (x + t) hxt]
        rw [hz, corr_eq_zero_of_lt hh_supp ht, mul_zero]
        simp
  have hswap : (∫ t, corr h t * Real.cosh (16 * t)) =
      ∫ x, h x * ∫ t, h (x + t) * Real.cosh (16 * t) := by
    have hpt1 : (fun t => corr h t * Real.cosh (16 * t)) =
        fun t => ∫ x, h (x + t) * h x * Real.cosh (16 * t) := by
      ext t; unfold corr; rw [← integral_mul_const]
    rw [hpt1, integral_integral_swap hF_int]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ (fun t => by ring))
  have hcosh_int : Integrable (fun y => h y * Real.cosh (16 * y)) := by
    refine (hh_int.const_mul (Real.cosh 4)).mono
      ((hh_meas.mul (Real.continuous_cosh.measurable.comp (measurable_const_mul 16))).aestronglyMeasurable) ?_
    refine ae_of_all _ (fun y => ?_)
    by_cases hy : |y| ≤ 1 / 4
    · have hle : Real.cosh (16 * y) ≤ Real.cosh 4 := by
        apply cosh_le_cosh_of_abs_le
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; linarith
      rw [Real.norm_of_nonneg (mul_nonneg (hh0 _) (Real.cosh_pos _).le),
        Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (hh0 _))]
      have := mul_le_mul_of_nonneg_right hle (hh0 y)
      linarith
    · push Not at hy
      simp [hh_supp y hy]
  have hsinh_int : Integrable (fun y => h y * Real.sinh (16 * y)) := by
    refine (hh_int.const_mul (Real.cosh 4)).mono
      ((hh_meas.mul (Real.continuous_sinh.measurable.comp (measurable_const_mul 16))).aestronglyMeasurable) ?_
    refine ae_of_all _ (fun y => ?_)
    by_cases hy : |y| ≤ 1 / 4
    · have hsinh_le : |Real.sinh (16 * y)| ≤ Real.cosh (16 * y) := by
        have h1 : |Real.sinh (16 * y)| < Real.cosh (16 * y) := by
          have := Real.cosh_sq (16 * y)
          nlinarith [sq_abs (Real.sinh (16 * y)), Real.cosh_pos (16 * y)]
        exact h1.le
      have hcosh_le : Real.cosh (16 * y) ≤ Real.cosh 4 := by
        apply cosh_le_cosh_of_abs_le
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; linarith
      rw [norm_mul, Real.norm_of_nonneg (hh0 _), Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (hh0 _))]
      calc h y * |Real.sinh (16 * y)| ≤ h y * Real.cosh (16 * y) :=
            mul_le_mul_of_nonneg_left hsinh_le (hh0 _)
        _ ≤ Real.cosh 4 * h y := by
            have := mul_le_mul_of_nonneg_right hcosh_le (hh0 y); linarith
    · push Not at hy
      simp [hh_supp y hy]
  have hinner : ∀ x, (∫ t, h (x + t) * Real.cosh (16 * t)) =
      Real.cosh (16 * x) * (∫ y, h y * Real.cosh (16 * y)) -
        Real.sinh (16 * x) * (∫ y, h y * Real.sinh (16 * y)) := by
    intro x
    rw [← integral_add_right_eq_self (fun t => h (x + t) * Real.cosh (16 * t)) (-x)]
    have hshift : (fun t => h (x + (t + -x)) * Real.cosh (16 * (t + -x))) =
        fun y => Real.cosh (16 * x) * (h y * Real.cosh (16 * y)) -
          Real.sinh (16 * x) * (h y * Real.sinh (16 * y)) := by
      ext y
      have hy : x + (y + -x) = y := by ring
      have ha : 16 * (y + -x) = 16 * y - 16 * x := by ring
      rw [hy, ha, Real.cosh_sub]
      ring
    rw [hshift, integral_sub (hcosh_int.const_mul _) (hsinh_int.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hswap]
  have hout : (fun x => h x * ∫ t, h (x + t) * Real.cosh (16 * t)) =
      fun x => (∫ y, h y * Real.cosh (16 * y)) * (h x * Real.cosh (16 * x)) -
        (∫ y, h y * Real.sinh (16 * y)) * (h x * Real.sinh (16 * x)) := by
    ext x; rw [hinner x]; ring
  rw [hout, integral_sub (hcosh_int.const_mul _) (hsinh_int.const_mul _),
    integral_const_mul, integral_const_mul]
  have hsq_nn : 0 ≤ (∫ y, h y * Real.sinh (16 * y)) ^ 2 := sq_nonneg _
  linarith

-- Part E7: Physical-space 2-witness Bessel lemma via W_smooth and box_conv_box

lemma tent_le_inv {b : ℝ} (hb0 : 0 < b) (s : ℝ) : tent b s ≤ 1 / (2 * b) := by
  unfold tent
  have hmax : max 0 (1 - |s| / (2 * b)) ≤ 1 := by
    refine max_le zero_le_one ?_
    have : 0 ≤ |s| / (2 * b) := by positivity
    linarith
  calc (1 / (2 * b)) * max 0 (1 - |s| / (2 * b))
      ≤ (1 / (2 * b)) * 1 := mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = 1 / (2 * b) := mul_one _

lemma integral_box_mul_box {b : ℝ} (hb0 : 0 < b) (y z : ℝ) :
    ∫ t, box b (t - y) * box b (t - z) = tent b (y - z) := by
  have hint : Integrable (fun t => box b (t - y) * box b (t - z)) := by
    refine ((box_integrable b).comp_sub_right y).mul_bdd
      ((box_measurable b).comp (measurable_sub_const z)).aestronglyMeasurable
      (ae_of_all _ (fun t => by
        rw [Real.norm_of_nonneg (box_nonneg hb0 _)]
        exact box_le_inv hb0 _))
  have hof : ENNReal.ofReal (∫ t, box b (t - y) * box b (t - z)) = ENNReal.ofReal (tent b (y - z)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun t => mul_nonneg (box_nonneg hb0 _) (box_nonneg hb0 _)))]
    have hpt : (fun t => ENNReal.ofReal (box b (t - y) * box b (t - z))) =
        fun t => ENNReal.ofReal (box b (t - y)) * ENNReal.ofReal (box b (t - z)) := by
      ext t; exact ENNReal.ofReal_mul (box_nonneg hb0 _)
    rw [hpt, lintegral_box_conv hb0 y z]
  have h1 := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (integral_nonneg (fun t => mul_nonneg (box_nonneg hb0 _) (box_nonneg hb0 _))),
    ENNReal.toReal_ofReal (tent_nonneg hb0 _)] at h1

lemma box_symm_integrable {b : ℝ} (y : ℝ) : Integrable (fun t => box b (t - y) + box b (t + y)) :=
  ((box_integrable b).comp_sub_right y).add ((box_integrable b).comp_add_right y)

lemma integral_symmSmooth_mul_box {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_int : Integrable h) (hh_one : ∫ x, h x = 1)
    {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) (y : ℝ) :
    ∫ t, symmSmooth h b t * (box b (t - y) + box b (t + y)) =
      2 * ∫ x, h x * (tent b (x - y) + tent b (x + y)) := by
  let eh : ℝ → ENNReal := fun x => ENNReal.ofReal (h x + h (-x))
  let eb : ℝ → ENNReal := fun t => ENNReal.ofReal (box b t)
  have heh : Measurable eh := ENNReal.measurable_ofReal.comp (hh_meas.add (hh_meas.comp measurable_neg))
  have heb : Measurable eb := ENNReal.measurable_ofReal.comp (box_measurable b)
  have h_one_shift : ∀ z, (∫ t, symmSmooth h b t * box b (t - z)) =
      ∫ x, (h x + h (-x)) * tent b (x - z) := by
    intro z
    have hL_int : Integrable (fun t => symmSmooth h b t * box b (t - z)) :=
      (symmSmooth_integrable hh_meas hh0 hh_supp hh_int hh_one hb0 hb8).mul_bdd
        ((box_measurable b).comp (measurable_sub_const z)).aestronglyMeasurable
        (ae_of_all _ (fun t => by
          rw [Real.norm_of_nonneg (box_nonneg hb0 _)]; exact box_le_inv hb0 _))
    have hR_int : Integrable (fun x => (h x + h (-x)) * tent b (x - z)) :=
      (integrable_h_add_neg hh_int).mul_bdd
        ((tent_continuous b).measurable.comp (measurable_sub_const z)).aestronglyMeasurable
        (ae_of_all _ (fun x => by
          rw [Real.norm_of_nonneg (tent_nonneg hb0 (x - z))]
          exact tent_le_inv hb0 (x - z)))
    have hof : ENNReal.ofReal (∫ t, symmSmooth h b t * box b (t - z)) =
        ENNReal.ofReal (∫ x, (h x + h (-x)) * tent b (x - z)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hL_int
            (ae_of_all _ (fun t => mul_nonneg (symmSmooth_nonneg hh0 hb0 _) (box_nonneg hb0 _))),
          ofReal_integral_eq_lintegral_ofReal hR_int
            (ae_of_all _ (fun x => mul_nonneg (add_nonneg (hh0 _) (hh0 _)) (tent_nonneg hb0 _)))]
      have hpt : (fun t => ENNReal.ofReal (symmSmooth h b t * box b (t - z))) =
          fun t => (∫⁻ x, eh x * eb (t - x)) * eb (t - z) := by
        ext t
        rw [ENNReal.ofReal_mul (symmSmooth_nonneg hh0 hb0 t)]
        congr 1
        unfold symmSmooth
        rw [ofReal_integral_eq_lintegral_ofReal (symmSmooth_mul_integrable hh0 hh_int hb0 t)
          (ae_of_all _ (fun x => mul_nonneg (add_nonneg (hh0 _) (hh0 _)) (box_nonneg hb0 _)))]
        congr 1; ext x; exact ENNReal.ofReal_mul (add_nonneg (hh0 _) (hh0 _))
      simp_rw [hpt]
      have hswap : (∫⁻ t, (∫⁻ x, eh x * eb (t - x)) * eb (t - z)) =
          ∫⁻ x, eh x * ENNReal.ofReal (tent b (x - z)) := by
        have h1 : ∀ t, (∫⁻ x, eh x * eb (t - x)) * eb (t - z) =
            ∫⁻ x, eh x * (eb (t - x) * eb (t - z)) := by
          intro t
          have hm : Measurable (fun x => eh x * eb (t - x)) :=
            heh.mul (heb.comp (measurable_const_sub t))
          rw [← lintegral_mul_const _ hm]
          congr 1; ext x; ring
        simp_rw [h1]
        rw [lintegral_lintegral_swap
          ((heh.comp measurable_snd).mul ((heb.comp (measurable_fst.sub measurable_snd)).mul
            (heb.comp (measurable_fst.sub_const z)))).aemeasurable]
        congr 1; ext x
        have hm2 : Measurable (fun t => eb (t - x) * eb (t - z)) :=
          (heb.comp (measurable_sub_const x)).mul (heb.comp (measurable_sub_const z))
        rw [lintegral_const_mul _ hm2, lintegral_box_conv hb0 x z]
      rw [hswap]
      congr 1; ext x; exact (ENNReal.ofReal_mul (add_nonneg (hh0 _) (hh0 _))).symm
    have h1 := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg (fun t => mul_nonneg (symmSmooth_nonneg hh0 hb0 _) (box_nonneg hb0 _))),
      ENNReal.toReal_ofReal (integral_nonneg (fun x => mul_nonneg (add_nonneg (hh0 _) (hh0 _)) (tent_nonneg hb0 _)))] at h1
  have h1 : (∫ t, symmSmooth h b t * (box b (t - y) + box b (t + y))) =
      (∫ t, symmSmooth h b t * box b (t - y)) + ∫ t, symmSmooth h b t * box b (t - (-y)) := by
    have hA : Integrable (fun t => symmSmooth h b t * box b (t - y)) :=
      (symmSmooth_integrable hh_meas hh0 hh_supp hh_int hh_one hb0 hb8).mul_bdd
        ((box_measurable b).comp (measurable_sub_const y)).aestronglyMeasurable
        (ae_of_all _ (fun t => by rw [Real.norm_of_nonneg (box_nonneg hb0 _)]; exact box_le_inv hb0 _))
    have hB : Integrable (fun t => symmSmooth h b t * box b (t + y)) :=
      (symmSmooth_integrable hh_meas hh0 hh_supp hh_int hh_one hb0 hb8).mul_bdd
        ((box_measurable b).comp (measurable_add_const y)).aestronglyMeasurable
        (ae_of_all _ (fun t => by rw [Real.norm_of_nonneg (box_nonneg hb0 _)]; exact box_le_inv hb0 _))
    have hpt : (fun t => symmSmooth h b t * (box b (t - y) + box b (t + y))) =
        fun t => symmSmooth h b t * box b (t - y) + symmSmooth h b t * box b (t + y) := by ext t; ring
    rw [hpt, integral_add hA hB]
    congr 2; ext t; rw [sub_neg_eq_add]
  rw [h1, h_one_shift y, h_one_shift (-y)]
  have hfold : ∀ z, (∫ x, (h x + h (-x)) * tent b (x - z)) =
      (∫ x, h x * tent b (x - z)) + ∫ x, h x * tent b (x + z) := by
    intro z
    have hti : ∀ u, Integrable (fun x => h x * tent b (x - u)) := fun u =>
      hh_int.mul_bdd ((tent_continuous b).measurable.comp (measurable_sub_const u)).aestronglyMeasurable
        (ae_of_all _ (fun x => by
          rw [Real.norm_of_nonneg (tent_nonneg hb0 _)]
          exact tent_le_inv hb0 (x - u)))
    have hni : Integrable (fun x => h (-x) * tent b (x - z)) := by
      have hneg := (hti (-z)).comp_neg
      have hpt : (fun x => h (-x) * tent b (x - z)) = fun x => h (-x) * tent b (-x - (-z)) := by
        ext x
        have : -x - -z = -(x - z) := by ring
        rw [this, tent_even]
      rw [hpt]; exact hneg
    have hpt : (fun x => (h x + h (-x)) * tent b (x - z)) =
        fun x => h x * tent b (x - z) + h (-x) * tent b (x - z) := by ext x; ring
    rw [hpt, integral_add (hti z) hni]
    congr 1
    rw [← integral_neg_eq_self (fun x => h (-x) * tent b (x - z)) volume]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only
    have : -x - z = -(x + z) := by ring
    rw [neg_neg, this, tent_even]
  rw [hfold y, hfold (-y)]
  have hti : ∀ u, Integrable (fun x => h x * tent b (x + u)) := fun u =>
    hh_int.mul_bdd ((tent_continuous b).measurable.comp (measurable_add_const u)).aestronglyMeasurable
      (ae_of_all _ (fun x => by
        rw [Real.norm_of_nonneg (tent_nonneg hb0 _)]
        exact tent_le_inv hb0 (x + u)))
  have hsub : (fun x => h x * tent b (x - (-y))) = fun x => h x * tent b (x + y) := by
    ext x; rw [sub_neg_eq_add]
  have hadd : (fun x => h x * tent b (x + (-y))) = fun x => h x * tent b (x - y) := by
    ext x; rw [← sub_eq_add_neg]
  have hty : Integrable (fun x => h x * tent b (x - y)) := by
    rw [← hadd]; exact hti (-y)
  rw [hsub, hadd]
  have h_sum_int : (∫ x, h x * tent b (x - y)) + ∫ x, h x * tent b (x + y) =
      ∫ x, h x * (tent b (x - y) + tent b (x + y)) := by
    rw [← integral_add hty (hti y)]
    congr 1; ext x; ring
  have h_sum_int2 : (∫ x, h x * tent b (x + y)) + ∫ x, h x * tent b (x - y) =
      ∫ x, h x * (tent b (x - y) + tent b (x + y)) := by
    rw [add_comm, h_sum_int]
  linarith [h_sum_int, h_sum_int2]

-- Part E8: W_smooth 2-witness Bessel inequality

noncomputable def W_smooth (b : ℝ) (w : Fin 257 → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin 257, w j * (box b (t - (j.1 : ℝ) / 1024) + box b (t + (j.1 : ℝ) / 1024))

lemma W_smooth_measurable (b : ℝ) (w : Fin 257 → ℝ) : Measurable (W_smooth b w) := by
  unfold W_smooth
  exact Finset.measurable_sum _ (fun j _ =>
    (((box_measurable b).comp (measurable_sub_const _)).add
      ((box_measurable b).comp (measurable_add_const _))).const_mul _)

lemma W_smooth_integrable {b : ℝ} (w : Fin 257 → ℝ) : Integrable (W_smooth b w) := by
  unfold W_smooth
  exact integrable_finsetSum _ (fun j _ => (box_symm_integrable ((j.1 : ℝ) / 1024)).const_mul _)

lemma W_smooth_le {b : ℝ} (hb0 : 0 < b) (w : Fin 257 → ℝ) (t : ℝ) :
    |W_smooth b w t| ≤ ∑ j : Fin 257, |w j| * (1 / b) := by
  unfold W_smooth
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := box_le_inv hb0 (t - (j.1 : ℝ) / 1024)
  have h2 := box_le_inv hb0 (t + (j.1 : ℝ) / 1024)
  have hb1 := box_nonneg hb0 (t - (j.1 : ℝ) / 1024)
  have hb2 := box_nonneg hb0 (t + (j.1 : ℝ) / 1024)
  rw [abs_of_nonneg (add_nonneg hb1 hb2)]
  linarith [show (1 / (2 * b) : ℝ) + 1 / (2 * b) = 1 / b by ring]

lemma W_smooth_sq_integrable {b : ℝ} (hb0 : 0 < b) (w : Fin 257 → ℝ) :
    Integrable (fun t => W_smooth b w t ^ 2) := by
  set C := ∑ j : Fin 257, |w j| * (1 / b)
  refine ((W_smooth_integrable (b := b) w).norm.const_mul C).mono
    ((W_smooth_measurable b w).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ (fun t => ?_)
  have hC := W_smooth_le hb0 w t
  have hnn : 0 ≤ C := Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (by positivity))
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg hnn (norm_nonneg _))]
  calc W_smooth b w t ^ 2 = |W_smooth b w t| * |W_smooth b w t| := by rw [← sq_abs, sq]
    _ ≤ C * ‖W_smooth b w t‖ := mul_le_mul_of_nonneg_right hC (abs_nonneg _)

lemma integral_symmSmooth_mul_W {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_int : Integrable h) (hh_one : ∫ x, h x = 1)
    {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) (w : Fin 257 → ℝ) :
    ∫ t, symmSmooth h b t * W_smooth b w t =
      2 * ∑ j : Fin 257, w j * ∫ x, h x * (tent b (x - (j.1 : ℝ) / 1024) + tent b (x + (j.1 : ℝ) / 1024)) := by
  have hterm : ∀ j : Fin 257,
      Integrable (fun t => w j * (symmSmooth h b t * (box b (t - (j.1 : ℝ) / 1024) + box b (t + (j.1 : ℝ) / 1024)))) := by
    intro j
    refine ((symmSmooth_integrable hh_meas hh0 hh_supp hh_int hh_one hb0 hb8).mul_bdd
      (c := 1 / b)
      (((box_measurable b).comp (measurable_sub_const _)).add
        ((box_measurable b).comp (measurable_add_const _))).aestronglyMeasurable
      (ae_of_all _ (fun t => ?_))).const_mul _
    simp only [Pi.add_apply, Function.comp_apply]
    rw [Real.norm_of_nonneg (add_nonneg (box_nonneg hb0 _) (box_nonneg hb0 _))]
    linarith [box_le_inv hb0 (t - (j.1 : ℝ) / 1024), box_le_inv hb0 (t + (j.1 : ℝ) / 1024),
      show (1 / (2 * b) : ℝ) + 1 / (2 * b) = 1 / b by ring]
  have hpt : (fun t => symmSmooth h b t * W_smooth b w t) =
      fun t => ∑ j : Fin 257, w j * (symmSmooth h b t * (box b (t - (j.1 : ℝ) / 1024) + box b (t + (j.1 : ℝ) / 1024))) := by
    ext t; simp only [W_smooth, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hpt, integral_finsetSum _ (fun j _ => hterm j), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul, integral_symmSmooth_mul_box hh_meas hh0 hh_supp hh_int hh_one hb0 hb8]
  ring

lemma integral_W_mul_W {b : ℝ} (hb0 : 0 < b) (w₁ w₂ : Fin 257 → ℝ) :
    ∫ t, W_smooth b w₁ t * W_smooth b w₂ t =
      2 * ∑ j : Fin 257, ∑ k : Fin 257, w₁ j * w₂ k *
        (tent b ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent b ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024)) := by
  have hint_jk : ∀ j k : Fin 257, Integrable (fun t =>
      (w₁ j * w₂ k) * ((box b (t - (j.1 : ℝ) / 1024) + box b (t + (j.1 : ℝ) / 1024)) *
        (box b (t - (k.1 : ℝ) / 1024) + box b (t + (k.1 : ℝ) / 1024)))) := by
    intro j k
    refine ((box_symm_integrable ((j.1 : ℝ) / 1024)).mul_bdd (c := 1 / b)
      (((box_measurable b).comp (measurable_sub_const _)).add
        ((box_measurable b).comp (measurable_add_const _))).aestronglyMeasurable
      (ae_of_all _ (fun t => ?_))).const_mul _
    simp only [Pi.add_apply, Function.comp_apply]
    rw [Real.norm_of_nonneg (add_nonneg (box_nonneg hb0 _) (box_nonneg hb0 _))]
    linarith [box_le_inv hb0 (t - (k.1 : ℝ) / 1024), box_le_inv hb0 (t + (k.1 : ℝ) / 1024),
      show (1 / (2 * b) : ℝ) + 1 / (2 * b) = 1 / b by ring]
  have hpt : (fun t => W_smooth b w₁ t * W_smooth b w₂ t) =
      fun t => ∑ j : Fin 257, ∑ k : Fin 257, (w₁ j * w₂ k) *
        ((box b (t - (j.1 : ℝ) / 1024) + box b (t + (j.1 : ℝ) / 1024)) *
         (box b (t - (k.1 : ℝ) / 1024) + box b (t + (k.1 : ℝ) / 1024))) := by
    ext t
    unfold W_smooth
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hpt, integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hint_jk j k)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_finsetSum _ (fun k _ => hint_jk j k), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_const_mul]
  set y : ℝ := (j.1 : ℝ) / 1024
  set z : ℝ := (k.1 : ℝ) / 1024
  have h4 : ∀ u v : ℝ, Integrable (fun t => box b (t - u) * box b (t - v)) := fun u v =>
    ((box_integrable b).comp_sub_right u).mul_bdd
      ((box_measurable b).comp (measurable_sub_const v)).aestronglyMeasurable
      (ae_of_all _ (fun t => by rw [Real.norm_of_nonneg (box_nonneg hb0 _)]; exact box_le_inv hb0 _))
  have hexp : (fun t => (box b (t - y) + box b (t + y)) * (box b (t - z) + box b (t + z))) =
      fun t => box b (t - y) * box b (t - z) + box b (t - y) * box b (t - (-z)) +
        (box b (t - (-y)) * box b (t - z) + box b (t - (-y)) * box b (t - (-z))) := by
    ext t; simp only [sub_neg_eq_add]; ring
  rw [hexp,
    integral_add (f := fun t => box b (t - y) * box b (t - z) + box b (t - y) * box b (t - (-z)))
      (g := fun t => box b (t - (-y)) * box b (t - z) + box b (t - (-y)) * box b (t - (-z)))
      ((h4 y z).add (h4 y (-z))) ((h4 (-y) z).add (h4 (-y) (-z))),
    integral_add (f := fun t => box b (t - y) * box b (t - z)) (g := fun t => box b (t - y) * box b (t - (-z)))
      (h4 y z) (h4 y (-z)),
    integral_add (f := fun t => box b (t - (-y)) * box b (t - z)) (g := fun t => box b (t - (-y)) * box b (t - (-z)))
      (h4 (-y) z) (h4 (-y) (-z)),
    integral_box_mul_box hb0 y z, integral_box_mul_box hb0 y (-z),
    integral_box_mul_box hb0 (-y) z, integral_box_mul_box hb0 (-y) (-z)]
  have he1 : tent b (-y - z) = tent b (y + z) := by
    rw [show (-y - z : ℝ) = -(y + z) by ring, tent_even]
  have he2 : tent b (-y - -z) = tent b (y - z) := by
    rw [show (-y - -z : ℝ) = -(y - z) by ring, tent_even]
  rw [sub_neg_eq_add, he1, he2]
  ring

lemma two_witness_bessel_single {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) (hh_int : Integrable h)
    (hh_one : ∫ x, h x = 1) {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8)
    (w₁ w₂ : Fin 257 → ℝ) (β₁ β₂ : ℝ) :
    2 * β₁ * (∑ j : Fin 257, w₁ j * ∫ x, h x * (tent b (x - (j.1 : ℝ) / 1024) + tent b (x + (j.1 : ℝ) / 1024))) +
      2 * β₂ * (∑ j : Fin 257, w₂ j * ∫ x, h x * (tent b (x - (j.1 : ℝ) / 1024) + tent b (x + (j.1 : ℝ) / 1024))) -
      (β₁ ^ 2 * (∑ j : Fin 257, ∑ k : Fin 257, w₁ j * w₁ k *
          (tent b ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent b ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024))) +
        2 * β₁ * β₂ * (∑ j : Fin 257, ∑ k : Fin 257, w₁ j * w₂ k *
          (tent b ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent b ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024))) +
        β₂ ^ 2 * (∑ j : Fin 257, ∑ k : Fin 257, w₂ j * w₂ k *
          (tent b ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent b ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024)))) ≤
      ∫ s, (conv h s + corr h s) * tent b s := by
  let f := symmSmooth h b
  let g1 := W_smooth b w₁
  let g2 := W_smooth b w₂
  have hf_int := symmSmooth_integrable hh_meas hh0 hh_supp hh_int hh_one hb0 hb8
  have hf2 := symmSmooth_sq_integrable hh_meas hh0 hh_supp hh_int hh_one hb0 hb8
  have hg1_2 := W_smooth_sq_integrable hb0 w₁
  have hg2_2 := W_smooth_sq_integrable hb0 w₂
  have hfg1 : Integrable (fun t => f t * g1 t) :=
    hf_int.mul_bdd (c := ∑ j : Fin 257, |w₁ j| * (1 / b)) (W_smooth_measurable b w₁).aestronglyMeasurable
      (ae_of_all _ (fun t => by rw [Real.norm_eq_abs]; exact W_smooth_le hb0 w₁ t))
  have hfg2 : Integrable (fun t => f t * g2 t) :=
    hf_int.mul_bdd (c := ∑ j : Fin 257, |w₂ j| * (1 / b)) (W_smooth_measurable b w₂).aestronglyMeasurable
      (ae_of_all _ (fun t => by rw [Real.norm_eq_abs]; exact W_smooth_le hb0 w₂ t))
  have hg12 : Integrable (fun t => g1 t * g2 t) :=
    (W_smooth_integrable (b := b) w₁).mul_bdd (c := ∑ j : Fin 257, |w₂ j| * (1 / b))
      (W_smooth_measurable b w₂).aestronglyMeasurable
      (ae_of_all _ (fun t => by rw [Real.norm_eq_abs]; exact W_smooth_le hb0 w₂ t))
  have hdiff_int : Integrable (fun t => (f t - (β₁ * g1 t + β₂ * g2 t)) ^ 2) := by
    have hpt : (fun t => (f t - (β₁ * g1 t + β₂ * g2 t)) ^ 2) =
        fun t => f t ^ 2 - 2 * β₁ * (f t * g1 t) - 2 * β₂ * (f t * g2 t) +
          (β₁ ^ 2 * (g1 t ^ 2) + 2 * β₁ * β₂ * (g1 t * g2 t) + β₂ ^ 2 * (g2 t ^ 2)) := by
      ext t; ring
    rw [hpt]
    exact (((hf2.sub (hfg1.const_mul (2 * β₁))).sub (hfg2.const_mul (2 * β₂))).add
      (((hg1_2.const_mul (β₁ ^ 2)).add (hg12.const_mul (2 * β₁ * β₂))).add (hg2_2.const_mul (β₂ ^ 2))))
  have hnn : 0 ≤ ∫ t, (f t - (β₁ * g1 t + β₂ * g2 t)) ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hexp : (fun t => (f t - (β₁ * g1 t + β₂ * g2 t)) ^ 2) =
      fun t => f t ^ 2 - 2 * β₁ * (f t * g1 t) - 2 * β₂ * (f t * g2 t) +
        (β₁ ^ 2 * (g1 t ^ 2) + 2 * β₁ * β₂ * (g1 t * g2 t) + β₂ ^ 2 * (g2 t ^ 2)) := by
    ext t; ring
  rw [hexp,
    integral_add (f := fun t => f t ^ 2 - 2 * β₁ * (f t * g1 t) - 2 * β₂ * (f t * g2 t))
      (g := fun t => β₁ ^ 2 * g1 t ^ 2 + 2 * β₁ * β₂ * (g1 t * g2 t) + β₂ ^ 2 * g2 t ^ 2)
      ((hf2.sub (hfg1.const_mul (2 * β₁))).sub (hfg2.const_mul (2 * β₂)))
      (((hg1_2.const_mul (β₁ ^ 2)).add (hg12.const_mul (2 * β₁ * β₂))).add (hg2_2.const_mul (β₂ ^ 2))),
    integral_sub (f := fun t => f t ^ 2 - 2 * β₁ * (f t * g1 t)) (g := fun t => 2 * β₂ * (f t * g2 t))
      (hf2.sub (hfg1.const_mul (2 * β₁))) (hfg2.const_mul (2 * β₂)),
    integral_sub (f := fun t => f t ^ 2) (g := fun t => 2 * β₁ * (f t * g1 t))
      hf2 (hfg1.const_mul (2 * β₁)),
    integral_add (f := fun t => β₁ ^ 2 * g1 t ^ 2 + 2 * β₁ * β₂ * (g1 t * g2 t)) (g := fun t => β₂ ^ 2 * g2 t ^ 2)
      ((hg1_2.const_mul (β₁ ^ 2)).add (hg12.const_mul (2 * β₁ * β₂))) (hg2_2.const_mul (β₂ ^ 2)),
    integral_add (f := fun t => β₁ ^ 2 * g1 t ^ 2) (g := fun t => 2 * β₁ * β₂ * (g1 t * g2 t))
      (hg1_2.const_mul (β₁ ^ 2)) (hg12.const_mul (2 * β₁ * β₂)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hnn
  have hf2_val := integral_symmSmooth_sq hh_meas hh0 hh_supp hh_l2 hh_int hh_one hb0 hb8
  have hfg1_val := integral_symmSmooth_mul_W hh_meas hh0 hh_supp hh_int hh_one hb0 hb8 w₁
  have hfg2_val := integral_symmSmooth_mul_W hh_meas hh0 hh_supp hh_int hh_one hb0 hb8 w₂
  have hg11_val : (∫ t, g1 t ^ 2) = ∫ t, g1 t * g1 t := by congr 1; ext t; ring
  have hg22_val : (∫ t, g2 t ^ 2) = ∫ t, g2 t * g2 t := by congr 1; ext t; ring
  rw [hg11_val, integral_W_mul_W hb0 w₁ w₁] at hnn
  rw [hg22_val, integral_W_mul_W hb0 w₂ w₂] at hnn
  rw [integral_W_mul_W hb0 w₁ w₂] at hnn
  dsimp only [f, g1, g2] at hnn hf2_val hfg1_val hfg2_val
  rw [hf2_val, hfg1_val, hfg2_val] at hnn
  linarith


-- Part F: Pure 1-tent discrete second-difference & symmetric extension bridge lemmas

lemma tentZ_d2 (d k : ℤ) (hk : 1 ≤ k) :
    max 0 (2 * k - |d - 1|) - 2 * max 0 (2 * k - |d|) + max 0 (2 * k - |d + 1|) =
      (if d = 2 * k then 1 else 0) + (if d = -2 * k then 1 else 0) - (if d = 0 then 2 else 0) := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have h1 : |d - 1| = -(d - 1) := abs_of_neg (by omega)
    have h2 : |d| = -d := abs_of_neg hd
    have h3 : |d + 1| = -(d + 1) := abs_of_nonpos (by omega)
    rw [h1, h2, h3]; split_ifs <;> omega
  · have h1 : |(0 : ℤ) - 1| = 1 := by norm_num
    have h2 : |(0 : ℤ)| = 0 := by norm_num
    have h3 : |(0 : ℤ) + 1| = 1 := by norm_num
    rw [h1, h2, h3]; split_ifs <;> omega
  · have h1 : |d - 1| = d - 1 := abs_of_nonneg (by omega)
    have h2 : |d| = d := abs_of_nonneg (by omega)
    have h3 : |d + 1| = d + 1 := abs_of_nonneg (by omega)
    rw [h1, h2, h3]; split_ifs <;> omega

lemma sum_Icc_delta (f : ℤ → ℤ) (hf_hi : ∀ m, 256 < m → f m = 0)
    (s : ℤ) (j : ℤ) (hlo : -256 ≤ j - s) :
    ∑ m ∈ Finset.Icc (-256 : ℤ) 256, f m * (if j - m = s then 1 else 0) = f (j - s) := by
  have hrew : ∀ m, (j - m = s ↔ m = j - s) := fun m => by omega
  simp_rw [hrew]
  by_cases hm : j - s ∈ Finset.Icc (-256 : ℤ) 256
  · rw [Finset.sum_eq_single (j - s)]
    · simp
    · intro b _ hb; simp [hb]
    · intro habs; exact absurd hm habs
  · have hhi : 256 < j - s := by
      simp only [Finset.mem_Icc, not_and, not_le] at hm
      exact hm hlo
    rw [hf_hi (j - s) hhi, Finset.sum_eq_zero]
    intro b hb
    have hbne : b ≠ j - s := fun heq => hm (heq ▸ hb)
    simp [hbne]

lemma sum_range257_eq_Icc (w : ℕ → ℤ) (g : ℤ → ℤ) :
    (∑ l ∈ Finset.range 257, w l * (g (-l) + g l)) =
      ∑ m ∈ Finset.Icc (-256 : ℤ) 256,
        (if m = 0 then 2 * w 0
         else if 1 ≤ m ∧ m ≤ 256 then w m.toNat
         else if -256 ≤ m ∧ m ≤ -1 then w (-m).toNat
         else 0) * g m := by
  let wExt : ℤ → ℤ := fun m =>
    if m = 0 then 2 * w 0
    else if 1 ≤ m ∧ m ≤ 256 then w m.toNat
    else if -256 ≤ m ∧ m ≤ -1 then w (-m).toNat
    else 0
  have hsplit : Finset.Icc (-256 : ℤ) 256 =
      insert 0 ((Finset.Icc (1 : ℤ) 256) ∪ (Finset.Icc (-256 : ℤ) (-1))) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_union (by
    rw [Finset.disjoint_iff_ne]; intro a ha b hb; simp only [Finset.mem_Icc] at ha hb; omega)]
  have h0 : wExt 0 * g 0 = w 0 * (g (-0) + g 0) := by
    simp only [wExt, ↓reduceIte, neg_zero]; ring
  have hpos : (∑ m ∈ Finset.Icc (1 : ℤ) 256, wExt m * g m) =
      ∑ l ∈ Finset.Icc 1 256, w l * g l := by
    refine Finset.sum_bij (fun m _ => m.toNat) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
    · intro l hl; simp only [Finset.mem_Icc] at hl
      refine ⟨(l : ℤ), by simp only [Finset.mem_Icc]; omega, by simp⟩
    · intro m hm; simp only [Finset.mem_Icc] at hm
      have h1 : m ≠ 0 := by omega
      have h2 : 1 ≤ m ∧ m ≤ 256 := ⟨hm.1, hm.2⟩
      have h3 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      simp [wExt, h1, h2, h3]
  have hneg : (∑ m ∈ Finset.Icc (-256 : ℤ) (-1), wExt m * g m) =
      ∑ l ∈ Finset.Icc 1 256, w l * g (-l) := by
    refine Finset.sum_bij (fun m _ => (-m).toNat) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
    · intro l hl; simp only [Finset.mem_Icc] at hl
      refine ⟨-(l : ℤ), by simp only [Finset.mem_Icc]; omega, by simp⟩
    · intro m hm; simp only [Finset.mem_Icc] at hm
      have h1 : m ≠ 0 := by omega
      have h2 : ¬(1 ≤ m ∧ m ≤ 256) := by omega
      have h3 : -256 ≤ m ∧ m ≤ -1 := ⟨hm.1, hm.2⟩
      have h4 : -(((-m).toNat : ℤ)) = m := by omega
      simp only [wExt, h1, h2, h3, and_self, ↓reduceIte, h4]
  rw [h0, hpos, hneg]
  have hrange : Finset.range 257 = insert 0 (Finset.Icc 1 256) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero]
  have hsum : (∑ x ∈ Finset.Icc 1 256, w x * (g (-↑x) + g ↑x)) =
      (∑ l ∈ Finset.Icc 1 256, w l * g (-↑l)) + ∑ l ∈ Finset.Icc 1 256, w l * g ↑l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => by ring)
  linarith

-- Part F2: Indexing bridge for addList, wPad, tentStencil, stencil9, checkD2, dotOverlap

lemma list_getD_eq_getElem_zero {xs : List ℤ} {i : ℕ} (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

lemma addList_length (xs ys : List ℤ) (h : xs.length = ys.length) :
    (addList xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [addList]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      simp [addList, ih ys (by omega)]

lemma addList_getD (xs ys : List ℤ) (h : xs.length = ys.length) (r : ℕ) (hr : r < xs.length) :
    (addList xs ys).getD r 0 = xs.getD r 0 + ys.getD r 0 := by
  induction xs generalizing ys r with
  | nil => simp at hr
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h hr
      cases r with
      | zero => simp [addList]
      | succ r => simp only [addList, List.getD_cons_succ]; exact ih ys (by omega) r (by omega)

lemma dotOverlap_eq_sum : ∀ (xs ys : List ℤ) (n : ℕ),
    xs.length = n → ys.length = n →
    dotOverlap xs ys = ∑ j : Fin n, xs.getD j.1 0 * ys.getD j.1 0
  | [], [], 0, _, _ => by simp [dotOverlap]
  | x :: xs, y :: ys, n + 1, hx, hy => by
    simp only [List.length_cons] at hx hy
    have hrec := dotOverlap_eq_sum xs ys n (by omega) (by omega)
    rw [dotOverlap, hrec, Fin.sum_univ_succ]
    simp
  | [], _ :: _, _, hx, hy => by simp at hx hy; omega
  | _ :: _, [], _, hx, hy => by simp at hx hy; omega
  | _ :: _, _ :: _, 0, hx, _ => by simp at hx

lemma checkD2_sound : ∀ (V rhs : List ℤ),
    checkD2 V rhs = true → V.length = rhs.length + 2 ∧
      ∀ r < rhs.length, V.getD r 0 - 2 * V.getD (r + 1) 0 + V.getD (r + 2) 0 = rhs.getD r 0
  | v0 :: v1 :: v2 :: vs, r :: rs, h => by
    simp only [checkD2, Bool.and_eq_true, beq_iff_eq] at h
    have hrec := checkD2_sound (v1 :: v2 :: vs) rs h.2
    refine ⟨by simp [hrec.1], ?_⟩
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simp only [List.length_cons] at hi
      have hi' := hrec.2 i (by omega)
      simpa [List.getD_cons_succ] using hi'
  | [v0, v1], [], _ => ⟨rfl, fun r hr => by simp at hr⟩
  | [], [], h => by simp [checkD2] at h
  | [_], [], h => by simp [checkD2] at h
  | [], _ :: _, h => by simp [checkD2] at h
  | [_], _ :: _, h => by simp [checkD2] at h
  | [_, _], _ :: _, h => by simp [checkD2] at h
  | _ :: _ :: _ :: _, [], h => by simp [checkD2] at h

-- Part F3: wPad_getD, stencil9_getD, V_cert_eq_VTrue

noncomputable def wExt (w : List ℤ) (m : ℤ) : ℤ :=
  if m = 0 then 2 * w.getD 0 0
  else if 1 ≤ m ∧ m ≤ 256 then w.getD m.toNat 0
  else if -256 ≤ m ∧ m ≤ -1 then w.getD (-m).toNat 0
  else 0

lemma wPad_length {w : List ℤ} (hw : w.length = 257) : (wPad w).length = 1025 := by
  cases w with
  | nil => simp at hw
  | cons w0 wt =>
    simp only [List.length_cons] at hw
    unfold wPad
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
      List.length_drop, List.length_replicate, hw]

lemma wPad_getD {w : List ℤ} (hw : w.length = 257) {i : ℕ} (hi : i < 1025) :
    (wPad w).getD i 0 = wExt w ((i : ℤ) - 256) := by
  cases w with
  | nil => simp at hw
  | cons w0 wt =>
    simp only [List.length_cons] at hw
    have hwt : wt.length = 256 := by omega
    have hrev : wt.reverse.length = 256 := by simp [hwt]
    have hlt : i < (wPad (w0 :: wt)).length := by rw [wPad_length (by simp [hwt])]; exact hi
    rw [list_getD_eq_getElem_zero hlt]
    simp only [wPad, List.drop_succ_cons, List.drop_zero]
    rcases lt_or_ge i 513 with hi513 | hi513
    · rw [List.getElem_append_left (by simp [hwt]; omega)]
      rcases lt_or_ge i 257 with hi257 | hi257
      · rw [List.getElem_append_left (by simp [hwt]; omega)]
        rcases lt_or_ge i 256 with hi256 | hi256
        · rw [List.getElem_append_left (by simp [hwt]; omega), List.getElem_reverse]
          have hm0 : ((i : ℤ) - 256) ≠ 0 := by omega
          have hm1 : ¬(1 ≤ (i : ℤ) - 256 ∧ (i : ℤ) - 256 ≤ 256) := by omega
          have hm2 : -256 ≤ (i : ℤ) - 256 ∧ (i : ℤ) - 256 ≤ -1 := by omega
          have hidx : (-((i : ℤ) - 256)).toNat = (255 - i) + 1 := by omega
          simp only [wExt, hm0, hm1, hm2, and_self, ↓reduceIte, hidx, List.getD_cons_succ]
          rw [list_getD_eq_getElem_zero (by omega)]
          simp [hwt]
        · have heq : i = 256 := by omega
          subst heq
          rw [List.getElem_append_right (by simp [hwt])]
          simp [hwt, wExt]
      · rw [List.getElem_append_right (by simp [hwt]; omega)]
        have hm0 : ((i : ℤ) - 256) ≠ 0 := by omega
        have hm1 : 1 ≤ (i : ℤ) - 256 ∧ (i : ℤ) - 256 ≤ 256 := by omega
        have hidx : ((i : ℤ) - 256).toNat = (i - 257) + 1 := by omega
        simp only [wExt, hm0, hm1, and_self, ↓reduceIte, hidx, List.getD_cons_succ]
        rw [list_getD_eq_getElem_zero (by omega)]
        simp [hwt]
    · rw [List.getElem_append_right (by simp [hwt]; omega), List.getElem_replicate]
      have hm0 : ((i : ℤ) - 256) ≠ 0 := by omega
      have hm1 : ¬(1 ≤ (i : ℤ) - 256 ∧ (i : ℤ) - 256 ≤ 256) := by omega
      have hm2 : ¬(-256 ≤ (i : ℤ) - 256 ∧ (i : ℤ) - 256 ≤ -1) := by omega
      simp only [wExt, hm0, hm1, hm2, ↓reduceIte]

lemma tentStencil_length {k : ℕ} (hk : k ≤ 128) (c : ℤ) {wp : List ℤ} (hwp : wp.length = 1025) :
    (tentStencil k c wp).length = 512 := by
  unfold tentStencil
  have ha : ((wp.drop (257 - 2 * k)).take 512).length = 512 := by
    rw [List.length_take, List.length_drop, hwp]; omega
  have hb : ((wp.drop 257).take 512).length = 512 := by
    rw [List.length_take, List.length_drop, hwp]; omega
  have hd : ((wp.drop (257 + 2 * k)).take 512).length = 512 := by
    rw [List.length_take, List.length_drop, hwp]; omega
  rw [List.length_map, addList_length _ _ (by rw [ha, addList_length _ _ (by rw [List.length_map, hb, hd]), List.length_map, hb])]
  exact ha

lemma tentStencil_getD {k : ℕ} (hk : k ≤ 128) (c : ℤ) {w : List ℤ} (hw : w.length = 257)
    {r : ℕ} (hr : r < 512) :
    (tentStencil k c (wPad w)).getD r 0 =
      c * (wExt w ((r + 1 : ℤ) - 2 * (k : ℤ)) - 2 * wExt w (r + 1) + wExt w ((r + 1 : ℤ) + 2 * (k : ℤ))) := by
  have hwp := wPad_length hw
  unfold tentStencil
  have hget_map : ∀ (xs : List ℤ) (f : ℤ → ℤ), r < xs.length → (xs.map f).getD r 0 = f (xs.getD r 0) := by
    intro xs f hrx
    rw [list_getD_eq_getElem_zero (by simpa using hrx), List.getElem_map, list_getD_eq_getElem_zero hrx]
  have ha : ((wPad w).drop (257 - 2 * k) |>.take 512).length = 512 := by
    rw [List.length_take, List.length_drop, hwp]; omega
  have hb : ((wPad w).drop 257 |>.take 512).length = 512 := by
    rw [List.length_take, List.length_drop, hwp]; omega
  have hd : ((wPad w).drop (257 + 2 * k) |>.take 512).length = 512 := by
    rw [List.length_take, List.length_drop, hwp]; omega
  have hget_slice : ∀ d, d ≤ 513 → ((wPad w).drop d |>.take 512).getD r 0 = (wPad w).getD (d + r) 0 := by
    intro d hd_le
    rw [list_getD_eq_getElem_zero (by rw [List.length_take, List.length_drop, hwp]; omega),
      List.getElem_take, List.getElem_drop,
      list_getD_eq_getElem_zero (by rw [hwp]; omega)]
  have hbc : ((wPad w).drop 257 |>.take 512 |>.map (fun x => -2 * x)).length = 512 := by
    rw [List.length_map, hb]
  rw [hget_map _ (fun x => c * x) (by rw [addList_length _ _ (by rw [ha, addList_length _ _ (by rw [hbc, hd]), hbc]), ha]; exact hr),
    addList_getD _ _ (by rw [ha, addList_length _ _ (by rw [hbc, hd]), hbc]) (hr := by rw [ha]; exact hr),
    addList_getD _ _ (by rw [hbc, hd]) (hr := by rw [hbc]; exact hr),
    hget_map _ (fun x => -2 * x) (by rw [hb]; exact hr),
    hget_slice (257 - 2 * k) (by omega), hget_slice 257 (by omega), hget_slice (257 + 2 * k) (by omega),
    wPad_getD hw (by omega), wPad_getD hw (by omega), wPad_getD hw (by omega)]
  have h1 : ((257 - 2 * k + r : ℕ) : ℤ) - 256 = (r + 1 : ℤ) - 2 * (k : ℤ) := by omega
  have h2 : ((257 + r : ℕ) : ℤ) - 256 = (r + 1 : ℤ) := by omega
  have h3 : ((257 + 2 * k + r : ℕ) : ℤ) - 256 = (r + 1 : ℤ) + 2 * (k : ℤ) := by omega
  rw [h1, h2, h3]
  ring

-- Part F4: stencil9_getD, VTrue_d2_eq, and VCert_eq_VTrue bridge

lemma foldl_addList_prop (w : List ℤ) (hw : w.length = 257) :
    ∀ (ps : List (ℕ × ℤ)) (acc : List ℤ), acc.length = 512 →
      (∀ p ∈ ps, p.1 ≤ 128) →
      (ps.foldl (fun a p => addList a (tentStencil p.1 p.2 (wPad w))) acc).length = 512 ∧
      ∀ r < 512, (ps.foldl (fun a p => addList a (tentStencil p.1 p.2 (wPad w))) acc).getD r 0 =
        acc.getD r 0 + (ps.map (fun p =>
          p.2 * (wExt w ((r + 1 : ℤ) - 2 * (p.1 : ℤ)) - 2 * wExt w (r + 1) +
            wExt w ((r + 1 : ℤ) + 2 * (p.1 : ℤ))))).sum
  | [], acc, hacc, _ => ⟨hacc, fun r _ => by simp⟩
  | (k, c) :: ps, acc, hacc, hps => by
    have hk : k ≤ 128 := hps (k, c) (by simp)
    have hps' : ∀ p ∈ ps, p.1 ≤ 128 := fun p hp => hps p (by simp [hp])
    have hts_len : (tentStencil k c (wPad w)).length = 512 :=
      tentStencil_length hk c (wPad_length hw)
    have hnext_len : (addList acc (tentStencil k c (wPad w))).length = 512 := by
      rw [addList_length _ _ (by rw [hacc, hts_len]), hacc]
    have hrec := foldl_addList_prop w hw ps (addList acc (tentStencil k c (wPad w))) hnext_len hps'
    refine ⟨hrec.1, ?_⟩
    intro r hr
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [hrec.2 r hr, addList_getD _ _ (by rw [hacc, hts_len]) (hr := by rw [hacc]; exact hr),
      tentStencil_getD hk c hw hr]
    ring

noncomputable def VTrue (w : List ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 9, cIntList.getD i 0 *
    ∑ l ∈ Finset.range 257, w.getD l 0 *
      (max 0 (2 * (ksTentList.getD i 0 : ℤ) - |(j : ℤ) - (l : ℤ)|) +
       max 0 (2 * (ksTentList.getD i 0 : ℤ) - |(j : ℤ) + (l : ℤ)|))

lemma VTrue_hi (w : List ℤ) {j : ℕ} (hj : 512 ≤ j) : VTrue w j = 0 := by
  unfold VTrue
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hi9 : i < 9 := Finset.mem_range.mp hi
  have hk : ksTentList.getD i 0 ≤ 128 := by
    interval_cases i <;> decide +kernel
  have hzero : (∑ l ∈ Finset.range 257, w.getD l 0 *
      (max 0 (2 * (ksTentList.getD i 0 : ℤ) - |(j : ℤ) - (l : ℤ)|) +
       max 0 (2 * (ksTentList.getD i 0 : ℤ) - |(j : ℤ) + (l : ℤ)|))) = 0 := by
    refine Finset.sum_eq_zero (fun l hl => ?_)
    have hl257 : l < 257 := Finset.mem_range.mp hl
    have h1 : 2 * (ksTentList.getD i 0 : ℤ) ≤ |(j : ℤ) - (l : ℤ)| := by
      have : (l : ℤ) ≤ 256 := by omega
      have : (512 : ℤ) ≤ j := by exact_mod_cast hj
      have : (ksTentList.getD i 0 : ℤ) ≤ 128 := by exact_mod_cast hk
      have hsub : 2 * (ksTentList.getD i 0 : ℤ) ≤ (j : ℤ) - (l : ℤ) := by omega
      exact hsub.trans (le_abs_self _)
    have h2 : 2 * (ksTentList.getD i 0 : ℤ) ≤ |(j : ℤ) + (l : ℤ)| := by
      have : (512 : ℤ) ≤ j := by exact_mod_cast hj
      have : (ksTentList.getD i 0 : ℤ) ≤ 128 := by exact_mod_cast hk
      have hadd : 2 * (ksTentList.getD i 0 : ℤ) ≤ (j : ℤ) + (l : ℤ) := by omega
      exact hadd.trans (le_abs_self _)
    have hm1 : max 0 (2 * (ksTentList.getD i 0 : ℤ) - |(j : ℤ) - (l : ℤ)|) = 0 := max_eq_left (by omega)
    have hm2 : max 0 (2 * (ksTentList.getD i 0 : ℤ) - |(j : ℤ) + (l : ℤ)|) = 0 := max_eq_left (by omega)
    rw [hm1, hm2, add_zero, mul_zero]
  rw [hzero, mul_zero]

lemma VTrue_d2_eq {w : List ℤ} (hw : w.length = 257) {r : ℕ} (hr : r < 512) :
    VTrue w r - 2 * VTrue w (r + 1) + VTrue w (r + 2) = (stencil9 (wPad w)).getD r 0 := by
  have hps : ∀ p ∈ List.zip ksTentList cIntList, p.1 ≤ 128 := by decide +kernel
  have hfold := foldl_addList_prop w hw (List.zip ksTentList cIntList) (List.replicate 512 0)
    (List.length_replicate) hps
  have hst : (stencil9 (wPad w)).getD r 0 =
      ∑ i ∈ Finset.range 9, cIntList.getD i 0 *
        (wExt w ((r + 1 : ℤ) - 2 * (ksTentList.getD i 0 : ℤ)) - 2 * wExt w (r + 1) +
          wExt w ((r + 1 : ℤ) + 2 * (ksTentList.getD i 0 : ℤ))) := by
    change (List.foldl (fun a p => addList a (tentStencil p.1 p.2 (wPad w))) (List.replicate 512 0)
      (List.zip ksTentList cIntList)).getD r 0 = _
    rw [hfold.2 r hr]
    have h0 : (List.replicate 512 (0 : ℤ)).getD r 0 = 0 := by
      rw [list_getD_eq_getElem_zero (by rw [List.length_replicate]; exact hr), List.getElem_replicate]
    rw [h0, zero_add]
    simp only [ksTentList, cIntList, List.zip, List.zipWith, List.map, List.sum_cons, List.sum_nil, add_zero]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp [List.getD]
    ring
  rw [hst]
  unfold VTrue
  have hexp : ∀ i ∈ Finset.range 9,
      cIntList.getD i 0 * (∑ l ∈ Finset.range 257, w.getD l 0 *
        (max 0 (2 * (ksTentList.getD i 0 : ℤ) - |(r : ℤ) - l|) +
         max 0 (2 * (ksTentList.getD i 0 : ℤ) - |(r : ℤ) + l|))) -
      2 * (cIntList.getD i 0 * (∑ l ∈ Finset.range 257, w.getD l 0 *
        (max 0 (2 * (ksTentList.getD i 0 : ℤ) - |((r + 1 : ℕ) : ℤ) - l|) +
         max 0 (2 * (ksTentList.getD i 0 : ℤ) - |((r + 1 : ℕ) : ℤ) + l|)))) +
      cIntList.getD i 0 * (∑ l ∈ Finset.range 257, w.getD l 0 *
        (max 0 (2 * (ksTentList.getD i 0 : ℤ) - |((r + 2 : ℕ) : ℤ) - l|) +
         max 0 (2 * (ksTentList.getD i 0 : ℤ) - |((r + 2 : ℕ) : ℤ) + l|))) =
      cIntList.getD i 0 *
        (wExt w ((r + 1 : ℤ) - 2 * (ksTentList.getD i 0 : ℤ)) - 2 * wExt w (r + 1) +
          wExt w ((r + 1 : ℤ) + 2 * (ksTentList.getD i 0 : ℤ))) := by
    intro i hi
    have hi9 : i < 9 := Finset.mem_range.mp hi
    have hk1 : 1 ≤ (ksTentList.getD i 0 : ℤ) := by
      have : 1 ≤ ksTentList.getD i 0 := by interval_cases i <;> decide +kernel
      exact_mod_cast this
    have hk128 : (ksTentList.getD i 0 : ℤ) ≤ 128 := by
      have : ksTentList.getD i 0 ≤ 128 := by interval_cases i <;> decide +kernel
      exact_mod_cast this
    set k : ℤ := (ksTentList.getD i 0 : ℤ)
    have hI0' := sum_range257_eq_Icc (fun l => w.getD l 0) (fun m => max 0 (2 * k - |(r : ℤ) - m|))
    have hI1' := sum_range257_eq_Icc (fun l => w.getD l 0) (fun m => max 0 (2 * k - |((r + 1 : ℕ) : ℤ) - m|))
    have hI2' := sum_range257_eq_Icc (fun l => w.getD l 0) (fun m => max 0 (2 * k - |((r + 2 : ℕ) : ℤ) - m|))
    have hcomm : ∀ j : ℤ,
        (∑ l ∈ Finset.range 257, w.getD l 0 * (max 0 (2 * k - |j - l|) + max 0 (2 * k - |j + l|))) =
        ∑ l ∈ Finset.range 257, w.getD l 0 * (max 0 (2 * k - |j - (-↑l)|) + max 0 (2 * k - |j - ↑l|)) := by
      intro j; refine Finset.sum_congr rfl (fun l _ => ?_); simp [sub_neg_eq_add, add_comm]
    rw [hcomm r, hcomm ((r + 1 : ℕ) : ℤ), hcomm ((r + 2 : ℕ) : ℤ), hI0', hI1', hI2']
    have hcomb :
        (∑ m ∈ Finset.Icc (-256 : ℤ) 256, wExt w m * max 0 (2 * k - |(r : ℤ) - m|)) -
        2 * (∑ m ∈ Finset.Icc (-256 : ℤ) 256, wExt w m * max 0 (2 * k - |((r + 1 : ℕ) : ℤ) - m|)) +
        ∑ m ∈ Finset.Icc (-256 : ℤ) 256, wExt w m * max 0 (2 * k - |((r + 2 : ℕ) : ℤ) - m|) =
        ∑ m ∈ Finset.Icc (-256 : ℤ) 256, wExt w m *
          ((if (r + 1 : ℤ) - m = 2 * k then 1 else 0) +
           (if (r + 1 : ℤ) - m = -2 * k then 1 else 0) -
           (if (r + 1 : ℤ) - m = 0 then 2 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have h1 : (r : ℤ) - m = ((r + 1 : ℤ) - m) - 1 := by ring
      have h2 : ((r + 1 : ℕ) : ℤ) - m = (r + 1 : ℤ) - m := by push_cast; ring
      have h3 : ((r + 2 : ℕ) : ℤ) - m = ((r + 1 : ℤ) - m) + 1 := by push_cast; ring
      have hd2 := tentZ_d2 ((r + 1 : ℤ) - m) k hk1
      rw [h1, h2, h3]
      linear_combination wExt w m * hd2
    have hwext : ∀ m, (if m = 0 then 2 * w.getD 0 0
        else if 1 ≤ m ∧ m ≤ 256 then w.getD m.toNat 0
        else if -256 ≤ m ∧ m ≤ -1 then w.getD (-m).toNat 0 else 0) = wExt w m := fun _ => rfl
    simp_rw [hwext]
    rw [show ∀ A B C : ℤ, cIntList.getD i 0 * A - 2 * (cIntList.getD i 0 * B) + cIntList.getD i 0 * C =
      cIntList.getD i 0 * (A - 2 * B + C) from fun _ _ _ => by ring, hcomb]
    have hf_hi : ∀ m, 256 < m → wExt w m = 0 := fun m hm => by
      simp [wExt, show m ≠ 0 by omega, show ¬(1 ≤ m ∧ m ≤ 256) by omega, show ¬(-256 ≤ m ∧ m ≤ -1) by omega]
    have hdel1 := sum_Icc_delta (wExt w) hf_hi (2 * k) (r + 1) (by omega)
    have hdel2 := sum_Icc_delta (wExt w) hf_hi (-2 * k) (r + 1) (by omega)
    have hdel0 := sum_Icc_delta (wExt w) hf_hi 0 (r + 1) (by omega)
    have hsplit : (∑ m ∈ Finset.Icc (-256 : ℤ) 256, wExt w m *
          ((if (r + 1 : ℤ) - m = 2 * k then 1 else 0) +
           (if (r + 1 : ℤ) - m = -2 * k then 1 else 0) -
           (if (r + 1 : ℤ) - m = 0 then 2 else 0))) =
        (∑ m ∈ Finset.Icc (-256 : ℤ) 256, wExt w m * (if (r + 1 : ℤ) - m = 2 * k then 1 else 0)) +
        (∑ m ∈ Finset.Icc (-256 : ℤ) 256, wExt w m * (if (r + 1 : ℤ) - m = -2 * k then 1 else 0)) -
        2 * (∑ m ∈ Finset.Icc (-256 : ℤ) 256, wExt w m * (if (r + 1 : ℤ) - m = 0 then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      split_ifs <;> ring
    rw [hsplit, hdel1, hdel2, hdel0]
    have hsub1 : (r + 1 : ℤ) - -2 * k = (r + 1 : ℤ) + 2 * k := by ring
    have hsub2 : (r + 1 : ℤ) - 0 = (r + 1 : ℤ) := by ring
    rw [hsub1, hsub2]
    ring
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => by
    have := hexp i hi
    linarith)

-- Final Part 1: Concrete kernel, V1Cert/V2Cert = VTrue, vFunc, and Q11/Q12/Q22 identities

noncomputable def ksTent (i : ℕ) : ℝ := ((ksTentList.getD i 1 : ℕ) : ℝ) / 1024
noncomputable def lamsTent (i : ℕ) : ℝ := ((lamsIntList.getD i 0 : ℕ) : ℝ) / 10000
noncomputable def K1 (t : ℝ) : ℝ := tentMix 9 ksTent lamsTent t
noncomputable def cCosh : ℝ := (cCoshNum : ℝ) / (cCoshDen : ℝ)

noncomputable def psi (t : ℝ) : ℝ :=
  K1 t - cCosh * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t

noncomputable def w1Vec (j : Fin 257) : ℝ := (w1List.getD j.1 0 : ℝ) / (D_w : ℝ)
noncomputable def w2Vec (j : Fin 257) : ℝ := (w2List.getD j.1 0 : ℝ) / (D_w : ℝ)

noncomputable def vFunc (w : Fin 257 → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin 257, w j * (K1 (x - (j.1 : ℝ) / 1024) + K1 (x + (j.1 : ℝ) / 1024))

lemma ksTent_pos : ∀ i < 9, 0 < ksTent i := by
  intro i hi; unfold ksTent; interval_cases i <;> norm_num [ksTentList]

lemma ksTent_le : ∀ i < 9, ksTent i ≤ 1 / 8 := by
  intro i hi; unfold ksTent; interval_cases i <;> norm_num [ksTentList]

lemma lamsTent_nonneg : ∀ i < 9, 0 ≤ lamsTent i := by
  intro i hi; unfold lamsTent; positivity

lemma sum_lamsTent_eq_one : ∑ i ∈ Finset.range 9, lamsTent i = 1 := by
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [lamsTent, lamsIntList]

lemma lam_tent_grid_eq {i : ℕ} (hi : i < 9) (d : ℤ) :
    lamsTent i * tent (ksTent i) ((d : ℝ) / 1024) =
      ((cIntList.getD i 0 : ℝ) / (denK : ℝ)) * (max 0 (2 * (ksTentList.getD i 0 : ℤ) - |d|) : ℝ) := by
  have hk_get : ksTentList.getD i 1 = ksTentList.getD i 0 := by
    interval_cases i <;> rfl
  have hcoeff : lamsTent i * (256 / ((ksTentList.getD i 0 : ℕ) : ℝ) ^ 2) =
      (cIntList.getD i 0 : ℝ) / (denK : ℝ) := by
    interval_cases i <;> norm_num [lamsTent, lamsIntList, ksTentList, cIntList, denK]
  have hk0_nat : 0 < ksTentList.getD i 0 := by
    interval_cases i <;> decide +kernel
  unfold tent ksTent
  rw [hk_get]
  set k : ℕ := ksTentList.getD i 0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk0_nat
  have hmax : max 0 (1 - |(d : ℝ) / 1024| / (2 * ((k : ℝ) / 1024))) =
      ((max 0 (2 * (k : ℤ) - |d|) : ℤ) : ℝ) / (2 * (k : ℝ)) := by
    have hdiv : |(d : ℝ) / 1024| / (2 * ((k : ℝ) / 1024)) = (|d| : ℝ) / (2 * (k : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]; field_simp
    rw [hdiv]
    rcases le_total (|d| : ℝ) (2 * (k : ℝ)) with hle | hge
    · have h1 : 0 ≤ 1 - (|d| : ℝ) / (2 * (k : ℝ)) := by
        have : (|d| : ℝ) / (2 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 hle
        linarith
      have h2 : (0 : ℤ) ≤ 2 * (k : ℤ) - |d| := by
        have : (|d| : ℝ) ≤ (2 * (k : ℤ) : ℝ) := by exact_mod_cast hle
        have : |d| ≤ 2 * (k : ℤ) := by exact_mod_cast this
        omega
      rw [max_eq_right h1, max_eq_right h2]
      push_cast; field_simp
    · have h1 : 1 - (|d| : ℝ) / (2 * (k : ℝ)) ≤ 0 := by
        have : 1 ≤ (|d| : ℝ) / (2 * (k : ℝ)) := (one_le_div (by positivity)).2 hge
        linarith
      have h2 : 2 * (k : ℤ) - |d| ≤ 0 := by
        have : (2 * (k : ℤ) : ℝ) ≤ (|d| : ℝ) := by exact_mod_cast hge
        have : 2 * (k : ℤ) ≤ |d| := by exact_mod_cast this
        omega
      rw [max_eq_left h1, max_eq_left h2]
      push_cast; ring
  rw [hmax]
  calc lamsTent i * (1 / (2 * ((k : ℝ) / 1024)) * (((max 0 (2 * (k : ℤ) - |d|) : ℤ) : ℝ) / (2 * (k : ℝ))))
      = (lamsTent i * (256 / ((k : ℝ) ^ 2))) * ((max 0 (2 * (k : ℤ) - |d|) : ℤ) : ℝ) := by ring
    _ = ((cIntList.getD i 0 : ℝ) / (denK : ℝ)) * ((max 0 (2 * (k : ℤ) - |d|) : ℤ) : ℝ) := by rw [hcoeff]
    _ = ((cIntList.getD i 0 : ℝ) / (denK : ℝ)) * (max 0 (2 * (k : ℤ) - |d|) : ℝ) := by push_cast; rfl

lemma VCert_bridge (V w : List ℤ) (hw : w.length = 257)
    (htail : V.drop 512 = [0, 0]) (hd2 : checkD2 V (stencil9 (wPad w)) = true) :
    V.length = 514 ∧ ∀ j ≤ 513, V.getD j 0 = VTrue w j := by
  have hchk := checkD2_sound V (stencil9 (wPad w)) hd2
  have hps : ∀ p ∈ List.zip ksTentList cIntList, p.1 ≤ 128 := by decide +kernel
  have hst_len : (stencil9 (wPad w)).length = 512 :=
    (foldl_addList_prop w hw (List.zip ksTentList cIntList) (List.replicate 512 0)
      List.length_replicate hps).1
  have hV_len : V.length = 514 := by omega
  refine ⟨hV_len, ?_⟩
  have h512 : V.getD 512 0 = 0 := by
    rw [list_getD_eq_getElem_zero (by omega)]
    have h0 := congrArg (fun xs : List ℤ => xs.getD 0 0) htail
    have : (V.drop 512).getD 0 0 = 0 := by simpa using h0
    rw [list_getD_eq_getElem_zero (by rw [htail]; simp), List.getElem_drop] at this
    simpa using this
  have h513 : V.getD 513 0 = 0 := by
    rw [list_getD_eq_getElem_zero (by omega)]
    have h1 := congrArg (fun xs : List ℤ => xs.getD 1 0) htail
    have : (V.drop 512).getD 1 0 = 0 := by simpa using h1
    rw [list_getD_eq_getElem_zero (by rw [htail]; simp), List.getElem_drop] at this
    simpa using this
  refine d2_backward_eq (fun j => V.getD j 0) (VTrue w)
    (by rw [h512, VTrue_hi w (by norm_num)]) (by rw [h513, VTrue_hi w (by norm_num)]) ?_
  intro j hj
  rw [hchk.2 j (by omega), VTrue_d2_eq hw hj]

lemma VCert_eq_vFunc (V wList : List ℤ) (wVec : Fin 257 → ℝ)
    (hw_vec : ∀ l : Fin 257, wVec l = (wList.getD l.1 0 : ℝ) / (D_w : ℝ))
    (hV : ∀ j ≤ 513, V.getD j 0 = VTrue wList j)
    {j : ℕ} (hj : j < 257) :
    (V.getD j 0 : ℝ) / ((denK : ℝ) * (D_w : ℝ)) = vFunc wVec ((j : ℝ) / 1024) := by
  have hdenK0 : (denK : ℝ) ≠ 0 := by norm_num [denK]
  have hDw0 : (D_w : ℝ) ≠ 0 := by norm_num [D_w]
  rw [hV j (by omega)]
  unfold VTrue vFunc K1 tentMix
  push_cast
  have hterm : ∀ i ∈ Finset.range 9,
      ((cIntList.getD i 0 : ℝ) * ∑ x ∈ Finset.range 257, (wList.getD x 0 : ℝ) *
        (max (0 : ℝ) (2 * ((ksTentList.getD i 0 : ℕ) : ℝ) - |(j : ℝ) - (x : ℝ)|) +
         max (0 : ℝ) (2 * ((ksTentList.getD i 0 : ℕ) : ℝ) - |(j : ℝ) + (x : ℝ)|))) / ((denK : ℝ) * (D_w : ℝ)) =
      ∑ x ∈ Finset.range 257,
        (wList.getD x 0 : ℝ) / (D_w : ℝ) * (lamsTent i * tent (ksTent i) ((j : ℝ) / 1024 - (x : ℝ) / 1024) +
          lamsTent i * tent (ksTent i) ((j : ℝ) / 1024 + (x : ℝ) / 1024)) := by
    intro i hi
    have hi9 : i < 9 := Finset.mem_range.mp hi
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have h1 := lam_tent_grid_eq hi9 ((j : ℤ) - (l : ℤ))
    have h2 := lam_tent_grid_eq hi9 ((j : ℤ) + (l : ℤ))
    have hd1 : (((j : ℤ) - (l : ℤ) : ℤ) : ℝ) / 1024 = (j : ℝ) / 1024 - (l : ℝ) / 1024 := by push_cast; ring
    have hd2 : (((j : ℤ) + (l : ℤ) : ℤ) : ℝ) / 1024 = (j : ℝ) / 1024 + (l : ℝ) / 1024 := by push_cast; ring
    rw [hd1] at h1; rw [hd2] at h2
    push_cast [Int.cast_max, Int.cast_abs] at h1 h2
    have hmul : (cIntList.getD i 0 : ℝ) * ((wList.getD l 0 : ℝ) *
        (max 0 (2 * ((ksTentList.getD i 0 : ℕ) : ℝ) - |(j : ℝ) - (l : ℝ)|) +
         max 0 (2 * ((ksTentList.getD i 0 : ℕ) : ℝ) - |(j : ℝ) + (l : ℝ)|))) / ((denK : ℝ) * (D_w : ℝ)) =
        ((wList.getD l 0 : ℝ) / (D_w : ℝ)) *
          (((cIntList.getD i 0 : ℝ) / (denK : ℝ)) * max 0 (2 * ((ksTentList.getD i 0 : ℕ) : ℝ) - |(j : ℝ) - (l : ℝ)|) +
           ((cIntList.getD i 0 : ℝ) / (denK : ℝ)) * max 0 (2 * ((ksTentList.getD i 0 : ℕ) : ℝ) - |(j : ℝ) + (l : ℝ)|)) := by
      field_simp
    rw [hmul, ← h1, ← h2]
  rw [Finset.sum_div, Finset.sum_congr rfl hterm, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← hw_vec l, ← Finset.sum_add_distrib, Finset.mul_sum]

lemma dotOverlap_vFunc_eq (wA_list V_list : List ℤ) (wA wB : Fin 257 → ℝ)
    (hwA_len : wA_list.length = 257) (hV_len : V_list.length = 514)
    (hwA_vec : ∀ j : Fin 257, wA j = (wA_list.getD j.1 0 : ℝ) / (D_w : ℝ))
    (hV_func : ∀ j < 257, (V_list.getD j 0 : ℝ) / ((denK : ℝ) * (D_w : ℝ)) = vFunc wB ((j : ℝ) / 1024)) :
    (dotOverlap wA_list (V_list.take 257) : ℝ) / (D_Q_int : ℝ) =
      ∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, ∑ k : Fin 257, wA j * wB k *
        (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) +
         tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024)) := by
  have htake_len : (V_list.take 257).length = 257 := by rw [List.length_take, hV_len]; omega
  rw [dotOverlap_eq_sum wA_list (V_list.take 257) 257 hwA_len htake_len]
  push_cast [D_Q_int]
  rw [Finset.sum_div]
  have hleft : (∑ j : Fin 257, (wA_list.getD j.1 0 : ℝ) * ((V_list.take 257).getD j.1 0 : ℝ) / ((denK : ℝ) * (D_w : ℝ) * (D_w : ℝ))) =
      ∑ j : Fin 257, wA j * vFunc wB ((j.1 : ℝ) / 1024) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hget : (V_list.take 257).getD j.1 0 = V_list.getD j.1 0 := by
      rw [list_getD_eq_getElem_zero (by rw [htake_len]; exact j.2),
          List.getElem_take, list_getD_eq_getElem_zero (by rw [hV_len]; omega)]
    rw [hget, hwA_vec j, ← hV_func j.1 j.2]
    have hdenK0 : (denK : ℝ) ≠ 0 := by norm_num [denK]
    have hDw0 : (D_w : ℝ) ≠ 0 := by norm_num [D_w]
    field_simp
  rw [hleft]
  have hterm : ∀ j : Fin 257, wA j * vFunc wB ((j.1 : ℝ) / 1024) =
      ∑ i ∈ Finset.range 9, lamsTent i * ∑ k : Fin 257, wA j * wB k *
        (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) +
         tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024)) := by
    intro j
    unfold vFunc K1 tentMix
    rw [Finset.mul_sum]
    have hswap : (∑ k : Fin 257, wA j * (wB k *
        (∑ i ∈ Finset.range 9, lamsTent i * tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) +
         ∑ i ∈ Finset.range 9, lamsTent i * tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024)))) =
        ∑ k : Fin 257, ∑ i ∈ Finset.range 9, lamsTent i * (wA j * wB k *
          (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) +
           tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024))) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => by rw [← Finset.mul_sum])
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]

lemma Q11_eq : (Q11_int : ℝ) / (D_Q_int : ℝ) =
    ∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, ∑ k : Fin 257, w1Vec j * w1Vec k *
      (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) +
       tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024)) :=
  dotOverlap_vFunc_eq w1List V1Cert w1Vec w1Vec w1List_len
    (VCert_bridge V1Cert w1List w1List_len V1Cert_tail V1Cert_d2_ok).1 (fun _ => rfl)
    (fun _ hj => VCert_eq_vFunc V1Cert w1List w1Vec (fun _ => rfl)
      (VCert_bridge V1Cert w1List w1List_len V1Cert_tail V1Cert_d2_ok).2 hj)

lemma Q12_eq : (Q12_int : ℝ) / (D_Q_int : ℝ) =
    ∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, ∑ k : Fin 257, w1Vec j * w2Vec k *
      (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) +
       tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024)) :=
  dotOverlap_vFunc_eq w1List V2Cert w1Vec w2Vec w1List_len
    (VCert_bridge V2Cert w2List w2List_len V2Cert_tail V2Cert_d2_ok).1 (fun _ => rfl)
    (fun _ hj => VCert_eq_vFunc V2Cert w2List w2Vec (fun _ => rfl)
      (VCert_bridge V2Cert w2List w2List_len V2Cert_tail V2Cert_d2_ok).2 hj)

lemma Q22_eq : (Q22_int : ℝ) / (D_Q_int : ℝ) =
    ∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, ∑ k : Fin 257, w2Vec j * w2Vec k *
      (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) +
       tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024)) :=
  dotOverlap_vFunc_eq w2List V2Cert w2Vec w2Vec w2List_len
    (VCert_bridge V2Cert w2List w2List_len V2Cert_tail V2Cert_d2_ok).1 (fun _ => rfl)
    (fun _ hj => VCert_eq_vFunc V2Cert w2List w2Vec (fun _ => rfl)
      (VCert_bridge V2Cert w2List w2List_len V2Cert_tail V2Cert_d2_ok).2 hj)

-- Final Part 2: Exponential bounds, checkV1Ge/checkV2Ge soundness, and grid-to-interval lifting

lemma eHiList_len : eHiList.length = 257 := by decide +kernel
lemma eLoList_len : eLoList.length = 257 := by decide +kernel
lemma eInvHiList_len : eInvHiList.length = 257 := by decide +kernel
lemma eInvLoList_len : eInvLoList.length = 257 := by decide +kernel
lemma sqHiList_len : sqHiList.length = 11 := by decide +kernel
lemma sqLoList_len : sqLoList.length = 11 := by decide +kernel
lemma sqnHiList_len : sqnHiList.length = 11 := by decide +kernel
lemma sqnLoList_len : sqnLoList.length = 11 := by decide +kernel

lemma sum_range10_taylor (x : ℝ) :
    ∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
        x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 := by
  have hf0 : Nat.factorial 0 = 1 := by decide
  have hf1 : Nat.factorial 1 = 1 := by decide
  have hf2 : Nat.factorial 2 = 2 := by decide
  have hf3 : Nat.factorial 3 = 6 := by decide
  have hf4 : Nat.factorial 4 = 24 := by decide
  have hf5 : Nat.factorial 5 = 120 := by decide
  have hf6 : Nat.factorial 6 = 720 := by decide
  have hf7 : Nat.factorial 7 = 5040 := by decide
  have hf8 : Nat.factorial 8 = 40320 := by decide
  have hf9 : Nat.factorial 9 = 362880 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
  push_cast
  ring

lemma h10fac_val : (Nat.factorial 10 * 10 : ℕ) = 36288000 := by decide

lemma exp_1_64_bounds :
    (r_lo_num : ℝ) / (D15_nat : ℝ) ≤ Real.exp (1 / 64) ∧
      Real.exp (1 / 64) ≤ (r_hi_num : ℝ) / (D15_nat : ℝ) := by
  refine exp_bracket_of_taylor (by norm_num) ?_ ?_
  · rw [sum_range10_taylor, h10fac_val]; norm_num [r_lo_num, D15_nat]
  · rw [sum_range10_taylor, h10fac_val]; norm_num [r_hi_num, D15_nat]

lemma exp_neg_1_64_bounds :
    (rn_lo_num : ℝ) / (D15_nat : ℝ) ≤ Real.exp (-1 / 64) ∧
      Real.exp (-1 / 64) ≤ (rn_hi_num : ℝ) / (D15_nat : ℝ) := by
  refine exp_bracket_of_taylor (by norm_num) ?_ ?_
  · rw [sum_range10_taylor, h10fac_val]; norm_num [rn_lo_num, D15_nat]
  · rw [sum_range10_taylor, h10fac_val]; norm_num [rn_hi_num, D15_nat]

lemma eHiList_0 : eHiList.getD 0 0 = D12_nat := by decide +kernel
lemma eLoList_0 : eLoList.getD 0 0 = D12_nat := by decide +kernel
lemma eInvHiList_0 : eInvHiList.getD 0 0 = D12_nat := by decide +kernel
lemma eInvLoList_0 : eInvLoList.getD 0 0 = D12_nat := by decide +kernel

lemma eHi_bound {j : ℕ} (hj : j < 257) :
    Real.exp ((j : ℝ) / 64) ≤ (eHiList.getD j 0 : ℝ) / (D12 : ℝ) := by
  have h := checkMulHi_sound r_hi_num D15_nat D12_nat (by norm_num [D15_nat])
    (by norm_num [D12_nat]) (Real.exp (1 / 64)) exp_1_64_bounds.2 (Real.exp_pos _).le
    eHiList j 1 (by rw [eHiList_len]; exact hj) (by norm_num)
    (by rw [eHiList_0]; norm_num [D12_nat]) eHi_steps_ok
  rw [one_mul, ← Real.exp_nat_mul, show (j : ℝ) * (1 / 64) = (j : ℝ) / 64 by ring] at h
  simpa [D12, D12_nat] using h

lemma eLo_bound {j : ℕ} (hj : j < 257) :
    (eLoList.getD j 0 : ℝ) / (D12 : ℝ) ≤ Real.exp ((j : ℝ) / 64) := by
  have h := checkMulLo_sound r_lo_num D15_nat D12_nat (by norm_num [D15_nat])
    (by norm_num [D12_nat]) (Real.exp (1 / 64)) exp_1_64_bounds.1
    eLoList j 1 (by rw [eLoList_len]; exact hj) (by rw [eLoList_0]; norm_num [D12_nat]) eLo_steps_ok
  rw [one_mul, ← Real.exp_nat_mul, show (j : ℝ) * (1 / 64) = (j : ℝ) / 64 by ring] at h
  simpa [D12, D12_nat] using h

lemma eInvHi_bound {j : ℕ} (hj : j < 257) :
    Real.exp (-((j : ℝ) / 64)) ≤ (eInvHiList.getD j 0 : ℝ) / (D12 : ℝ) := by
  have h := checkMulHi_sound rn_hi_num D15_nat D12_nat (by norm_num [D15_nat])
    (by norm_num [D12_nat]) (Real.exp (-1 / 64)) exp_neg_1_64_bounds.2 (Real.exp_pos _).le
    eInvHiList j 1 (by rw [eInvHiList_len]; exact hj) (by norm_num)
    (by rw [eInvHiList_0]; norm_num [D12_nat]) eInvHi_steps_ok
  rw [one_mul, ← Real.exp_nat_mul, show (j : ℝ) * (-1 / 64) = -((j : ℝ) / 64) by ring] at h
  simpa [D12, D12_nat] using h

lemma eInvLo_bound {j : ℕ} (hj : j < 257) :
    (eInvLoList.getD j 0 : ℝ) / (D12 : ℝ) ≤ Real.exp (-((j : ℝ) / 64)) := by
  have h := checkMulLo_sound rn_lo_num D15_nat D12_nat (by norm_num [D15_nat])
    (by norm_num [D12_nat]) (Real.exp (-1 / 64)) exp_neg_1_64_bounds.1
    eInvLoList j 1 (by rw [eInvLoList_len]; exact hj) (by rw [eInvLoList_0]; norm_num [D12_nat]) eInvLo_steps_ok
  rw [one_mul, ← Real.exp_nat_mul, show (j : ℝ) * (-1 / 64) = -((j : ℝ) / 64) by ring] at h
  simpa [D12, D12_nat] using h

lemma sq_exp8_bounds :
    (sqLoList.getD 9 0 : ℝ) / (D12 : ℝ) ≤ Real.exp 8 ∧
    Real.exp 8 ≤ (sqHiList.getD 9 0 : ℝ) / (D12 : ℝ) ∧
    (sqnLoList.getD 9 0 : ℝ) / (D12 : ℝ) ≤ Real.exp (-8) ∧
    Real.exp (-8) ≤ (sqnHiList.getD 9 0 : ℝ) / (D12 : ℝ) := by
  have h1 := checkSqLo_sound D12_nat (by norm_num [D12_nat]) sqLoList 9 (Real.exp (1 / 64))
    (by rw [sqLoList_len]; omega)
    (le_trans (by norm_num [sqLoList, D12_nat, r_lo_num, D15_nat]) exp_1_64_bounds.1) sqLo_steps_ok
  have h2 := checkSqHi_sound D12_nat (by norm_num [D12_nat]) sqHiList 9 (Real.exp (1 / 64))
    (by rw [sqHiList_len]; omega) (Real.exp_pos _).le
    (le_trans exp_1_64_bounds.2 (by norm_num [sqHiList, D12_nat, r_hi_num, D15_nat])) sqHi_steps_ok
  have h3 := checkSqLo_sound D12_nat (by norm_num [D12_nat]) sqnLoList 9 (Real.exp (-1 / 64))
    (by rw [sqnLoList_len]; omega)
    (le_trans (by norm_num [sqnLoList, D12_nat, rn_lo_num, D15_nat]) exp_neg_1_64_bounds.1) sqnLo_steps_ok
  have h4 := checkSqHi_sound D12_nat (by norm_num [D12_nat]) sqnHiList 9 (Real.exp (-1 / 64))
    (by rw [sqnHiList_len]; omega) (Real.exp_pos _).le
    (le_trans exp_neg_1_64_bounds.2 (by norm_num [sqnHiList, D12_nat, rn_hi_num, D15_nat])) sqnHi_steps_ok
  rw [← Real.exp_nat_mul] at h1 h2 h3 h4
  norm_num [D12, D12_nat] at h1 h2 h3 h4 ⊢
  exact ⟨h1, h2, h3, h4⟩

lemma sq_exp16_bounds :
    Real.exp 16 ≤ (sqHiList.getD 10 0 : ℝ) / (D12 : ℝ) ∧
    (sqnLoList.getD 10 0 : ℝ) / (D12 : ℝ) ≤ Real.exp (-16) := by
  have h2 := checkSqHi_sound D12_nat (by norm_num [D12_nat]) sqHiList 10 (Real.exp (1 / 64))
    (by rw [sqHiList_len]; omega) (Real.exp_pos _).le
    (le_trans exp_1_64_bounds.2 (by norm_num [sqHiList, D12_nat, r_hi_num, D15_nat])) sqHi_steps_ok
  have h3 := checkSqLo_sound D12_nat (by norm_num [D12_nat]) sqnLoList 10 (Real.exp (-1 / 64))
    (by rw [sqnLoList_len]; omega)
    (le_trans (by norm_num [sqnLoList, D12_nat, rn_lo_num, D15_nat]) exp_neg_1_64_bounds.1) sqnLo_steps_ok
  rw [← Real.exp_nat_mul] at h2 h3
  norm_num [D12, D12_nat] at h2 h3 ⊢
  exact ⟨h2, h3⟩

lemma checkV1Ge_sound (m1n m1d denKDw : ℤ) :
    ∀ (l : List ℤ) (j : ℕ), j < l.length → checkV1Ge m1n m1d denKDw l = true →
      m1n * denKDw ≤ l.getD j 0 * m1d
  | [], _, hj, _ => by simp at hj
  | v :: _, 0, _, h => by
    simp only [checkV1Ge, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | _ :: vs, j + 1, hj, h => by
    simp only [checkV1Ge, Bool.and_eq_true, decide_eq_true_eq] at h
    exact checkV1Ge_sound m1n m1d denKDw vs j (by simpa using Nat.lt_of_succ_lt_succ hj) h.2

lemma checkV2Ge_sound (denKDw D12_i : ℤ) :
    ∀ (l : List ℤ) (eh eih : List ℕ) (j : ℕ), j < l.length → l.length = eh.length → l.length = eih.length →
      checkV2Ge denKDw D12_i l eh eih = true →
      ((eh.getD j 0 + eih.getD j 0 : ℕ) : ℤ) * denKDw ≤ l.getD j 0 * (2 * D12_i)
  | [], _, _, _, hj, _, _, _ => by simp at hj
  | _ :: _, [], _, _, _, h1, _, _ => by simp at h1
  | _ :: _, _, [], _, _, _, h2, _ => by simp at h2
  | v :: _, eh0 :: _, eih0 :: _, 0, _, _, _, h => by
    simp only [checkV2Ge, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | _ :: vs, _ :: ehs, _ :: eihs, j + 1, hj, h1, h2, h => by
    simp only [checkV2Ge, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons] at h1 h2
    exact checkV2Ge_sound denKDw D12_i vs ehs eihs j
      (by simpa using Nat.lt_of_succ_lt_succ hj) (by omega) (by omega) h.2

lemma vFunc_w1_grid {j : ℕ} (hj : j < 257) :
    (m1_num : ℝ) / (m1_den : ℝ) ≤ vFunc w1Vec ((j : ℝ) / 1024) := by
  have hbr := (VCert_bridge V1Cert w1List w1List_len V1Cert_tail V1Cert_d2_ok)
  have htake : (V1Cert.take 257).length = 257 := by rw [List.length_take, hbr.1]; omega
  have hchk := checkV1Ge_sound m1_num m1_den (denK * D_w) (V1Cert.take 257) j (by rw [htake]; exact hj) V1Cert_ge_m1
  have hget : (V1Cert.take 257).getD j 0 = V1Cert.getD j 0 := by
    rw [list_getD_eq_getElem_zero (by rw [htake]; exact hj), List.getElem_take,
      list_getD_eq_getElem_zero (by rw [hbr.1]; omega)]
  rw [hget] at hchk
  have hR : (m1_num : ℝ) * ((denK : ℝ) * (D_w : ℝ)) ≤ (V1Cert.getD j 0 : ℝ) * (m1_den : ℝ) := by
    exact_mod_cast hchk
  have hv := VCert_eq_vFunc V1Cert w1List w1Vec (fun _ => rfl) hbr.2 hj
  rw [← hv, div_le_div_iff₀ (by norm_num [m1_den]) (by norm_num [denK, D_w])]
  exact hR

lemma vFunc_w2_grid {j : ℕ} (hj : j < 257) :
    Real.cosh (16 * ((j : ℝ) / 1024)) ≤ vFunc w2Vec ((j : ℝ) / 1024) := by
  have hbr := (VCert_bridge V2Cert w2List w2List_len V2Cert_tail V2Cert_d2_ok)
  have htake : (V2Cert.take 257).length = 257 := by rw [List.length_take, hbr.1]; omega
  have hchk := checkV2Ge_sound (denK * D_w) D12 (V2Cert.take 257) eHiList eInvHiList j
    (by rw [htake]; exact hj) (by rw [htake, eHiList_len]) (by rw [htake, eInvHiList_len]) V2Cert_ge_cosh
  have hget : (V2Cert.take 257).getD j 0 = V2Cert.getD j 0 := by
    rw [list_getD_eq_getElem_zero (by rw [htake]; exact hj), List.getElem_take,
      list_getD_eq_getElem_zero (by rw [hbr.1]; omega)]
  rw [hget] at hchk
  have hR : ((eHiList.getD j 0 : ℝ) + (eInvHiList.getD j 0 : ℝ)) * ((denK : ℝ) * (D_w : ℝ)) ≤
      (V2Cert.getD j 0 : ℝ) * (2 * (D12 : ℝ)) := by exact_mod_cast hchk
  have hv := VCert_eq_vFunc V2Cert w2List w2Vec (fun _ => rfl) hbr.2 hj
  have hcosh : Real.cosh (16 * ((j : ℝ) / 1024)) ≤
      ((eHiList.getD j 0 : ℝ) + (eInvHiList.getD j 0 : ℝ)) / (2 * (D12 : ℝ)) := by
    rw [show 16 * ((j : ℝ) / 1024) = (j : ℝ) / 64 by ring, Real.cosh_eq]
    have h1 := eHi_bound hj
    have h2 := eInvHi_bound hj
    linarith [show ((eHiList.getD j 0 : ℝ) + (eInvHiList.getD j 0 : ℝ)) / (2 * (D12 : ℝ)) =
      ((eHiList.getD j 0 : ℝ) / (D12 : ℝ) + (eInvHiList.getD j 0 : ℝ) / (D12 : ℝ)) / 2 by ring]
  refine hcosh.trans ?_
  rw [← hv, div_le_div_iff₀ (by norm_num [D12]) (by norm_num [denK, D_w])]
  exact hR

lemma K1_even (s : ℝ) : K1 (-s) = K1 s := by
  unfold K1 tentMix
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tent_even]

lemma vFunc_even (w : Fin 257 → ℝ) (x : ℝ) : vFunc w (-x) = vFunc w x := by
  unfold vFunc
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h1 : K1 (-x - (j.1 : ℝ) / 1024) = K1 (x + (j.1 : ℝ) / 1024) := by
    rw [show -x - (j.1 : ℝ) / 1024 = -(x + (j.1 : ℝ) / 1024) by ring, K1_even]
  have h2 : K1 (-x + (j.1 : ℝ) / 1024) = K1 (x - (j.1 : ℝ) / 1024) := by
    rw [show -x + (j.1 : ℝ) / 1024 = -(x - (j.1 : ℝ) / 1024) by ring, K1_even]
  rw [h1, h2, add_comm]

lemma vFunc_affine_on_grid (w : Fin 257 → ℝ) (j : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    vFunc w ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024)) =
      (1 - t) * vFunc w ((j : ℝ) / 1024) + t * vFunc w (((j + 1 : ℕ) : ℝ) / 1024) := by
  unfold vFunc K1 tentMix
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hsub : ∀ i ∈ Finset.range 9,
      tent (ksTent i) ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024) - (l.1 : ℝ) / 1024) +
      tent (ksTent i) ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024) + (l.1 : ℝ) / 1024) =
      (1 - t) * (tent (ksTent i) ((j : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
        tent (ksTent i) ((j : ℝ) / 1024 + (l.1 : ℝ) / 1024)) +
      t * (tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
        tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 + (l.1 : ℝ) / 1024)) := by
    intro i hi
    have hi9 : i < 9 := Finset.mem_range.mp hi
    have hk1 : 1 ≤ ksTentList.getD i 1 := by interval_cases i <;> norm_num [ksTentList]
    have ha1 := tent_affine_on_grid (ksTentList.getD i 1) hk1 (l.1 : ℤ) (j : ℤ) ht0 ht1
    have ha2 := tent_affine_on_grid (ksTentList.getD i 1) hk1 (-(l.1 : ℤ)) (j : ℤ) ht0 ht1
    unfold tent ksTent
    push_cast at ha1 ha2 ⊢
    have hL1 : ((1 - t) * ((j : ℝ) / 1024) + t * (((j : ℝ) + 1) / 1024) - (l.1 : ℝ) / 1024) =
        (1 - t) * (((j : ℝ) - (l.1 : ℝ)) / 1024) + t * (((j : ℝ) + 1 - (l.1 : ℝ)) / 1024) := by ring
    have hL2 : ((1 - t) * ((j : ℝ) / 1024) + t * (((j : ℝ) + 1) / 1024) + (l.1 : ℝ) / 1024) =
        (1 - t) * (((j : ℝ) - -(l.1 : ℝ)) / 1024) + t * (((j : ℝ) + 1 - -(l.1 : ℝ)) / 1024) := by ring
    have hR1 : (j : ℝ) / 1024 - (l.1 : ℝ) / 1024 = ((j : ℝ) - (l.1 : ℝ)) / 1024 := by ring
    have hR2 : ((j : ℝ) + 1) / 1024 - (l.1 : ℝ) / 1024 = ((j : ℝ) + 1 - (l.1 : ℝ)) / 1024 := by ring
    have hR3 : (j : ℝ) / 1024 + (l.1 : ℝ) / 1024 = ((j : ℝ) - -(l.1 : ℝ)) / 1024 := by ring
    have hR4 : ((j : ℝ) + 1) / 1024 + (l.1 : ℝ) / 1024 = ((j : ℝ) + 1 - -(l.1 : ℝ)) / 1024 := by ring
    rw [hL1, hL2, hR1, hR2, hR3, hR4]
    linarith
  have hsum : (∑ i ∈ Finset.range 9, lamsTent i *
      (tent (ksTent i) ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024) - (l.1 : ℝ) / 1024) +
       tent (ksTent i) ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024) + (l.1 : ℝ) / 1024))) =
      (1 - t) * (∑ i ∈ Finset.range 9, lamsTent i *
        (tent (ksTent i) ((j : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
         tent (ksTent i) ((j : ℝ) / 1024 + (l.1 : ℝ) / 1024))) +
      t * (∑ i ∈ Finset.range 9, lamsTent i *
        (tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
         tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 + (l.1 : ℝ) / 1024))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hsub i hi]; ring
  have hw_eq : ∑ i ∈ Finset.range 9, w l * (lamsTent i *
      tent (ksTent i) ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024) - (l.1 : ℝ) / 1024) +
      lamsTent i * tent (ksTent i) ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024) + (l.1 : ℝ) / 1024)) =
      w l * ∑ i ∈ Finset.range 9, lamsTent i *
      (tent (ksTent i) ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024) - (l.1 : ℝ) / 1024) +
       tent (ksTent i) ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024) + (l.1 : ℝ) / 1024)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have hw0 : (∑ i ∈ Finset.range 9, ((1 - t) * (w l * (lamsTent i * tent (ksTent i) ((j : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
        lamsTent i * tent (ksTent i) ((j : ℝ) / 1024 + (l.1 : ℝ) / 1024))) +
      t * (w l * (lamsTent i * tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
        lamsTent i * tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 + (l.1 : ℝ) / 1024))))) =
      w l * ((1 - t) * ∑ i ∈ Finset.range 9, lamsTent i *
        (tent (ksTent i) ((j : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
         tent (ksTent i) ((j : ℝ) / 1024 + (l.1 : ℝ) / 1024)) +
      t * ∑ i ∈ Finset.range 9, lamsTent i *
        (tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
         tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 + (l.1 : ℝ) / 1024))) := by
    rw [Finset.sum_add_distrib]
    have hA : (∑ i ∈ Finset.range 9, (1 - t) * (w l * (lamsTent i * tent (ksTent i) ((j : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
        lamsTent i * tent (ksTent i) ((j : ℝ) / 1024 + (l.1 : ℝ) / 1024)))) =
        w l * ((1 - t) * ∑ i ∈ Finset.range 9, lamsTent i *
          (tent (ksTent i) ((j : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
           tent (ksTent i) ((j : ℝ) / 1024 + (l.1 : ℝ) / 1024))) := by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    have hB : (∑ i ∈ Finset.range 9, t * (w l * (lamsTent i * tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
        lamsTent i * tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 + (l.1 : ℝ) / 1024)))) =
        w l * (t * ∑ i ∈ Finset.range 9, lamsTent i *
          (tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 - (l.1 : ℝ) / 1024) +
           tent (ksTent i) (((j + 1 : ℕ) : ℝ) / 1024 + (l.1 : ℝ) / 1024))) := by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hA, hB, ← mul_add]
  rw [hw_eq, hw0, hsum]

lemma grid_decomp {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    ∃ j : ℕ, j < 256 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024) = y := by
  let n : ℕ := ⌊1024 * y⌋₊
  by_cases hn : n ≤ 255
  · refine ⟨n, by omega, 1024 * y - (n : ℝ), ?_, ?_, ?_⟩
    · linarith [Nat.floor_le (by positivity : 0 ≤ 1024 * y)]
    · linarith [Nat.lt_floor_add_one (1024 * y)]
    · push_cast; ring
  · have h256 : 256 ≤ (n : ℝ) := by exact_mod_cast (by omega : 256 ≤ n)
    have hfl := Nat.floor_le (by positivity : 0 ≤ 1024 * y)
    have hy256 : 1024 * y = 256 := by linarith
    refine ⟨255, by omega, 1, by norm_num, by norm_num, ?_⟩
    push_cast; linarith

lemma vFunc_w1_ge_m1 : ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
    (m1_num : ℝ) / (m1_den : ℝ) ≤ vFunc w1Vec x := by
  intro x hx
  have hy_eq : vFunc w1Vec x = vFunc w1Vec |x| := by
    rcases le_total x 0 with hx0 | hx0
    · rw [abs_of_nonpos hx0, vFunc_even]
    · rw [abs_of_nonneg hx0]
  have hy0 : 0 ≤ |x| := abs_nonneg x
  have hy1 : |x| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  rcases grid_decomp hy0 hy1 with ⟨j, hj, t, ht0, ht1, hxy⟩
  rw [hy_eq, ← hxy, vFunc_affine_on_grid w1Vec j ht0 ht1]
  have hL := vFunc_w1_grid (by omega : j < 257)
  have hR := vFunc_w1_grid (by omega : j + 1 < 257)
  nlinarith

lemma vFunc_w2_ge_cosh : ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
    Real.cosh (16 * x) ≤ vFunc w2Vec x := by
  intro x hx
  have hce : Real.cosh (16 * x) = Real.cosh (16 * |x|) := by
    rw [← Real.cosh_abs (16 * x), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
  have hy_eq : vFunc w2Vec x = vFunc w2Vec |x| := by
    rcases le_total x 0 with hx0 | hx0
    · rw [abs_of_nonpos hx0, vFunc_even]
    · rw [abs_of_nonneg hx0]
  have hy0 : 0 ≤ |x| := abs_nonneg x
  have hy1 : |x| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  rcases grid_decomp hy0 hy1 with ⟨j, hj, t, ht0, ht1, hxy⟩
  rw [hce, hy_eq, ← hxy, vFunc_affine_on_grid w2Vec j ht0 ht1]
  set a : ℝ := 16 * ((j : ℝ) / 1024)
  set b : ℝ := 16 * (((j + 1 : ℕ) : ℝ) / 1024)
  set u : ℝ := 16 * ((1 - t) * ((j : ℝ) / 1024) + t * (((j + 1 : ℕ) : ℝ) / 1024))
  have hab : a < b := by dsimp [a, b]; push_cast; linarith
  have ha_le : a ≤ u := by
    have hdiff : u - a = t * (16 / 1024) := by dsimp [a, u]; push_cast; ring
    linarith [mul_nonneg ht0 (by norm_num : (0 : ℝ) ≤ 16 / 1024)]
  have hu_le : u ≤ b := by
    have hdiff : b - u = (1 - t) * (16 / 1024) := by dsimp [b, u]; push_cast; ring
    linarith [mul_nonneg (sub_nonneg.mpr ht1) (by norm_num : (0 : ℝ) ≤ 16 / 1024)]
  have hseg := cosh_le_seg a b u ha_le hu_le hab
  have hw1 : (b - u) / (b - a) = 1 - t := by
    dsimp [a, b, u]; push_cast; field_simp; ring
  have hw2 : (u - a) / (b - a) = t := by
    dsimp [a, b, u]; push_cast; field_simp; ring
  rw [hw1, hw2] at hseg
  have hL := vFunc_w2_grid (by omega : j < 257)
  have hR := vFunc_w2_grid (by omega : j + 1 < 257)
  exact hseg.trans (add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left hR ht0))

-- Final Part 3: psi bounds, 2-witness Bessel combination, and C1a >= 131 / 100

lemma psi_supp {t : ℝ} (ht : 1 / 2 < |t|) : psi t = 0 := by
  unfold psi K1
  have hn : t ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    simp only [Set.mem_Icc, not_and, not_le]
    intro _
    rcases le_or_gt 0 t with h1 | h1
    · rwa [abs_of_nonneg h1] at ht
    · rw [abs_of_neg h1] at ht; linarith
  rw [tentMix_supp ksTent_pos ksTent_le ht, Set.indicator_of_notMem hn, mul_zero, sub_zero]

lemma psi_integrable : Integrable psi := by
  have hind : Integrable (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s))) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).integrableOn_Icc.integrable_indicator
      measurableSet_Icc
  exact (tentMix_integrable ksTent_pos).sub (hind.const_mul cCosh)

lemma psi_sq_integrable : Integrable (fun t => psi t ^ 2) := by
  have heq : (fun t => psi t ^ 2) = Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun t => psi t ^ 2) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hlt : 1 / 2 < |t| := by
        simp only [Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1; exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      rw [psi_supp hlt, sq, mul_zero]
  have h1 : Integrable (fun t => K1 t ^ 2) := tentMix_sq_integrable ksTent_pos ksTent_le
  have h2 : Integrable (fun t => (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) ^ 2) := by
    have hp : (fun t => (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) ^ 2) =
        Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s) ^ 2) := by
      ext t; simp only [Set.indicator_apply]; split_ifs <;> simp
    rw [hp]
    exact ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2).integrableOn_Icc.integrable_indicator
      measurableSet_Icc
  have h3 : Integrable (fun t => K1 t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) := by
    have hb : ∀ t, ‖Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t‖ ≤ Real.cosh 8 := by
      intro t
      by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (Real.cosh_pos _).le]
        apply cosh_le_cosh_of_abs_le
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
        linarith [abs_le.mpr ⟨by linarith [ht.1], ht.2⟩]
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact (Real.cosh_pos 8).le
    exact (tentMix_integrable ksTent_pos).mul_bdd
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).measurable.indicator
        measurableSet_Icc).aestronglyMeasurable
      (ae_of_all _ hb)
  have hexp : (fun t => psi t ^ 2) = fun t => K1 t ^ 2 - 2 * cCosh * (K1 t *
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) +
      cCosh ^ 2 * (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) ^ 2 := by
    ext t; unfold psi; ring
  rw [hexp]
  exact (h1.sub (h3.const_mul (2 * cCosh))).add (h2.const_mul (cCosh ^ 2))

lemma integral_K1_sq_eq : ∫ t, K1 t ^ 2 = (K1_sq_num : ℝ) / (K1_sq_den : ℝ) := by
  have hint_ij : ∀ i ∈ Finset.range 9, ∀ j ∈ Finset.range 9,
      Integrable (fun t => (lamsTent i * lamsTent j) * (tent (ksTent i) t * tent (ksTent j) t)) := by
    intro i hi j hj
    have hi0 := ksTent_pos i (Finset.mem_range.mp hi)
    have hj0 := ksTent_pos j (Finset.mem_range.mp hj)
    exact ((tent_integrable hi0).mul_bdd (c := 1 / (2 * ksTent j))
      (tent_continuous (ksTent j)).measurable.aestronglyMeasurable
      (ae_of_all _ (fun t => by
        rw [Real.norm_of_nonneg (tent_nonneg hj0 t)]; exact tent_le_inv hj0 t))).const_mul _
  have hpt : (fun t => K1 t ^ 2) = fun t => ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
      (lamsTent i * lamsTent j) * (tent (ksTent i) t * tent (ksTent j) t) := by
    ext t; unfold K1 tentMix
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hpt, integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => hint_ij i hi j hj))]
  have hsum : (∑ i ∈ Finset.range 9, ∫ t, ∑ j ∈ Finset.range 9,
      (lamsTent i * lamsTent j) * (tent (ksTent i) t * tent (ksTent j) t)) =
      ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
        ((lamsIntList.getD i 0 : ℚ) / 10000 : ℝ) * ((lamsIntList.getD j 0 : ℚ) / 10000 : ℝ) *
          (1 / (2 * (((max (ksTentList.getD i 1) (ksTentList.getD j 1) : ℕ) : ℝ) / 1024))) *
          (1 - (((min (ksTentList.getD i 1) (ksTentList.getD j 1) : ℕ) : ℝ) / 1024) /
            (3 * (((max (ksTentList.getD i 1) (ksTentList.getD j 1) : ℕ) : ℝ) / 1024))) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [integral_finsetSum _ (fun j hj => hint_ij i hi j hj)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hi0 := ksTent_pos i (Finset.mem_range.mp hi)
    have hj0 := ksTent_pos j (Finset.mem_range.mp hj)
    rw [integral_const_mul, tent_inner_symm hi0 hj0]
    unfold lamsTent ksTent
    rcases le_or_gt (ksTentList.getD i 1) (ksTentList.getD j 1) with h | h
    · have hle : ((ksTentList.getD i 1 : ℕ) : ℝ) / 1024 ≤ ((ksTentList.getD j 1 : ℕ) : ℝ) / 1024 := by
        exact_mod_cast div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num : (0 : ℝ) ≤ 1024)
      simp only [hle, ↓reduceIte, max_eq_right h, min_eq_left h]
      push_cast; ring
    · have hgt : ¬(((ksTentList.getD i 1 : ℕ) : ℝ) / 1024 ≤ ((ksTentList.getD j 1 : ℕ) : ℝ) / 1024) := by
        have hlt : ((ksTentList.getD j 1 : ℕ) : ℝ) < ((ksTentList.getD i 1 : ℕ) : ℝ) := by exact_mod_cast h
        linarith
      simp only [hgt, ↓reduceIte, max_eq_left h.le, min_eq_right h.le]
      push_cast; ring
  have hsum' : (∑ i ∈ Finset.range 9, ∫ t, ∑ j ∈ Finset.range 9,
      (lamsTent i * lamsTent j) * (tent (ksTent i) t * tent (ksTent j) t)) =
      ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
        ((lamsIntList.getD i 0 : ℝ) / 10000) * ((lamsIntList.getD j 0 : ℝ) / 10000) *
          (1 / (2 * (((max (ksTentList.getD i 1) (ksTentList.getD j 1) : ℕ) : ℝ) / 1024))) *
          (1 - (((min (ksTentList.getD i 1) (ksTentList.getD j 1) : ℕ) : ℝ) / 1024) /
            (3 * (((max (ksTentList.getD i 1) (ksTentList.getD j 1) : ℕ) : ℝ) / 1024))) := by
    simpa using hsum
  rw [hsum']
  have hq := congrArg ((↑) : ℚ → ℝ) cert_K1_sq_eq
  simpa using hq

lemma integral_ind_cosh16 :
    ∫ t, Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t =
      (Real.exp 8 - Real.exp (-8)) / 16 := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), integral_cosh_alpha 16 (by norm_num)]
  rw [show (16 : ℝ) / 2 = 8 by norm_num, Real.sinh_eq]
  ring

lemma integral_ind_cosh16_sq :
    ∫ t, (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) ^ 2 =
      (32 + Real.exp 16 - Real.exp (-16)) / 64 := by
  have hp : (fun t => (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) ^ 2) =
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s) ^ 2) := by
    ext t; simp only [Set.indicator_apply]; split_ifs <;> simp
  rw [hp, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), integral_cosh_sq_alpha 16 (by norm_num)]
  rw [Real.sinh_eq]
  ring

lemma integral_psi_bounds :
    (mu_lo_num : ℝ) / (D12 : ℝ) ≤ ∫ t, psi t ∧ ∫ t, psi t ≤ (mu_hi_num : ℝ) / (D12 : ℝ) := by
  have hind : Integrable (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s))) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).integrableOn_Icc.integrable_indicator
      measurableSet_Icc
  have hval : ∫ t, psi t = 1 - cCosh * ((Real.exp 8 - Real.exp (-8)) / 16) := by
    unfold psi K1
    rw [integral_sub (tentMix_integrable ksTent_pos) (hind.const_mul cCosh),
      integral_tentMix ksTent_pos sum_lamsTent_eq_one, integral_const_mul, integral_ind_cosh16]
  have h8 := sq_exp8_bounds
  have hc0 : 0 ≤ cCosh := by norm_num [cCosh, cCoshNum, cCoshDen]
  have hdiff_hi : Real.exp 8 - Real.exp (-8) ≤
      ((sqHiList.getD 9 0 : ℝ) - (sqnLoList.getD 9 0 : ℝ)) / (D12 : ℝ) := by
    linarith [h8.2.1, h8.2.2.1,
      show ((sqHiList.getD 9 0 : ℝ) - (sqnLoList.getD 9 0 : ℝ)) / (D12 : ℝ) =
        (sqHiList.getD 9 0 : ℝ) / (D12 : ℝ) - (sqnLoList.getD 9 0 : ℝ) / (D12 : ℝ) by ring]
  have hdiff_lo : ((sqLoList.getD 9 0 : ℝ) - (sqnHiList.getD 9 0 : ℝ)) / (D12 : ℝ) ≤
      Real.exp 8 - Real.exp (-8) := by
    linarith [h8.1, h8.2.2.2,
      show ((sqLoList.getD 9 0 : ℝ) - (sqnHiList.getD 9 0 : ℝ)) / (D12 : ℝ) =
        (sqLoList.getD 9 0 : ℝ) / (D12 : ℝ) - (sqnHiList.getD 9 0 : ℝ) / (D12 : ℝ) by ring]
  have hmul1 : (mu_lo_num : ℝ) * (16 * (cCoshDen : ℝ)) ≤
      16 * (cCoshDen : ℝ) * (D12 : ℝ) -
        (cCoshNum : ℝ) * ((sqHiList.getD 9 0 : ℝ) - (sqnLoList.getD 9 0 : ℝ)) := by
    exact_mod_cast cert_mu_lo_ok
  have hmul2 : 16 * (cCoshDen : ℝ) * (D12 : ℝ) -
        (cCoshNum : ℝ) * ((sqLoList.getD 9 0 : ℝ) - (sqnHiList.getD 9 0 : ℝ)) ≤
      (mu_hi_num : ℝ) * (16 * (cCoshDen : ℝ)) := by
    exact_mod_cast cert_mu_hi_ok
  have hcpos : (0 : ℝ) < 16 * (cCoshDen : ℝ) := by norm_num [cCoshDen]
  have hDpos : (0 : ℝ) < (D12 : ℝ) := by norm_num [D12]
  rw [hval]
  constructor
  · have hstep : 1 - cCosh * (((sqHiList.getD 9 0 : ℝ) - (sqnLoList.getD 9 0 : ℝ)) / (D12 : ℝ) / 16) ≤
        1 - cCosh * ((Real.exp 8 - Real.exp (-8)) / 16) := by
      have : ((sqHiList.getD 9 0 : ℝ) - (sqnLoList.getD 9 0 : ℝ)) / (D12 : ℝ) / 16 ≥
          (Real.exp 8 - Real.exp (-8)) / 16 := by linarith
      nlinarith
    refine le_trans ?_ hstep
    have hdiff_eq : (1 - cCosh * (((sqHiList.getD 9 0 : ℝ) - (sqnLoList.getD 9 0 : ℝ)) / (D12 : ℝ) / 16)) -
        (mu_lo_num : ℝ) / (D12 : ℝ) =
        ((16 * (cCoshDen : ℝ) * (D12 : ℝ) - (cCoshNum : ℝ) * ((sqHiList.getD 9 0 : ℝ) - (sqnLoList.getD 9 0 : ℝ))) -
          (mu_lo_num : ℝ) * (16 * (cCoshDen : ℝ))) / (16 * (cCoshDen : ℝ) * (D12 : ℝ)) := by
      unfold cCosh
      have h1 : (cCoshDen : ℝ) ≠ 0 := by norm_num [cCoshDen]
      have h2 : (D12 : ℝ) ≠ 0 := hDpos.ne'
      field_simp
    linarith [div_nonneg (sub_nonneg.mpr hmul1) (mul_pos hcpos hDpos).le, hdiff_eq]
  · have hstep : 1 - cCosh * ((Real.exp 8 - Real.exp (-8)) / 16) ≤
        1 - cCosh * (((sqLoList.getD 9 0 : ℝ) - (sqnHiList.getD 9 0 : ℝ)) / (D12 : ℝ) / 16) := by
      have : ((sqLoList.getD 9 0 : ℝ) - (sqnHiList.getD 9 0 : ℝ)) / (D12 : ℝ) / 16 ≤
          (Real.exp 8 - Real.exp (-8)) / 16 := by linarith
      nlinarith
    refine hstep.trans ?_
    have hdiff_eq : (mu_hi_num : ℝ) / (D12 : ℝ) -
        (1 - cCosh * (((sqLoList.getD 9 0 : ℝ) - (sqnHiList.getD 9 0 : ℝ)) / (D12 : ℝ) / 16)) =
        ((mu_hi_num : ℝ) * (16 * (cCoshDen : ℝ)) -
          (16 * (cCoshDen : ℝ) * (D12 : ℝ) - (cCoshNum : ℝ) * ((sqLoList.getD 9 0 : ℝ) - (sqnHiList.getD 9 0 : ℝ)))) /
          (16 * (cCoshDen : ℝ) * (D12 : ℝ)) := by
      unfold cCosh
      have h1 : (cCoshDen : ℝ) ≠ 0 := by norm_num [cCoshDen]
      have h2 : (D12 : ℝ) ≠ 0 := hDpos.ne'
      field_simp
    linarith [div_nonneg (sub_nonneg.mpr hmul2) (mul_pos hcpos hDpos).le, hdiff_eq]

lemma cross_num_int_eq_sum :
    (cross_num_int : ℝ) = ∑ i ∈ Finset.range 9,
      4 * (cIntList.getD i 0 : ℝ) *
        ((eLoList.getD (2 * ksTentList.getD i 0) 0 : ℝ) +
         (eInvLoList.getD (2 * ksTentList.getD i 0) 0 : ℝ) - 2 * (D12 : ℝ)) := by
  have hzip : List.zip ksTentList cIntList =
      [(128, 54893475), (96, 42179200), (64, 36073800), (40, 92123136), (24, 155545600),
       (14, 282931200), (8, 561657600), (4, 1501516800), (1, 18063360000)] := rfl
  have hlhs : cross_num_int = (List.zip ksTentList cIntList).foldl (fun acc p =>
      acc + 4 * p.2 * ((eLoList.getD (2 * p.1) 0 : ℤ) + (eInvLoList.getD (2 * p.1) 0 : ℤ) - 2 * D12)) 0 := rfl
  rw [hlhs, hzip]
  simp only [List.foldl_cons, List.foldl_nil, zero_add]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [ksTentList, cIntList]

lemma integral_K1_ind_cosh16_ge :
    (cross_num_int : ℝ) / ((denK : ℝ) * (D12 : ℝ)) ≤
      ∫ t, K1 t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t := by
  have hind_eq : (fun t => K1 t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) =
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => K1 s * Real.cosh (16 * s)) := by
    ext t; simp only [Set.indicator_apply]; split_ifs <;> ring
  rw [hind_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hsum : (∫ t in (-1 / 2 : ℝ)..(1 / 2), K1 t * Real.cosh (16 * t)) =
      ∑ i ∈ Finset.range 9, lamsTent i *
        ∫ t in (-1 / 2 : ℝ)..(1 / 2), tent (ksTent i) t * Real.cosh (16 * t) := by
    have hpt : (fun t => K1 t * Real.cosh (16 * t)) =
        fun t => ∑ i ∈ Finset.range 9, lamsTent i * (tent (ksTent i) t * Real.cosh (16 * t)) := by
      ext t; unfold K1 tentMix; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hpt, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun i _ => by rw [intervalIntegral.integral_const_mul])
    · intro i _
      exact (continuous_const.mul ((tent_continuous (ksTent i)).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hsum, cross_num_int_eq_sum, Finset.sum_div]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hi9 : i < 9 := Finset.mem_range.mp hi
  have h1 := integral_tent_cosh_alpha (ksTent_pos i hi9) (ksTent_le i hi9) (by norm_num : (16 : ℝ) ≠ 0)
  dsimp only [tent] at h1 ⊢
  rw [h1]
  have hk_get : ksTentList.getD i 1 = ksTentList.getD i 0 := by interval_cases i <;> rfl
  have hk_le : ksTentList.getD i 0 ≤ 128 := by interval_cases i <;> norm_num [ksTentList]
  have hc_nn : 0 ≤ (cIntList.getD i 0 : ℝ) := by interval_cases i <;> norm_num [cIntList]
  have hcoeff : lamsTent i * (1 / (2 * 16 ^ 2 * ksTent i ^ 2) / 2) =
      (4 * (cIntList.getD i 0 : ℝ) / (denK : ℝ)) := by
    unfold ksTent; rw [hk_get]
    interval_cases i <;> norm_num [lamsTent, lamsIntList, ksTentList, cIntList, denK]
  set k : ℕ := ksTentList.getD i 0
  have h2k : 2 * k < 257 := by omega
  have helo := eLo_bound h2k
  have heinv := eInvLo_bound h2k
  have hdenK0 : (denK : ℝ) ≠ 0 := by norm_num [denK]
  have hD12_0 : (D12 : ℝ) ≠ 0 := by norm_num [D12]
  have hcosh_eq : Real.cosh (2 * 16 * ksTent i) - 1 =
      (Real.exp ((2 * k : ℝ) / 64) + Real.exp (-((2 * k : ℝ) / 64)) - 2) / 2 := by
    unfold ksTent; rw [hk_get, Real.cosh_eq]
    rw [show 2 * 16 * ((k : ℝ) / 1024) = (2 * k : ℝ) / 64 by ring]; ring
  rw [hcosh_eq]
  have hrhs : lamsTent i * (((Real.exp ((2 * k : ℝ) / 64) + Real.exp (-((2 * k : ℝ) / 64)) - 2) / 2) /
      (2 * 16 ^ 2 * ksTent i ^ 2)) =
      (4 * (cIntList.getD i 0 : ℝ) / (denK : ℝ)) *
        (Real.exp ((2 * k : ℝ) / 64) + Real.exp (-((2 * k : ℝ) / 64)) - 2) := by
    linear_combination (Real.exp ((2 * k : ℝ) / 64) + Real.exp (-((2 * k : ℝ) / 64)) - 2) * hcoeff
  rw [hrhs]
  have hsub_le : ((eLoList.getD (2 * k) 0 : ℝ) + (eInvLoList.getD (2 * k) 0 : ℝ) - 2 * (D12 : ℝ)) / (D12 : ℝ) ≤
      Real.exp ((2 * k : ℝ) / 64) + Real.exp (-((2 * k : ℝ) / 64)) - 2 := by
    push_cast at helo heinv ⊢
    have hD : ((eLoList.getD (2 * k) 0 : ℝ) + (eInvLoList.getD (2 * k) 0 : ℝ) - 2 * (D12 : ℝ)) / (D12 : ℝ) =
        (eLoList.getD (2 * k) 0 : ℝ) / (D12 : ℝ) + (eInvLoList.getD (2 * k) 0 : ℝ) / (D12 : ℝ) - 2 := by
      field_simp
    linarith
  have hcoeff_nn : 0 ≤ 4 * (cIntList.getD i 0 : ℝ) / (denK : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) hc_nn) (by norm_num [denK])
  have hmul_le := mul_le_mul_of_nonneg_left hsub_le hcoeff_nn
  refine le_trans (le_of_eq ?_) hmul_le
  field_simp

lemma integral_psi_sq_le : ∫ t, psi t ^ 2 ≤ (N_hi_num : ℝ) / (D12 : ℝ) := by
  have h1 : Integrable (fun t => K1 t ^ 2) := tentMix_sq_integrable ksTent_pos ksTent_le
  have h2 : Integrable (fun t => (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) ^ 2) := by
    have hp : (fun t => (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) ^ 2) =
        Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s) ^ 2) := by
      ext t; simp only [Set.indicator_apply]; split_ifs <;> simp
    rw [hp]
    exact ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2).integrableOn_Icc.integrable_indicator
      measurableSet_Icc
  have h3 : Integrable (fun t => K1 t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) := by
    refine (tentMix_integrable ksTent_pos).mul_bdd (c := Real.cosh 8)
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).measurable.indicator
        measurableSet_Icc).aestronglyMeasurable
      (ae_of_all _ (fun t => ?_))
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (Real.cosh_pos _).le]
      apply cosh_le_cosh_of_abs_le
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
      linarith [abs_le.mpr ⟨by linarith [ht.1], ht.2⟩]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact (Real.cosh_pos 8).le
  have hexp : (fun t => psi t ^ 2) = fun t => K1 t ^ 2 - 2 * cCosh * (K1 t *
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) +
      cCosh ^ 2 * (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) ^ 2 := by
    ext t; unfold psi; ring
  rw [hexp,
    integral_add (f := fun t => K1 t ^ 2 - 2 * cCosh * (K1 t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t))
      (g := fun t => cCosh ^ 2 * (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) ^ 2)
      (h1.sub (h3.const_mul (2 * cCosh))) (h2.const_mul (cCosh ^ 2)),
    integral_sub (f := fun t => K1 t ^ 2)
      (g := fun t => 2 * cCosh * (K1 t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t))
      h1 (h3.const_mul (2 * cCosh)),
    integral_const_mul, integral_const_mul, integral_K1_sq_eq, integral_ind_cosh16_sq]
  have hc0 : 0 ≤ cCosh := by norm_num [cCosh, cCoshNum, cCoshDen]
  have h16 := sq_exp16_bounds
  have h3_ge := integral_K1_ind_cosh16_ge
  have hmul1 : 2 * cCosh * ((cross_num_int : ℝ) / ((denK : ℝ) * (D12 : ℝ))) ≤
      2 * cCosh * ∫ t, K1 t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t :=
    mul_le_mul_of_nonneg_left h3_ge (by positivity)
  have hmul2 : cCosh ^ 2 * ((32 + Real.exp 16 - Real.exp (-16)) / 64) ≤
      cCosh ^ 2 * ((32 + (sqHiList.getD 10 0 : ℝ) / (D12 : ℝ) - (sqnLoList.getD 10 0 : ℝ) / (D12 : ℝ)) / 64) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith [h16.1, h16.2]
  have hbound : ((K1_sq_num : ℝ) / (K1_sq_den : ℝ) -
      2 * cCosh * ∫ a, K1 a * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) a) +
      cCosh ^ 2 * ((32 + Real.exp 16 - Real.exp (-16)) / 64) ≤
      (K1_sq_num : ℝ) / (K1_sq_den : ℝ) -
      2 * cCosh * ((cross_num_int : ℝ) / ((denK : ℝ) * (D12 : ℝ))) +
      cCosh ^ 2 * ((32 + (sqHiList.getD 10 0 : ℝ) / (D12 : ℝ) - (sqnLoList.getD 10 0 : ℝ) / (D12 : ℝ)) / 64) :=
    add_le_add (sub_le_sub_left hmul1 _) hmul2
  refine hbound.trans ?_
  have hcert : (K1_sq_num : ℝ) * ((cCoshDen : ℝ) * (cCoshDen : ℝ) * 64 * (denK : ℝ) * (D12 : ℝ)) -
      2 * (cCoshNum : ℝ) * (cross_num_int : ℝ) * ((K1_sq_den : ℝ) * (cCoshDen : ℝ) * 64) +
      (cCoshNum : ℝ) * (cCoshNum : ℝ) * (32 * (D12 : ℝ) + (sqHiList.getD 10 0 : ℝ) - (sqnLoList.getD 10 0 : ℝ)) *
        ((K1_sq_den : ℝ) * (denK : ℝ)) ≤
      (N_hi_num : ℝ) * ((K1_sq_den : ℝ) * (cCoshDen : ℝ) * (cCoshDen : ℝ) * 64 * (denK : ℝ)) := by
    exact_mod_cast cert_N_hi_ok
  have hpos : (0 : ℝ) < (K1_sq_den : ℝ) * (cCoshDen : ℝ) * (cCoshDen : ℝ) * 64 * (denK : ℝ) * (D12 : ℝ) := by
    norm_num [K1_sq_den, cCoshDen, denK, D12]
  rw [← sub_nonneg]
  have hid : (N_hi_num : ℝ) / (D12 : ℝ) -
      ((K1_sq_num : ℝ) / (K1_sq_den : ℝ) -
        2 * cCosh * ((cross_num_int : ℝ) / ((denK : ℝ) * (D12 : ℝ))) +
        cCosh ^ 2 * ((32 + (sqHiList.getD 10 0 : ℝ) / (D12 : ℝ) - (sqnLoList.getD 10 0 : ℝ) / (D12 : ℝ)) / 64)) =
      ((N_hi_num : ℝ) * ((K1_sq_den : ℝ) * (cCoshDen : ℝ) * (cCoshDen : ℝ) * 64 * (denK : ℝ)) -
        ((K1_sq_num : ℝ) * ((cCoshDen : ℝ) * (cCoshDen : ℝ) * 64 * (denK : ℝ) * (D12 : ℝ)) -
          2 * (cCoshNum : ℝ) * (cross_num_int : ℝ) * ((K1_sq_den : ℝ) * (cCoshDen : ℝ) * 64) +
          (cCoshNum : ℝ) * (cCoshNum : ℝ) * (32 * (D12 : ℝ) + (sqHiList.getD 10 0 : ℝ) - (sqnLoList.getD 10 0 : ℝ)) *
            ((K1_sq_den : ℝ) * (denK : ℝ)))) /
        ((K1_sq_den : ℝ) * (cCoshDen : ℝ) * (cCoshDen : ℝ) * 64 * (denK : ℝ) * (D12 : ℝ)) := by
    unfold cCosh
    have h1 : (K1_sq_den : ℝ) ≠ 0 := by norm_num [K1_sq_den]
    have h2 : (cCoshDen : ℝ) ≠ 0 := by norm_num [cCoshDen]
    have h3 : (denK : ℝ) ≠ 0 := by norm_num [denK]
    have h4 : (D12 : ℝ) ≠ 0 := by norm_num [D12]
    field_simp
  rw [hid]
  exact div_nonneg (by linarith) hpos.le

lemma sq_integral_le_integral_sq_of_supp {f : ℝ → ℝ} (hf_sq : Integrable (fun t => f t ^ 2))
    (hf_int : Integrable f) (hf_supp : ∀ t, 1 / 2 < |t| → f t = 0) :
    (∫ t, f t) ^ 2 ≤ ∫ t, f t ^ 2 := by
  let ind : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ))
  have hind_int : Integrable ind :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hind_sq : (fun t => ind t ^ 2) = ind := by
    ext t; simp only [ind, Set.indicator_apply]; split_ifs <;> simp
  have hf_ind : (fun t => f t * ind t) = f := by
    ext t
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · simp only [ind, Set.indicator_of_mem ht, mul_one]
    · have hlt : 1 / 2 < |t| := by
        simp only [Set.mem_Icc, not_and, not_le] at ht
        by_cases h1 : -1 / 2 ≤ t
        · exact (ht h1).trans_le (le_abs_self t)
        · push Not at h1; exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
      simp only [ind, Set.indicator_of_notMem ht, mul_zero, hf_supp t hlt]
  have hcs := integral_mul_sq_le hf_sq (by rw [hind_sq]; exact hind_int) (by rw [hf_ind]; exact hf_int)
  rw [hf_ind, hind_sq, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one] at hcs
  norm_num at hcs
  exact hcs

lemma K1_le_const (t : ℝ) : |K1 t| ≤ ∑ i ∈ Finset.range 9, lamsTent i * (1 / (2 * ksTent i)) := by
  have hk0 : 0 ≤ K1 t := tentMix_nonneg ksTent_pos lamsTent_nonneg t
  rw [abs_of_nonneg hk0]
  unfold K1 tentMix
  refine Finset.sum_le_sum (fun i hi => ?_)
  exact mul_le_mul_of_nonneg_left (tent_le_inv (ksTent_pos i (Finset.mem_range.mp hi)) t)
    (lamsTent_nonneg i (Finset.mem_range.mp hi))

lemma schur_coeffs_aux (q11 q12 q22 dQ del cn cd E_lo m1n m1d D12_r : ℝ)
    (hdQ : 0 < dQ) (hcd : 0 < cd) (hD12 : 0 < D12_r) (hm1d : 0 < m1d)
    (hDel_eq : del = q11 * q22 - q12 ^ 2) (hdp_Δ : 0 < del)
    (hdp_cQ : cn * q22 < cd * dQ) (hdp_den : 0 < cd * q11 * dQ - cn * del)
    (hE_cert : E_lo * (cd * q11 * dQ - cn * del) * (m1d * m1d) ≤
      D12_r * (cd * dQ - cn * q22) * dQ * (m1n * m1n)) :
    let Q11 := q11 / dQ
    let Q12 := q12 / dQ
    let Q22 := q22 / dQ
    let c := cn / cd
    0 < Q11 * Q22 - Q12 ^ 2 ∧
    0 < Q11 - c * (Q11 * Q22 - Q12 ^ 2) ∧
    0 ≤ 1 - c * Q22 ∧
    E_lo / D12_r ≤ ((1 - c * Q22) / (Q11 - c * (Q11 * Q22 - Q12 ^ 2))) * (m1n / m1d) ^ 2 := by
  intro Q11 Q12 Q22 c
  have hΔ_eq : Q11 * Q22 - Q12 ^ 2 = del / dQ ^ 2 := by
    dsimp [Q11, Q12, Q22]; linear_combination -hDel_eq / dQ ^ 2
  have hΔ : 0 < Q11 * Q22 - Q12 ^ 2 := by rw [hΔ_eq]; positivity
  have hden_eq : Q11 - c * (Q11 * Q22 - Q12 ^ 2) = (cd * q11 * dQ - cn * del) / (cd * dQ ^ 2) := by
    rw [hΔ_eq]; dsimp [Q11, c]; field_simp
  have hden : 0 < Q11 - c * (Q11 * Q22 - Q12 ^ 2) := by
    rw [hden_eq]; exact div_pos hdp_den (mul_pos hcd (sq_pos_of_pos hdQ))
  have hcQ_eq : 1 - c * Q22 = (cd * dQ - cn * q22) / (cd * dQ) := by
    dsimp [Q22, c]; field_simp
  have hcQ : 0 ≤ 1 - c * Q22 := by
    rw [hcQ_eq]; exact (div_pos (by linarith) (mul_pos hcd hdQ)).le
  refine ⟨hΔ, hden, hcQ, ?_⟩
  have hid : (1 - c * Q22) / (Q11 - c * (Q11 * Q22 - Q12 ^ 2)) =
      ((cd * dQ - cn * q22) * dQ) / (cd * q11 * dQ - cn * del) := by
    rw [hcQ_eq, hden_eq]; field_simp
  rw [hid, div_pow, div_mul_div_comm, div_le_div_iff₀ hD12 (mul_pos hdp_den (sq_pos_of_pos hm1d))]
  nlinarith

lemma Delta_int_cast_eq : (Delta_int : ℝ) = (Q11_int : ℝ) * (Q22_int : ℝ) - (Q12_int : ℝ) ^ 2 := by
  unfold Delta_int; push_cast; ring

lemma schur_coeffs_ok :
    let Q11 : ℝ := (Q11_int : ℝ) / (D_Q_int : ℝ)
    let Q12 : ℝ := (Q12_int : ℝ) / (D_Q_int : ℝ)
    let Q22 : ℝ := (Q22_int : ℝ) / (D_Q_int : ℝ)
    0 < Q11 * Q22 - Q12 ^ 2 ∧
    0 < Q11 - cCosh * (Q11 * Q22 - Q12 ^ 2) ∧
    0 ≤ 1 - cCosh * Q22 ∧
    (E_lo_num : ℝ) / (D12 : ℝ) ≤
      ((1 - cCosh * Q22) / (Q11 - cCosh * (Q11 * Q22 - Q12 ^ 2))) * ((m1_num : ℝ) / (m1_den : ℝ)) ^ 2 :=
  schur_coeffs_aux (Q11_int : ℝ) (Q12_int : ℝ) (Q22_int : ℝ) (D_Q_int : ℝ) (Delta_int : ℝ)
    (cCoshNum : ℝ) (cCoshDen : ℝ) (E_lo_num : ℝ) (m1_num : ℝ) (m1_den : ℝ) (D12 : ℝ)
    (by norm_num [D_Q_int, denK, D_w]) (by norm_num [cCoshDen]) (by norm_num [D12]) (by norm_num [m1_den])
    Delta_int_cast_eq (by exact_mod_cast cert_Delta_pos)
    (by exact_mod_cast cert_cQ22_lt) (by exact_mod_cast cert_denom_pos) (by exact_mod_cast cert_E_lo_ok)

lemma normalized_bound_131_div_100 :
    ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, 1 / 4 < |x| → h x = 0) →
      MemLp h 2 → Integrable h → (∫ x, h x = 1) →
      ∀ M_sup : ℝ, (∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ M_sup) → (131 / 100 : ℝ) ≤ M_sup := by
  intro h hh_meas hh0 hh_supp hh_l2 hh_int hh_one M_sup hM_bdd
  let C_K1 : ℝ := ∑ i ∈ Finset.range 9, lamsTent i * (1 / (2 * ksTent i))
  have hK1_bdd : ∀ t, ‖K1 t‖ ≤ C_K1 := fun t => by rw [Real.norm_eq_abs]; exact K1_le_const t
  have hv_int : ∀ w : Fin 257 → ℝ, Integrable (fun x => h x * vFunc w x) := by
    intro w
    refine hh_int.mul_bdd (c := ∑ j : Fin 257, |w j| * (2 * C_K1))
      ((continuous_finsetSum _ (fun j _ => continuous_const.mul
        ((tentMix_continuous ksTent lamsTent).comp (continuous_id.sub continuous_const) |>.add
          ((tentMix_continuous ksTent lamsTent).comp (continuous_id.add continuous_const))))).measurable).aestronglyMeasurable
      (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs]
    unfold vFunc
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_add_le _ _).trans (by linarith [K1_le_const (x - (j.1 : ℝ) / 1024), K1_le_const (x + (j.1 : ℝ) / 1024)])
  let X := ∫ x, h x * vFunc w1Vec x
  let Y1 := ∫ x, h x * vFunc w2Vec x
  let Y0 := ∫ x, h x * Real.cosh (16 * x)
  have hcosh_int : Integrable (fun x => h x * Real.cosh (16 * x)) := by
    refine (hh_int.const_mul (Real.cosh 4)).mono
      ((hh_meas.mul (Real.continuous_cosh.measurable.comp (measurable_const_mul 16))).aestronglyMeasurable)
      (ae_of_all _ (fun x => ?_))
    by_cases hx : |x| ≤ 1 / 4
    · have hc := cosh_le_cosh_of_abs_le (show |16 * x| ≤ 4 by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (hh0 _) (Real.cosh_pos _).le),
        Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (hh0 _))]
      nlinarith [hh0 x]
    · push Not at hx; simp [hh_supp x hx]
  have hX_ge : (m1_num : ℝ) / (m1_den : ℝ) ≤ X := by
    have hpt : ∀ x, ((m1_num : ℝ) / (m1_den : ℝ)) * h x ≤ h x * vFunc w1Vec x := by
      intro x
      by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      · exact (mul_le_mul_of_nonneg_left (vFunc_w1_ge_m1 x hx) (hh0 x)).trans_eq' (mul_comm _ _)
      · have hlt : 1 / 4 < |x| := by
          simp only [Set.mem_Icc, not_and, not_le] at hx
          by_cases h1 : -1 / 4 ≤ x
          · exact (hx h1).trans_le (le_abs_self x)
          · push Not at h1; exact (by linarith : 1 / 4 < -x).trans_le (neg_le_abs x)
        simp [hh_supp x hlt]
    calc (m1_num : ℝ) / (m1_den : ℝ) = ∫ x, ((m1_num : ℝ) / (m1_den : ℝ)) * h x := by
          rw [integral_const_mul, hh_one, mul_one]
      _ ≤ X := integral_mono (hh_int.const_mul _) (hv_int w1Vec) hpt
  have hY0_nn : 0 ≤ Y0 := integral_nonneg (fun x => mul_nonneg (hh0 x) (Real.cosh_pos _).le)
  have hY0_le_Y1 : Y0 ≤ Y1 := by
    refine integral_mono hcosh_int (hv_int w2Vec) (fun x => ?_)
    by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    · exact mul_le_mul_of_nonneg_left (vFunc_w2_ge_cosh x hx) (hh0 x)
    · have hlt : 1 / 4 < |x| := by
        simp only [Set.mem_Icc, not_and, not_le] at hx
        by_cases h1 : -1 / 4 ≤ x
        · exact (hx h1).trans_le (le_abs_self x)
        · push Not at h1; exact (by linarith : 1 / 4 < -x).trans_le (neg_le_abs x)
      simp [hh_supp x hlt]
  have hconv_K1 : Integrable (fun t => conv h t * K1 t) :=
    (conv_integrable hh_meas hh0 hh_supp hh_l2).mul_bdd (tentMix_continuous ksTent lamsTent).measurable.aestronglyMeasurable
      (ae_of_all _ hK1_bdd)
  have hcorr_K1 : Integrable (fun t => corr h t * K1 t) :=
    (corr_integrable hh_meas hh0 hh_supp hh_l2).mul_bdd (tentMix_continuous ksTent lamsTent).measurable.aestronglyMeasurable
      (ae_of_all _ hK1_bdd)
  have hcorr_ind_cosh : Integrable (fun t => corr h t *
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) := by
    refine (corr_integrable hh_meas hh0 hh_supp hh_l2).mul_bdd (c := Real.cosh 8)
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).measurable.indicator
        measurableSet_Icc).aestronglyMeasurable
      (ae_of_all _ (fun t => ?_))
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (Real.cosh_pos _).le]
      apply cosh_le_cosh_of_abs_le
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
      linarith [abs_le.mpr ⟨by linarith [ht.1], ht.2⟩]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact (Real.cosh_pos 8).le
  have hcorr_psi : Integrable (fun t => corr h t * psi t) := by
    have hp : (fun t => corr h t * psi t) = fun t => corr h t * K1 t - cCosh *
        (corr h t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) := by
      ext t; unfold psi; ring
    rw [hp]
    exact hcorr_K1.sub (hcorr_ind_cosh.const_mul cCosh)
  let Q11 : ℝ := (Q11_int : ℝ) / (D_Q_int : ℝ)
  let Q12 : ℝ := (Q12_int : ℝ) / (D_Q_int : ℝ)
  let Q22 : ℝ := (Q22_int : ℝ) / (D_Q_int : ℝ)
  have hB : ∀ β₁ β₂ : ℝ, 2 * β₁ * X + 2 * β₂ * Y1 - (β₁ ^ 2 * Q11 + 2 * β₁ * β₂ * Q12 + β₂ ^ 2 * Q22) ≤
      ∫ s, (conv h s + corr h s) * K1 s := by
    intro β₁ β₂
    have hw_exp : ∀ w : Fin 257 → ℝ, ∫ x, h x * vFunc w x =
        ∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, w j *
          ∫ x, h x * (tent (ksTent i) (x - (j.1 : ℝ) / 1024) + tent (ksTent i) (x + (j.1 : ℝ) / 1024)) := by
      intro w
      have hint_ij : ∀ i ∈ Finset.range 9, ∀ j : Fin 257,
          Integrable (fun x => (lamsTent i * w j) * (h x *
            (tent (ksTent i) (x - (j.1 : ℝ) / 1024) + tent (ksTent i) (x + (j.1 : ℝ) / 1024)))) := by
        intro i hi j
        have hi0 := ksTent_pos i (Finset.mem_range.mp hi)
        refine (hh_int.mul_bdd (c := 1 / ksTent i)
          (((tent_continuous (ksTent i)).measurable.comp (measurable_sub_const _)).add
            ((tent_continuous (ksTent i)).measurable.comp (measurable_add_const _))).aestronglyMeasurable
          (ae_of_all _ (fun x => ?_))).const_mul _
        simp only [Pi.add_apply, Function.comp_apply]
        rw [Real.norm_of_nonneg (add_nonneg (tent_nonneg hi0 _) (tent_nonneg hi0 _))]
        linarith [tent_le_inv hi0 (x - (j.1 : ℝ) / 1024), tent_le_inv hi0 (x + (j.1 : ℝ) / 1024),
          show (1 / (2 * ksTent i) : ℝ) + 1 / (2 * ksTent i) = 1 / ksTent i by ring]
      have hpt : (fun x => h x * vFunc w x) = fun x => ∑ i ∈ Finset.range 9, ∑ j : Fin 257,
          (lamsTent i * w j) * (h x * (tent (ksTent i) (x - (j.1 : ℝ) / 1024) +
            tent (ksTent i) (x + (j.1 : ℝ) / 1024))) := by
        ext x; unfold vFunc K1 tentMix
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      rw [hpt, integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j _ => hint_ij i hi j))]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [integral_finsetSum _ (fun j _ => hint_ij i hi j), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [integral_const_mul]; ring
    have hX_eq := hw_exp w1Vec
    have hY1_eq := hw_exp w2Vec
    have hL_eq : ∫ s, (conv h s + corr h s) * K1 s =
        ∑ i ∈ Finset.range 9, lamsTent i * ∫ s, (conv h s + corr h s) * tent (ksTent i) s := by
      have hint_s : ∀ i ∈ Finset.range 9, Integrable (fun s => lamsTent i * ((conv h s + corr h s) * tent (ksTent i) s)) := by
        intro i hi
        have hi0 := ksTent_pos i (Finset.mem_range.mp hi)
        have hcc : (fun s => lamsTent i * ((conv h s + corr h s) * tent (ksTent i) s)) =
            fun s => lamsTent i * (conv h s * tent (ksTent i) s + corr h s * tent (ksTent i) s) := by ext s; ring
        rw [hcc]
        exact ((conv_tent_integrable hh_meas hh0 hh_supp hh_l2 hi0).add
          (corr_tent_integrable hh_meas hh0 hh_supp hh_l2 hi0)).const_mul _
      have hpt : (fun s => (conv h s + corr h s) * K1 s) =
          fun s => ∑ i ∈ Finset.range 9, lamsTent i * ((conv h s + corr h s) * tent (ksTent i) s) := by
        ext s; unfold K1 tentMix; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hpt, integral_finsetSum _ hint_s]
      refine Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)
    rw [show X = ∫ x, h x * vFunc w1Vec x from rfl, show Y1 = ∫ x, h x * vFunc w2Vec x from rfl,
      hX_eq, hY1_eq, hL_eq]
    change _ - _ ≤ _
    rw [show Q11 = (Q11_int : ℝ) / (D_Q_int : ℝ) from rfl, show Q12 = (Q12_int : ℝ) / (D_Q_int : ℝ) from rfl,
      show Q22 = (Q22_int : ℝ) / (D_Q_int : ℝ) from rfl, Q11_eq, Q12_eq, Q22_eq]
    have hcomb :
        (2 * β₁ * (∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, w1Vec j *
            ∫ x, h x * (tent (ksTent i) (x - (j.1 : ℝ) / 1024) + tent (ksTent i) (x + (j.1 : ℝ) / 1024))) +
         2 * β₂ * (∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, w2Vec j *
            ∫ x, h x * (tent (ksTent i) (x - (j.1 : ℝ) / 1024) + tent (ksTent i) (x + (j.1 : ℝ) / 1024)))) -
        (β₁ ^ 2 * (∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, ∑ k : Fin 257, w1Vec j * w1Vec k *
            (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024))) +
         2 * β₁ * β₂ * (∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, ∑ k : Fin 257, w1Vec j * w2Vec k *
            (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024))) +
         β₂ ^ 2 * (∑ i ∈ Finset.range 9, lamsTent i * ∑ j : Fin 257, ∑ k : Fin 257, w2Vec j * w2Vec k *
            (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024)))) =
        ∑ i ∈ Finset.range 9, lamsTent i *
          ((2 * β₁ * (∑ j : Fin 257, w1Vec j *
              ∫ x, h x * (tent (ksTent i) (x - (j.1 : ℝ) / 1024) + tent (ksTent i) (x + (j.1 : ℝ) / 1024))) +
            2 * β₂ * (∑ j : Fin 257, w2Vec j *
              ∫ x, h x * (tent (ksTent i) (x - (j.1 : ℝ) / 1024) + tent (ksTent i) (x + (j.1 : ℝ) / 1024)))) -
           (β₁ ^ 2 * (∑ j : Fin 257, ∑ k : Fin 257, w1Vec j * w1Vec k *
              (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024))) +
            2 * β₁ * β₂ * (∑ j : Fin 257, ∑ k : Fin 257, w1Vec j * w2Vec k *
              (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024))) +
            β₂ ^ 2 * (∑ j : Fin 257, ∑ k : Fin 257, w2Vec j * w2Vec k *
              (tent (ksTent i) ((j.1 : ℝ) / 1024 - (k.1 : ℝ) / 1024) + tent (ksTent i) ((j.1 : ℝ) / 1024 + (k.1 : ℝ) / 1024))))) := by
      have hl1 : ∀ c (F : ℕ → ℝ), c * ∑ i ∈ Finset.range 9, lamsTent i * F i =
          ∑ i ∈ Finset.range 9, lamsTent i * (c * F i) := fun c F => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hl1 (2 * β₁), hl1 (2 * β₂), hl1 (β₁ ^ 2), hl1 (2 * β₁ * β₂), hl1 (β₂ ^ 2),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hcomb]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi9 := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (two_witness_bessel_single hh_meas hh0 hh_supp hh_l2 hh_int hh_one
      (ksTent_pos i hi9) (ksTent_le i hi9) w1Vec w2Vec β₁ β₂) (lamsTent_nonneg i hi9)
  have ⟨hΔ, hden, hcQ22_nn, hE_step⟩ := schur_coeffs_ok
  have hschur := schur_2x2 hΔ hden hB
  have hE_le_schur : (E_lo_num : ℝ) / (D12 : ℝ) ≤
      ((1 - cCosh * Q22) / (Q11 - cCosh * (Q11 * Q22 - Q12 ^ 2))) * X ^ 2 := by
    have hm_nn : 0 ≤ (m1_num : ℝ) / (m1_den : ℝ) := by norm_num [m1_num, m1_den]
    exact hE_step.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_nn hX_ge 2)
      (div_nonneg hcQ22_nn hden.le))
  have hc0 : 0 ≤ cCosh := by norm_num [cCosh, cCoshNum, cCoshDen]
  have hcorr_cosh := corr_cosh_le hh_meas hh0 hh_supp hh_l2 hh_int
  have hY_sq : ∫ t, corr h t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t ≤ Y1 ^ 2 :=
    hcorr_cosh.trans (pow_le_pow_left₀ hY0_nn hY0_le_Y1 2)
  have hsplit_RHS : (∫ s, (conv h s + corr h s) * K1 s) - cCosh * ∫ t, corr h t *
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t =
      (∫ s, conv h s * K1 s) + (∫ s, corr h s * psi s) := by
    have hp1 : (fun s => (conv h s + corr h s) * K1 s) = fun s => conv h s * K1 s + corr h s * K1 s := by
      ext s; ring
    have hp2 : (fun t => corr h t * psi t) = fun t => corr h t * K1 t - cCosh *
        (corr h t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t) := by
      ext t; unfold psi; ring
    rw [hp1, integral_add hconv_K1 hcorr_K1, hp2, integral_sub hcorr_K1 (hcorr_ind_cosh.const_mul cCosh),
      integral_const_mul]
    ring
  have hE_le_sum : (E_lo_num : ℝ) / (D12 : ℝ) ≤ (∫ s, conv h s * K1 s) + (∫ s, corr h s * psi s) := by
    have h1 := hE_le_schur.trans hschur
    have h2 : cCosh * ∫ t, corr h t * Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun s => Real.cosh (16 * s)) t ≤
        cCosh * Y1 ^ 2 := mul_le_mul_of_nonneg_left hY_sq hc0
    linarith [hsplit_RHS]
  have heq1 := eq1_bound hh0 hh_supp (tentMix_nonneg ksTent_pos lamsTent_nonneg)
    (tentMix_integrable ksTent_pos) (integral_tentMix ksTent_pos sum_lamsTent_eq_one) hM_bdd hconv_K1
  change ∫ t, conv h t * K1 t ≤ M_sup at heq1
  have heq2 := eq2_bound_psi hh_meas hh0 hh_supp hh_l2 hh_int hh_one psi_integrable psi_sq_integrable rfl
    (fun _ ht => psi_supp ht) hcorr_psi
  have hm2_le := integral_conv_sq_le_M_sup hh_meas hh0 hh_supp hh_l2 hh_int hh_one hM_bdd
  have hm2_ge : 1 ≤ ∫ t, conv h t ^ 2 := by
    have h1 := sq_integral_le_integral_sq_of_supp (conv_sq_integrable hh_meas hh0 hh_supp hh_l2)
      (conv_integrable hh_meas hh0 hh_supp hh_l2) (fun t ht => conv_eq_zero_of_lt hh_supp ht)
    rwa [integral_conv hh_meas hh0 hh_supp hh_l2 hh_int hh_one, one_pow] at h1
  have hmu_sq_le : (∫ t, psi t) ^ 2 ≤ ∫ t, psi t ^ 2 :=
    sq_integral_le_integral_sq_of_supp psi_sq_integrable psi_integrable (fun _ ht => psi_supp ht)
  have hpsi_mu := integral_psi_bounds
  have hpsi_N := integral_psi_sq_le
  have hmu_lo_pos : (0 : ℝ) < (mu_lo_num : ℝ) / (D12 : ℝ) :=
    div_pos (by exact_mod_cast cert_mu_lo_pos) (by norm_num [D12])
  have hD12_pos : (0 : ℝ) < (D12 : ℝ) := by norm_num [D12]
  by_contra hlt
  push Not at hlt
  have hprod_le : ((∫ t, conv h t ^ 2) - 1) * ((∫ t, psi t ^ 2) - (∫ t, psi t) ^ 2) ≤
      (31 / 100 : ℝ) * ((N_hi_num : ℝ) / (D12 : ℝ) - ((mu_lo_num : ℝ) / (D12 : ℝ)) ^ 2) := by
    have ha1 : 0 ≤ (∫ t, conv h t ^ 2) - 1 := sub_nonneg.mpr hm2_ge
    have ha2 : (∫ t, conv h t ^ 2) - 1 ≤ 31 / 100 := by linarith
    have hb1 : 0 ≤ (∫ t, psi t ^ 2) - (∫ t, psi t) ^ 2 := sub_nonneg.mpr hmu_sq_le
    have hb2 : (∫ t, psi t ^ 2) - (∫ t, psi t) ^ 2 ≤
        (N_hi_num : ℝ) / (D12 : ℝ) - ((mu_lo_num : ℝ) / (D12 : ℝ)) ^ 2 := by
      have hsq : ((mu_lo_num : ℝ) / (D12 : ℝ)) ^ 2 ≤ (∫ t, psi t) ^ 2 :=
        pow_le_pow_left₀ hmu_lo_pos.le hpsi_mu.1 2
      linarith
    exact mul_le_mul ha2 hb2 hb1 (by norm_num)
  have hsqrt_le : Real.sqrt (((∫ t, conv h t ^ 2) - 1) * ((∫ t, psi t ^ 2) - (∫ t, psi t) ^ 2)) ≤
      Real.sqrt ((31 / 100 : ℝ) * ((N_hi_num : ℝ) / (D12 : ℝ) - ((mu_lo_num : ℝ) / (D12 : ℝ)) ^ 2)) :=
    Real.sqrt_le_sqrt hprod_le
  have hgap_lin : (0 : ℝ) < (E_lo_num : ℝ) / (D12 : ℝ) - 131 / 100 - (mu_hi_num : ℝ) / (D12 : ℝ) := by
    have hg : 131 * (D12 : ℝ) + 100 * (mu_hi_num : ℝ) < 100 * (E_lo_num : ℝ) := by exact_mod_cast cert_gap_lin
    have hD12_0 : (D12 : ℝ) ≠ 0 := hD12_pos.ne'
    have hmul_eq : 100 * (D12 : ℝ) * ((E_lo_num : ℝ) / (D12 : ℝ) - 131 / 100 - (mu_hi_num : ℝ) / (D12 : ℝ)) =
        100 * (E_lo_num : ℝ) - (131 * (D12 : ℝ) + 100 * (mu_hi_num : ℝ)) := by field_simp; ring
    have hpos_prod : 0 < 100 * (D12 : ℝ) * ((E_lo_num : ℝ) / (D12 : ℝ) - 131 / 100 - (mu_hi_num : ℝ) / (D12 : ℝ)) := by
      linarith
    exact pos_of_mul_pos_right hpos_prod (by positivity)
  have hsqrt_gt : (E_lo_num : ℝ) / (D12 : ℝ) - 131 / 100 - (mu_hi_num : ℝ) / (D12 : ℝ) <
      Real.sqrt ((31 / 100 : ℝ) * ((N_hi_num : ℝ) / (D12 : ℝ) - ((mu_lo_num : ℝ) / (D12 : ℝ)) ^ 2)) := by
    linarith
  have hsq_lt : ((E_lo_num : ℝ) / (D12 : ℝ) - 131 / 100 - (mu_hi_num : ℝ) / (D12 : ℝ)) ^ 2 <
      (31 / 100 : ℝ) * ((N_hi_num : ℝ) / (D12 : ℝ) - ((mu_lo_num : ℝ) / (D12 : ℝ)) ^ 2) := by
    have h1 := pow_lt_pow_left₀ hsqrt_gt hgap_lin.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (mul_nonneg (by norm_num) (le_trans (sub_nonneg.mpr hmu_sq_le) (by
      have hsq : ((mu_lo_num : ℝ) / (D12 : ℝ)) ^ 2 ≤ (∫ t, psi t) ^ 2 :=
        pow_le_pow_left₀ hmu_lo_pos.le hpsi_mu.1 2
      linarith)))] at h1
  have hgap_sq : (3100 : ℝ) * ((N_hi_num : ℝ) * (D12 : ℝ) - (mu_lo_num : ℝ) * (mu_lo_num : ℝ)) <
      (100 * (E_lo_num : ℝ) - 131 * (D12 : ℝ) - 100 * (mu_hi_num : ℝ)) ^ 2 := by
    exact_mod_cast cert_gap_sq
  have hD12_0 : (D12 : ℝ) ≠ 0 := hD12_pos.ne'
  have hrel : (100 * (D12 : ℝ)) ^ 2 *
      (((E_lo_num : ℝ) / (D12 : ℝ) - 131 / 100 - (mu_hi_num : ℝ) / (D12 : ℝ)) ^ 2 -
       (31 / 100 : ℝ) * ((N_hi_num : ℝ) / (D12 : ℝ) - ((mu_lo_num : ℝ) / (D12 : ℝ)) ^ 2)) =
      (100 * (E_lo_num : ℝ) - 131 * (D12 : ℝ) - 100 * (mu_hi_num : ℝ)) ^ 2 -
      3100 * ((N_hi_num : ℝ) * (D12 : ℝ) - (mu_lo_num : ℝ) * (mu_lo_num : ℝ)) := by
    field_simp; ring
  nlinarith [sq_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 100) hD12_pos)]

theorem C1a_ge_131_div_100 : (131 / 100 : ℝ) ≤ Constant1a.C1a :=
  C1a_ge_of_normalized_bound (by norm_num) normalized_bound_131_div_100

end C1aLower
