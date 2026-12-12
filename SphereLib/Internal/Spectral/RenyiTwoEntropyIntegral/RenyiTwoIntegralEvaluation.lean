import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude

/-! leaf RENYI2INT_whole of blueprint RENYI2INT -/

namespace SphereLib.Internal.Spectral.RenyiTwoEntropyIntegral.RenyiTwoIntegralEvaluation

def rs (t : ℝ) : ℝ := t * (1 - t)

lemma sq_id (t : ℝ) : t ^ 2 + (1 - t) ^ 2 = 1 - 2 * rs t := by
  simp only [rs]
  ring

lemma rs_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ rs t := by
  simp only [rs]
  nlinarith [ht.1, ht.2]

lemma rs_le_quarter (t : ℝ) : rs t ≤ 1 / 4 := by
  simp only [rs]
  nlinarith [sq_nonneg (2 * t - 1)]

noncomputable def rf (b t : ℝ) : ℝ := -Real.log (1 - 2 * b * rs t) / rs t

noncomputable def rg (b t : ℝ) : ℝ := 2 * rs t / ((1 - 2 * b * rs t) * rs t)

noncomputable def rF (b : ℝ) : ℝ := ∫ t in (0:ℝ)..1, rf b t

noncomputable def rG (b : ℝ) : ℝ := 4 * (Real.arcsin (Real.sqrt (b / 2))) ^ 2

noncomputable def rC (b : ℝ) : ℝ := 2 / Real.sqrt (b * (2 - b))

noncomputable def rEta (b : ℝ) : ℝ := 2 * Real.sqrt (b / (2 - b))

noncomputable def rH (b : ℝ) : ℝ → ℝ := fun w => rC b * Real.arctan (rEta b * (w - 1 / 2))

lemma rf_one (t : ℝ) : rf 1 t = -Real.log (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) := by
  have h : (1:ℝ) - 2 * 1 * (t * (1 - t)) = t ^ 2 + (1 - t) ^ 2 := by ring
  simp only [rf, rs]
  rw [h]

lemma rf_zero (t : ℝ) : rf 0 t = 0 := by
  simp [rf, rs]

lemma rg_eq (b t : ℝ) (h : rs t ≠ 0) : rg b t = 2 / (1 - 2 * b * rs t) := by
  simp only [rg]
  by_cases hd : 1 - 2 * b * rs t = 0
  · simp [hd]
  · field_simp [h, hd] <;> ring

lemma f_deriv (b t : ℝ) (hpos : 0 < 1 - 2 * b * rs t) :
    HasDerivAt (fun w => rf w t) (rg b t) b := by
  rcases eq_or_ne (rs t) 0 with hσ | hσ
  · have hfun : (fun w : ℝ => rf w t) = fun _ => (0:ℝ) := by
      funext w
      simp [rf, hσ]
    have hval : rg b t = 0 := by simp [rg, hσ]
    rw [hfun, hval]
    exact hasDerivAt_const b 0
  · have hy : (1 - 2 * b * rs t) ≠ 0 := ne_of_gt hpos
    have hinner : HasDerivAt (fun w : ℝ => 1 - 2 * w * rs t) (-2 * rs t) b := by
      have hA : HasDerivAt (fun w : ℝ => 2 * w * rs t) (2 * rs t) b := by
        simpa [mul_assoc] using ((hasDerivAt_id b).mul_const (rs t)).const_mul 2
      have hB : HasDerivAt (fun w : ℝ => -(2 * w * rs t) + 1) (-(2 * rs t)) b :=
        hA.neg.add_const 1
      simpa [sub_eq_add_neg, add_comm] using hB
    have hlog : HasDerivAt (fun w : ℝ => Real.log (1 - 2 * w * rs t))
        ((1 - 2 * b * rs t)⁻¹ * (-2 * rs t)) b := by
      have h := (Real.hasDerivAt_log hy).comp b hinner
      simpa only [Function.comp_def] using h
    have hneg : HasDerivAt (fun w : ℝ => -Real.log (1 - 2 * w * rs t))
        (-((1 - 2 * b * rs t)⁻¹ * (-2 * rs t))) b :=
      hlog.neg
    have hdiv : HasDerivAt (fun w : ℝ => -Real.log (1 - 2 * w * rs t) / rs t)
        (-((1 - 2 * b * rs t)⁻¹ * (-2 * rs t)) / rs t) b :=
      hneg.div_const (rs t)
    have key : -((1 - 2 * b * rs t)⁻¹ * (-2 * rs t)) / rs t = rg b t := by
      simp only [rg]
      field_simp [hσ, hy] <;> ring
    rw [key] at hdiv
    exact hdiv

lemma log_abs_le (x : ℝ) (hx1 : -3 / 4 ≤ x) (hx2 : x ≤ 3 / 4) : |Real.log (1 - x)| ≤ 4 * |x| := by
  rcases lt_trichotomy x 0 with hlt | heq | hgt
  · have h1 : (1:ℝ) ≤ 1 - x := by linarith
    have hlog : 0 ≤ Real.log (1 - x) := Real.log_nonneg h1
    have h2 : Real.log (1 - x) = Real.log (1 + |x|) := by
      rw [abs_of_neg hlt]
      ring_nf
    rw [abs_of_nonneg hlog, h2]
    have h3 : Real.log (1 + |x|) ≤ |x| := by
      have := Real.log_le_sub_one_of_pos (x := 1 + |x|) (by linarith [abs_nonneg x])
      linarith
    linarith [abs_nonneg x]
  · rw [heq]
    simp
  · have h1 : 0 < 1 - x := by linarith
    have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos (le_of_lt h1) (by linarith)
    have h2 : |Real.log (1 - x)| = -Real.log (1 - x) := abs_of_nonpos hlog
    have h3 : -Real.log (1 - x) = Real.log (1 - x)⁻¹ := (Real.log_inv (1 - x)).symm
    have h4 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (x := (1 - x)⁻¹) (inv_pos.mpr h1)
    have h5 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp
      ring
    have h6 : x / (1 - x) ≤ 4 * x := by
      have h7 : 0 ≤ x * (3 - 4 * x) := mul_nonneg (le_of_lt hgt) (by linarith)
      have hne : (1 - x) ≠ 0 := by nlinarith
      field_simp [hne]
      nlinarith
    have h8 : Real.log (1 - x)⁻¹ ≤ x / (1 - x) := by linarith [h4, h5]
    rw [h2, h3, abs_of_pos hgt]
    linarith

lemma rf_bound (b t : ℝ) (hb : b ∈ Set.Ioo (-1) (3 / 2)) (ht : t ∈ Set.Icc 0 1) : |rf b t| ≤ 12 := by
  have hσ0 : 0 ≤ rs t := rs_nonneg ht
  have hσ1 : rs t ≤ 1 / 4 := rs_le_quarter t
  have hbabs : |b| ≤ 3 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  rcases eq_or_ne (rs t) 0 with hσ | hσ
  · simp [rf, hσ]
  · have hmul : |b| * rs t ≤ 3 / 2 * (1 / 4) := mul_le_mul hbabs hσ1 hσ0 (by norm_num)
    have hxb : |2 * b * rs t| ≤ 3 / 4 := by
      have h1 : 2 * |b| * rs t ≤ 3 / 4 := by nlinarith
      have h2 : |2 * b * rs t| = 2 * |b| * rs t := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg hσ0] <;> ring
      rw [h2]
      exact h1
    have hxb' := abs_le.mp hxb
    have hlog := log_abs_le (2 * b * rs t) (by linarith [hxb'.1]) (by linarith [hxb'.2])
    have : |rf b t| = |Real.log (1 - 2 * b * rs t)| / |rs t| := by
      simp only [rf, abs_div, abs_neg]
    rw [this]
    have hdiv : |Real.log (1 - 2 * b * rs t)| / |rs t| ≤ (4 * |2 * b * rs t|) / |rs t| :=
      div_le_div_of_nonneg_right hlog (abs_nonneg _)
    have h4 : |2 * b * rs t| = 2 * |b| * |rs t| := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] <;> ring
    have hcancel : (4 * |2 * b * rs t|) / |rs t| = 4 * (2 * |b|) := by
      rw [h4]
      field_simp [abs_ne_zero.mpr hσ] <;> ring
    rw [hcancel] at hdiv
    nlinarith [abs_nonneg b]

lemma rg_bound (b t : ℝ) (hb : b ∈ Set.Ioo (-1) (3 / 2)) (ht : t ∈ Set.Icc 0 1) : |rg b t| ≤ 8 := by
  have hσ0 : 0 ≤ rs t := rs_nonneg ht
  have hσ1 : rs t ≤ 1 / 4 := rs_le_quarter t
  have hbabs : |b| < 3 / 2 := by
    rw [abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  have hden : 1 / 4 ≤ |1 - 2 * b * rs t| := by
    have h1 : (1:ℝ) - 2 * b * rs t ≥ 1 / 4 := by
      have hmul : |b| * rs t ≤ 3 / 2 * (1 / 4) :=
        mul_le_mul (le_of_lt hbabs) hσ1 hσ0 (by norm_num)
      have h3 : 2 * b * rs t ≤ 2 * |b| * rs t := by
        have := mul_le_mul_of_nonneg_right (le_abs_self b) hσ0
        nlinarith
      nlinarith
    have h1' : (0:ℝ) ≤ 1 - 2 * b * rs t := by linarith [h1]
    linarith [abs_of_nonneg h1']
  rcases eq_or_ne (rs t) 0 with hσ | hσ
  · simp [rg, hσ]
  · have hne2 : |1 - 2 * b * rs t| ≠ 0 := by
      intro hc
      rw [hc] at hden
      norm_num at hden
    have h1 : |rg b t| = |2 * rs t| / |(1 - 2 * b * rs t) * rs t| := by
      simp only [rg, abs_div]
    have h2 : |2 * rs t| / |(1 - 2 * b * rs t) * rs t| = 2 / |1 - 2 * b * rs t| := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp [abs_ne_zero.mpr hσ, hne2] <;> ring
    rw [h1, h2]
    have h3 : 2 / |1 - 2 * b * rs t| ≤ 2 / (1 / 4) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact hden
    linarith

lemma rf_measurable (b : ℝ) : Measurable (rf b) := by
  show Measurable (fun t : ℝ => -Real.log (1 - 2 * b * (t * (1 - t))) / (t * (1 - t)))
  have h1 : Measurable (fun t : ℝ => 1 - 2 * b * (t * (1 - t))) := by fun_prop
  exact ((Real.measurable_log.comp h1).neg).div (by fun_prop)

lemma rg_measurable (b : ℝ) : Measurable (rg b) := by
  show Measurable (fun t : ℝ => 2 * (t * (1 - t)) / ((1 - 2 * b * (t * (1 - t))) * (t * (1 - t))))
  exact (by fun_prop : Measurable (fun t : ℝ => 2 * (t * (1 - t)))).div
    (by fun_prop : Measurable (fun t : ℝ => (1 - 2 * b * (t * (1 - t))) * (t * (1 - t))))

lemma uIoc_sub_Icc : Set.uIoc (0:ℝ) 1 ⊆ Set.Icc 0 1 := by
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  intro t ht
  exact Set.mem_Icc.mpr ⟨le_of_lt (Set.mem_Ioc.mp ht).1, (Set.mem_Ioc.mp ht).2⟩

lemma rf_integrable (b : ℝ) (hb : b ∈ Set.Ioo (-1) (3 / 2)) :
    IntervalIntegrable (rf b) MeasureTheory.volume 0 1 := by
  have hms : MeasureTheory.AEStronglyMeasurable (rf b)
      (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1)) :=
    (rf_measurable b).aestronglyMeasurable
  have hfin : MeasureTheory.volume (Set.uIoc (0:ℝ) 1) < ⊤ := by
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact measure_Ioc_lt_top
  have hbd : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1), ‖rf b t‖ ≤ 12 := by
    filter_upwards [MeasureTheory.ae_restrict_mem (by simp)] with t ht
    exact rf_bound b t hb (uIoc_sub_Icc ht)
  have hOn : MeasureTheory.IntegrableOn (rf b) (Set.uIoc (0:ℝ) 1) MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.of_bound hfin hms 12 hbd
  exact intervalIntegrable_iff.mpr hOn

lemma rg_integrable (b : ℝ) (hb : b ∈ Set.Ioo (-1) (3 / 2)) :
    IntervalIntegrable (rg b) MeasureTheory.volume 0 1 := by
  have hms : MeasureTheory.AEStronglyMeasurable (rg b)
      (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1)) :=
    (rg_measurable b).aestronglyMeasurable
  have hfin : MeasureTheory.volume (Set.uIoc (0:ℝ) 1) < ⊤ := by
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact measure_Ioc_lt_top
  have hbd : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1), ‖rg b t‖ ≤ 8 := by
    filter_upwards [MeasureTheory.ae_restrict_mem (by simp)] with t ht
    exact rg_bound b t hb (uIoc_sub_Icc ht)
  have hOn : MeasureTheory.IntegrableOn (rg b) (Set.uIoc (0:ℝ) 1) MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.of_bound hfin hms 8 hbd
  exact intervalIntegrable_iff.mpr hOn

lemma param_deriv (b : ℝ) (hb : b ∈ Set.Ioo (-1) (3 / 2)) :
    HasDerivAt (fun w => ∫ t in (0:ℝ)..1, rf w t) (∫ t in (0:ℝ)..1, rg b t) b := by
  set s : Set ℝ := Set.Ioo (-1) (3 / 2)
  have hs : s ∈ nhds b := by
    have : IsOpen s := by
      change IsOpen (Set.Ioo (-1) (3 / 2))
      exact isOpen_Ioo
    exact this.mem_nhds (by simpa [s] using hb)
  have hFm : ∀ᶠ x in nhds b,
      MeasureTheory.AEStronglyMeasurable (rf x) (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1)) := by
    apply Filter.Eventually.of_forall
    intro x
    exact (rf_measurable x).aestronglyMeasurable
  have hF'm : MeasureTheory.AEStronglyMeasurable (rg b)
      (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1)) :=
    (rg_measurable b).aestronglyMeasurable
  have hFi : IntervalIntegrable (rf b) MeasureTheory.volume 0 1 := rf_integrable b hb
  have hbound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0:ℝ) 1 → ∀ x ∈ s, ‖rg x t‖ ≤ 8 := by
    apply MeasureTheory.ae_of_all
    intro t ht x hx
    exact rg_bound x t (by simpa [s] using hx) (uIoc_sub_Icc ht)
  have hCi : IntervalIntegrable (fun _ : ℝ => (8:ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hdiff : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0:ℝ) 1 →
      ∀ x ∈ s, HasDerivAt (fun w => rf w t) (rg x t) x := by
    apply MeasureTheory.ae_of_all
    intro t ht x hx
    have hσ1 : rs t ≤ 1 / 4 := rs_le_quarter t
    have hpos : 0 < 1 - 2 * x * rs t := by
      have hxabs : |x| < 3 / 2 := by
        have hx' : x ∈ Set.Ioo (-1) (3 / 2) := by simpa [s] using hx
        rw [abs_lt]
        constructor <;> linarith [hx'.1, hx'.2]
      have hmul : |x| * rs t ≤ 3 / 2 * (1 / 4) :=
        mul_le_mul (le_of_lt hxabs) hσ1 (rs_nonneg (uIoc_sub_Icc ht)) (by norm_num)
      have h2 : 2 * |x| * rs t ≤ 3 / 4 := by nlinarith
      have h3 : x * rs t ≤ |x| * rs t := by
        have := mul_le_mul_of_nonneg_right (le_abs_self x) (rs_nonneg (uIoc_sub_Icc ht))
        nlinarith
      nlinarith
    exact f_deriv x t hpos
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hFm hFi hF'm hbound hCi hdiff).2

lemma inner_alg (b t : ℝ) (hb : b ∈ Set.Ioo 0 1) :
    rC b * (1 / (1 + (rEta b * (t - 1 / 2)) ^ 2) * rEta b) = 2 / (1 - 2 * b * rs t) := by
  simp only [rs]
  have hb0 : 0 < b := hb.1
  have h2b : 0 < 2 - b := by linarith [hb.2]
  have hA : rC b * rEta b = 4 / (2 - b) := by
    have hs1 : Real.sqrt (b * (2 - b)) = Real.sqrt b * Real.sqrt (2 - b) :=
      Real.sqrt_mul (le_of_lt hb0) _
    have hs2 : Real.sqrt (b / (2 - b)) = Real.sqrt b / Real.sqrt (2 - b) :=
      Real.sqrt_div (le_of_lt hb0) _
    have hsm : Real.sqrt (2 - b) * Real.sqrt (2 - b) = 2 - b :=
      Real.mul_self_sqrt (le_of_lt h2b)
    have hsb : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb0)
    have hsd : Real.sqrt (2 - b) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2b)
    simp only [rC, rEta, hs1, hs2]
    have key : (2 / (Real.sqrt b * Real.sqrt (2 - b))) * (2 * (Real.sqrt b / Real.sqrt (2 - b)))
        = 4 / (Real.sqrt (2 - b) * Real.sqrt (2 - b)) := by
      field_simp [hsb, hsd] <;> ring
    rw [key, hsm]
  have hB : (rEta b * (t - 1 / 2)) ^ 2 = (4 * b / (2 - b)) * (t - 1 / 2) ^ 2 := by
    have hs2 : Real.sqrt (b / (2 - b)) ^ 2 = b / (2 - b) := by
      rw [pow_two]
      exact Real.mul_self_sqrt (div_nonneg (le_of_lt hb0) (le_of_lt h2b))
    simp only [rEta, mul_pow, hs2]
    ring
  have hne1 : (2 - b) ≠ 0 := by linarith
  have hne2 : 1 + (4 * b / (2 - b)) * (t - 1 / 2) ^ 2 ≠ 0 := by
    have h3 : 0 ≤ (4 * b / (2 - b)) * (t - 1 / 2) ^ 2 := by
      apply mul_nonneg
      · apply div_nonneg
        · nlinarith
        · nlinarith
      · exact sq_nonneg _
    nlinarith
  have hne3 : 1 - 2 * b * (t * (1 - t)) ≠ 0 := by
    have h4 : 0 ≤ 2 * b * (t - 1 / 2) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    nlinarith
  have hne4 : 1 + (rEta b * (t - 1 / 2)) ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (rEta b * (t - 1 / 2))]
  have hne5 : rEta b ≠ 0 := by
    have : 0 < Real.sqrt (b / (2 - b)) := Real.sqrt_pos.mpr (div_pos hb0 h2b)
    simp only [rEta]
    nlinarith
  rw [hB]
  have step : rC b * (1 / (1 + (4 * b / (2 - b)) * (t - 1 / 2) ^ 2) * rEta b)
      = rC b * rEta b / (1 + (4 * b / (2 - b)) * (t - 1 / 2) ^ 2) := by
    field_simp [hne2] <;> ring
  rw [step, hA]
  have hD : 1 - 2 * b * (t * (1 - t)) ≠ 0 := hne3
  rw [div_eq_div_iff hne2 hD]
  field_simp [hne1] <;> ring

lemma inner_deriv (b t : ℝ) (hb : b ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (rH b) (rg b t) t := by
  have h2b : 0 < 2 - b := by linarith [hb.2]
  have hb0 : 0 < b := hb.1
  have hlin : HasDerivAt (fun w : ℝ => rEta b * (w - 1 / 2)) (rEta b) t := by
    have h1 : HasDerivAt (fun w : ℝ => w - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    have h2 : HasDerivAt (fun w : ℝ => (w - 1 / 2) * rEta b) (1 * rEta b) t := h1.mul_const (rEta b)
    simpa [mul_comm] using h2
  have harc : HasDerivAt (fun w : ℝ => Real.arctan (rEta b * (w - 1 / 2)))
      (1 / (1 + (rEta b * (t - 1 / 2)) ^ 2) * rEta b) t := by
    have h := (Real.hasDerivAt_arctan (rEta b * (t - 1 / 2))).comp t hlin
    simpa [Function.comp_def] using h
  have hmul : HasDerivAt (fun w : ℝ => rC b * Real.arctan (rEta b * (w - 1 / 2)))
      (rC b * (1 / (1 + (rEta b * (t - 1 / 2)) ^ 2) * rEta b)) t :=
    harc.const_mul (rC b)
  have hval : rC b * (1 / (1 + (rEta b * (t - 1 / 2)) ^ 2) * rEta b) = rg b t := by
    have hne : rs t ≠ 0 := by
      simp only [rs]
      nlinarith [ht.1, ht.2]
    rw [rg_eq b t hne]
    exact inner_alg b t hb
  rw [hval] at hmul
  have hfun : rH b = fun w => rC b * Real.arctan (rEta b * (w - 1 / 2)) := rfl
  rw [hfun]
  exact hmul

lemma inner_eq (b : ℝ) (hb : b ∈ Set.Ioo 0 1) :
    ∫ t in (0:ℝ)..1, rg b t =
      4 * Real.arctan (Real.sqrt (b / (2 - b))) / Real.sqrt (b * (2 - b)) := by
  have hb' : b ∈ Set.Ioo (-1) (3 / 2) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hcont : ContinuousOn (rH b) (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    unfold rH
    fun_prop
  have hderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (rH b) (rg b x) x := fun x hx =>
    inner_deriv b x hb hx
  have hint : IntervalIntegrable (rg b) MeasureTheory.volume 0 1 := rg_integrable b hb'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := 0) (b := 1) (f := rH b) (f' := rg b) (by norm_num) hcont hderiv hint
  have h2b : 0 < 2 - b := by linarith [hb.2]
  have hb0 : 0 < b := hb.1
  have h1 : rH b 1 = rC b * Real.arctan (Real.sqrt (b / (2 - b))) := by
    have : rEta b * (1 - 1 / 2) = Real.sqrt (b / (2 - b)) := by
      simp only [rEta]
      ring
    unfold rH
    rw [this]
  have h0 : rH b 0 = -(rC b * Real.arctan (Real.sqrt (b / (2 - b)))) := by
    have : rEta b * (0 - 1 / 2) = -Real.sqrt (b / (2 - b)) := by
      simp only [rEta]
      ring
    unfold rH
    rw [this, Real.arctan_neg]
    ring
  rw [hftc, h1, h0]
  have hs : Real.sqrt (b * (2 - b)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos hb0 h2b))
  simp only [rC]
  field_simp [hs] <;> ring

lemma arcsin_sqrt_eq (b : ℝ) (hb : b ∈ Set.Ioo 0 1) :
    Real.arcsin (Real.sqrt (b / 2)) = Real.arctan (Real.sqrt (b / (2 - b))) := by
  have hb0 : 0 < b := hb.1
  have h2b : 0 < 2 - b := by linarith [hb.2]
  have hb2 : 0 < b / 2 := div_pos hb0 (by norm_num)
  have hsq : Real.sqrt (b / 2) ^ 2 = b / 2 := by
    rw [pow_two]
    exact Real.mul_self_sqrt (le_of_lt hb2)
  have hx : Real.sqrt (b / 2) ∈ Set.Ioo (-(1:ℝ)) 1 := by
    constructor
    · nlinarith [Real.sqrt_nonneg (b / 2)]
    · nlinarith [hsq, sq_nonneg (Real.sqrt (b / 2) - 1)]
  rw [Real.arcsin_eq_arctan hx]
  have harg : Real.sqrt (b / 2) / Real.sqrt (1 - (Real.sqrt (b / 2)) ^ 2)
      = Real.sqrt (b / (2 - b)) := by
    rw [hsq]
    have h3 : 1 - b / 2 = (2 - b) / 2 := by ring
    rw [h3]
    have hs1 : Real.sqrt ((2 - b) / 2) = Real.sqrt (2 - b) / Real.sqrt 2 :=
      Real.sqrt_div (le_of_lt h2b) _
    have hs2 : Real.sqrt (b / 2) = Real.sqrt b / Real.sqrt 2 :=
      Real.sqrt_div (le_of_lt hb0) _
    have hs3 : Real.sqrt b / Real.sqrt (2 - b) = Real.sqrt (b / (2 - b)) :=
      (Real.sqrt_div (le_of_lt hb0) _).symm
    rw [hs1, hs2]
    have h4 : Real.sqrt 2 ≠ 0 := by positivity
    have h5 : Real.sqrt (2 - b) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2b)
    have h6 : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb0)
    have h7 : Real.sqrt b / Real.sqrt 2 / (Real.sqrt (2 - b) / Real.sqrt 2)
        = Real.sqrt b / Real.sqrt (2 - b) := by
      field_simp [h4, h5, h6] <;> ring
    rw [h7, hs3]
  rw [harg]

lemma rG_deriv (b : ℝ) (hb : b ∈ Set.Ioo 0 1) :
    HasDerivAt rG (4 * Real.arctan (Real.sqrt (b / (2 - b))) / Real.sqrt (b * (2 - b))) b := by
  have hb0 : 0 < b := hb.1
  have h2b : 0 < 2 - b := by linarith [hb.2]
  have hb2 : 0 < b / 2 := div_pos hb0 (by norm_num)
  have hsq : Real.sqrt (b / 2) ^ 2 = b / 2 := by
    rw [pow_two]
    exact Real.mul_self_sqrt (le_of_lt hb2)
  have h1 : HasDerivAt (fun w : ℝ => Real.sqrt (w / 2))
      (1 / (2 * Real.sqrt (b / 2)) * (1 / 2)) b := by
    have hinner : HasDerivAt (fun w : ℝ => w / 2) (1 / 2) b :=
      (hasDerivAt_id b).div_const 2
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt x) (1 / (2 * Real.sqrt (b / 2))) (b / 2) :=
      Real.hasDerivAt_sqrt (ne_of_gt hb2)
    have h := hsqrt.comp b hinner
    simpa [Function.comp_def] using h
  have hx1 : Real.sqrt (b / 2) ≠ -1 := by nlinarith [Real.sqrt_nonneg (b / 2)]
  have hx2 : Real.sqrt (b / 2) ≠ 1 := by
    intro hc
    have : Real.sqrt (b / 2) ^ 2 = 1 := by rw [hc]; ring
    nlinarith
  have h2 : HasDerivAt (fun w : ℝ => Real.arcsin (Real.sqrt (w / 2)))
      ((1 / Real.sqrt (1 - (Real.sqrt (b / 2)) ^ 2)) * (1 / (2 * Real.sqrt (b / 2)) * (1 / 2))) b := by
    have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.sqrt (b / 2)) ^ 2))
        (Real.sqrt (b / 2)) :=
      Real.hasDerivAt_arcsin hx1 hx2
    have h := harc.comp b h1
    simpa [Function.comp_def] using h
  have h3 : HasDerivAt (fun w : ℝ => (Real.arcsin (Real.sqrt (w / 2))) ^ 2)
      (2 * Real.arcsin (Real.sqrt (b / 2)) *
        ((1 / Real.sqrt (1 - (Real.sqrt (b / 2)) ^ 2)) * (1 / (2 * Real.sqrt (b / 2)) * (1 / 2)))) b := by
    simpa [pow_one] using h2.fun_pow 2
  have h4 : HasDerivAt (fun w : ℝ => 4 * (Real.arcsin (Real.sqrt (w / 2))) ^ 2)
      (4 * (2 * Real.arcsin (Real.sqrt (b / 2)) *
        ((1 / Real.sqrt (1 - (Real.sqrt (b / 2)) ^ 2)) * (1 / (2 * Real.sqrt (b / 2)) * (1 / 2))))) b :=
    h3.const_mul 4
  have hfun : rG = fun w : ℝ => 4 * (Real.arcsin (Real.sqrt (w / 2))) ^ 2 := rfl
  rw [hfun]
  have hprod : Real.sqrt (1 - b / 2) * Real.sqrt (b / 2) = Real.sqrt (b * (2 - b)) / 2 := by
    have ha : 0 ≤ 1 - b / 2 := by linarith
    rw [← Real.sqrt_mul ha (b / 2)]
    have h : (1 - b / 2) * (b / 2) = b * (2 - b) / 4 := by ring
    rw [h]
    have h4 : Real.sqrt (b * (2 - b) / 4) = Real.sqrt (b * (2 - b)) / 2 := by
      rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ b * (2 - b)) 4]
      have h5 : Real.sqrt (4:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h5]
    rw [h4]
  have hR1 : Real.sqrt (1 - (Real.sqrt (b / 2)) ^ 2) = Real.sqrt (1 - b / 2) := by rw [hsq]
  have h6 : Real.sqrt (b / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb2)
  have h7 : Real.sqrt (1 - b / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have h8 : Real.sqrt (b * (2 - b)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hb0 h2b))
  have step1 : 4 * (2 * Real.arcsin (Real.sqrt (b / 2)) *
      ((1 / Real.sqrt (1 - b / 2)) * (1 / (2 * Real.sqrt (b / 2)) * (1 / 2))))
      = 2 * Real.arcsin (Real.sqrt (b / 2)) / (Real.sqrt (1 - b / 2) * Real.sqrt (b / 2)) := by
    field_simp [h6, h7] <;> ring
  have step2 : 2 * Real.arcsin (Real.sqrt (b / 2)) / (Real.sqrt (1 - b / 2) * Real.sqrt (b / 2))
      = 4 * Real.arcsin (Real.sqrt (b / 2)) / Real.sqrt (b * (2 - b)) := by
    rw [hprod]
    field_simp [h8] <;> ring
  rw [hR1, step1, step2, arcsin_sqrt_eq b hb] at h4
  exact h4

lemma rF_zero : rF 0 = 0 := by
  have h : ∀ t : ℝ, rf 0 t = 0 := fun t => rf_zero t
  simp only [rF]
  rw [intervalIntegral.integral_congr (fun t _ => h t)]
  simp

lemma rG_zero : rG 0 = 0 := by
  simp [rG, Real.arcsin_zero]

lemma rG_one : rG 1 = Real.pi ^ 2 / 4 := by
  have h12 : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
    have h : Real.sqrt (2:ℝ) ≠ 0 := by positivity
    field_simp [h] <;> nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hsin : Real.sqrt (1 / 2) = Real.sin (Real.pi / 4) := by
    rw [h12, Real.sin_pi_div_four]
  have harc : Real.arcsin (Real.sqrt (1 / 2)) = Real.pi / 4 := by
    rw [hsin]
    exact Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  simp only [rG]
  rw [harc]
  field_simp <;> ring

theorem main : ∫ t in (0 : ℝ)..1, -Real.log (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) = Real.pi ^ 2 / 4 := by
  have hcongr : Set.EqOn (fun t : ℝ => -Real.log (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)))
      (rf 1) (Set.uIcc 0 1) := fun t _ => (rf_one t).symm
  rw [intervalIntegral.integral_congr hcongr]
  have hF1 : (∫ t in (0:ℝ)..1, rf 1 t) = rF 1 := rfl
  rw [hF1]
  have hK : rF 1 = rG 1 := by
    have hcont : ContinuousOn (fun b => rF b - rG b) (Set.Icc 0 1) := by
      apply ContinuousOn.sub
      · have hd : DifferentiableOn ℝ rF (Set.Ioo (-1) (3 / 2)) := by
          intro x hx
          exact (param_deriv x hx).differentiableAt.differentiableWithinAt
        exact hd.continuousOn.mono (by intro t ht; constructor <;> linarith [ht.1, ht.2])
      · have hg : Continuous rG := by
          unfold rG
          continuity
        exact hg.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1,
        HasDerivAt (fun b => rF b - rG b) ((fun _ => (0:ℝ)) x) x := by
      intro x hx
      have h1 : HasDerivAt rF (∫ t in (0:ℝ)..1, rg x t) x :=
        param_deriv x ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      have h2 : HasDerivAt rG
          (4 * Real.arctan (Real.sqrt (x / (2 - x))) / Real.sqrt (x * (2 - x))) x :=
        rG_deriv x hx
      have h3 : HasDerivAt (fun b => rF b - rG b)
          ((∫ t in (0:ℝ)..1, rg x t) -
            (4 * Real.arctan (Real.sqrt (x / (2 - x))) / Real.sqrt (x * (2 - x)))) x :=
        h1.sub h2
      have h4 : (∫ t in (0:ℝ)..1, rg x t) =
          4 * Real.arctan (Real.sqrt (x / (2 - x))) / Real.sqrt (x * (2 - x)) :=
        inner_eq x hx
      rw [h4] at h3
      simpa using h3
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (a := 0) (b := 1) (f := fun b => rF b - rG b) (f' := fun _ => (0:ℝ))
      (by norm_num) hcont hderiv (continuous_const.intervalIntegrable 0 1)
    have hs : (∫ y in (0:ℝ)..1, (fun _ => (0:ℝ)) y) = 0 := by simp
    rw [hs] at hftc
    rw [rF_zero, rG_zero] at hftc
    linarith
  rw [hK, rG_one]


end SphereLib.Internal.Spectral.RenyiTwoEntropyIntegral.RenyiTwoIntegralEvaluation
