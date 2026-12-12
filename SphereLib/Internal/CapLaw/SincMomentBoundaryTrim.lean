import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.CapLaw.SincKernelFormBound
import SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping

/-! leaf TRIM_whole of blueprint TRIM -/

namespace SphereLib.Internal.CapLaw.SincMomentBoundaryTrim


-- Cutting the sinc kernel down to the window (1, R₁) × (1, R₂) changes the n-th cyclic moment
-- by at most C √(1 + log R₁ + log R₂).  Compare the sinc kernel X with the windowed kernel
-- Y = X · 1_{(1,R₁)×(1,R₂)}; the cyclic moment of Y over the big rectangle is the cyclic moment
-- of X over the window, so CYCTEL bounds the difference by 2n · √(hsNormSq (X − Y)) ·
-- max (√hsNormSq X) (√hsNormSq Y).  Three HS bounds finish: both kernels have squared HS norm at
-- most (4/π²)·(1 + log R₁ + log R₂), while X − Y, supported on the strips u ≤ 1 or v ≤ 1, has
-- squared HS norm at most the constant 16/π².  Each HS bound integrates a pointwise majorant.

-- 1. Pointwise bounds for the sinc kernel.
theorem sincKernel_eq_sinc (u v : ℝ) :
    SphereLib.Slepian.sincKernel u v = Real.sinc (u + v) / Real.pi := by
  by_cases h : u + v = 0
  · simp [SphereLib.Slepian.sincKernel, h, Real.sinc_zero]
  · rw [SphereLib.Slepian.sincKernel, ite_eq_right h, Real.sinc_of_ne_zero h]
    field_simp [h, Real.pi_ne_zero]
/-- The weight `(1 + x)²` makes `sinc` square integrable: `sinc x ^ 2 * (1 + x) ^ 2 ≤ 4`. -/
theorem sinc_sq_mul_le (x : ℝ) (hx : 0 ≤ x) : Real.sinc x ^ 2 * (1 + x) ^ 2 ≤ 4 := by
  by_cases hx1 : x ≤ 1
  · have hbase : Real.sinc x ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sinc_le_one x, sq_abs (Real.sinc x), abs_nonneg (Real.sinc x)]
    have hden : (1 + x) ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul hbase hden (sq_nonneg (1 + x)) (by norm_num)]
  · have hxgt : 1 < x := lt_of_not_ge hx1
    have hxne : x ≠ 0 := ne_of_gt (by linarith : (0:ℝ) < x)
    have hs : Real.sinc x ^ 2 * (1 + x) ^ 2
        = (Real.sin x ^ 2 * (1 + x) ^ 2) / x ^ 2 := by
      rw [Real.sinc_of_ne_zero hxne]
      field_simp [hxne]
    have hsin : Real.sin x ^ 2 ≤ 1 := by
      nlinarith [Real.sin_le_one x, Real.neg_one_le_sin x, sq_abs (Real.sin x),
        abs_nonneg (Real.sin x)]
    have h1 : Real.sin x ^ 2 * (1 + x) ^ 2 ≤ (1 + x) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hsin (sq_nonneg (1 + x))
    have h2 : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have hnum : Real.sin x ^ 2 * (1 + x) ^ 2 ≤ 4 * x ^ 2 := le_trans h1 h2
    have hdiv : (Real.sin x ^ 2 * (1 + x) ^ 2) / x ^ 2 ≤ (4 * x ^ 2) / x ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg x)
    have hcancel : (4 * x ^ 2) / x ^ 2 = (4:ℝ) := by field_simp [pow_ne_zero 2 hxne]
    rw [hs]
    linarith

/-- Square-integrable majorant of the sinc kernel on the positive quadrant. -/
theorem sincKernel_sq_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    SphereLib.Slepian.sincKernel u v ^ 2 ≤ 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2) := by
  have hstep : Real.sinc (u + v) ^ 2 * (1 + (u + v)) ^ 2 ≤ 4 :=
    sinc_sq_mul_le (u + v) (add_nonneg hu hv)
  rw [sincKernel_eq_sinc, div_pow]
  have hpi : (0:ℝ) < Real.pi ^ 2 := by positivity
  have hpos : (0:ℝ) < (1 + u + v) ^ 2 := by positivity
  rw [div_le_div_iff₀ hpi (mul_pos hpi hpos)]
  have hsq : (1 + (u + v)) ^ 2 = (1 + u + v) ^ 2 := by ring
  nlinarith [le_of_lt hpi, sq_nonneg (Real.pi ^ 2)]

-- 2. One-dimensional integrals.
/-- `∫₀^b (c + y)^{-2} dy = 1/c - 1/(c + b)`. -/
theorem interval_inv_sq (c b : ℝ) (hc : 0 < c) (hb : 0 ≤ b) :
    ∫ y in (0:ℝ)..b, 1 / (c + y) ^ 2 = 1 / c - 1 / (c + b) := by
  have key : ∀ y : ℝ, 1 / (c + y) ^ 2 = (c + y) ^ (-2:ℤ) := by
    intro y
    simp [zpow_neg, div_eq_mul_inv]
  conv_lhs => congr; ext y; rw [key y]
  have hshift : (∫ y in (0:ℝ)..b, (c + y) ^ (-2:ℤ))
      = ∫ x in (c + (0:ℝ))..(c + b), x ^ (-2:ℤ) :=
    intervalIntegral.integral_comp_add_left (f := fun x : ℝ => x ^ (-2:ℤ)) (a := (0:ℝ)) (b := b)
      (d := c)
  rw [hshift, add_zero]
  have hz := integral_zpow (a := c) (b := c + b) (n := (-2:ℤ))
    (Or.inr ⟨by norm_num, by
      rw [Set.uIcc_of_le (by linarith)]
      exact fun hh => lt_irrefl (0:ℝ) (lt_of_lt_of_le hc (Set.mem_Icc.mp hh).1)⟩)
  rw [hz]
  norm_num
  field_simp [ne_of_gt hc, ne_of_gt (by linarith : (0:ℝ) < c + b)]
  ring

/-- `∫₀^R dx/(1 + x) = log(1 + R)`. -/
theorem interval_one_add_inv (R : ℝ) (hR : 0 ≤ R) :
    ∫ x in (0:ℝ)..R, (1 + x)⁻¹ = Real.log (1 + R) := by
  have hshift : (∫ x in (0:ℝ)..R, (1 + x)⁻¹) = ∫ y in ((1:ℝ) + 0)..(1 + R), y⁻¹ :=
    intervalIntegral.integral_comp_add_left (f := fun y : ℝ => y⁻¹) (a := (0:ℝ)) (b := R) (d := 1)
  rw [hshift, add_zero, integral_inv_of_pos (by norm_num) (by linarith), div_one]

/-- Set integral over an open interval equals the interval integral. -/
theorem setIoo_integral_eq_interval (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  have hset : ∫ x in Set.Ioo a b, f x = ∫ x in Set.Ioc a b, f x := by
    rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  rw [hset]
  exact (intervalIntegral.integral_of_le hab).symm

-- 3. Bounded measurable functions on rectangles: integrability and Fubini.
/-- On a rectangle the restricted volume measure is the product of the restricted line measures. -/
theorem rect_prod_restrict (a b : ℝ) :
    MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)
      = (MeasureTheory.volume.restrict (Set.Ioo 0 a)).prod
          (MeasureTheory.volume.restrict (Set.Ioo 0 b)) := by
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]

/-- A bounded measurable function on a rectangle is integrable there. -/
theorem rect_integrable (H : ℝ → ℝ → ℝ) (a b : ℝ)
    (hHm : Measurable (Function.uncurry (fun u v : ℝ => H u v))) (C : ℝ)
    (hC : ∀ u v, u ∈ Set.Ioo 0 a → v ∈ Set.Ioo 0 b → |H u v| ≤ C) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => H p.1 p.2)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 a)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 b))) := by
  rw [← rect_prod_restrict a b]
  refine MeasureTheory.Measure.integrableOn_of_bounded ?_ hHm.aestronglyMeasurable (M := C) ?_
  · have h : MeasureTheory.volume (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)
        = MeasureTheory.volume (Set.Ioo 0 a) * MeasureTheory.volume (Set.Ioo 0 b) :=
      MeasureTheory.Measure.prod_prod _ _
    rw [h, Real.volume_Ioo, Real.volume_Ioo]

    exact ENNReal.mul_ne_top (by simp) (by simp)
  · refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
    intro p hp
    rw [Real.norm_eq_abs]
    exact hC p.1 p.2 (Set.mem_prod.mp hp).1 (Set.mem_prod.mp hp).2

/-- Fubini on a rectangle for a bounded measurable function. -/
theorem rect_fubini (H : ℝ → ℝ → ℝ) (a b : ℝ)
    (hHm : Measurable (Function.uncurry (fun u v : ℝ => H u v))) (C : ℝ)
    (hC : ∀ u v, u ∈ Set.Ioo 0 a → v ∈ Set.Ioo 0 b → |H u v| ≤ C) :
    ∫ p in Set.Ioo 0 a ×ˢ Set.Ioo 0 b, H p.1 p.2
      = ∫ x in Set.Ioo 0 a, ∫ y in Set.Ioo 0 b, H x y := by
  rw [rect_prod_restrict a b]
  exact MeasureTheory.integral_prod (fun p : ℝ × ℝ => H p.1 p.2)
    (rect_integrable H a b hHm C hC)

/-- On a rectangle, `∫∫ F ² ≤ ∫∫ M` when `F ² ≤ M` pointwise and `M` is bounded. -/
theorem integral_sq_le_majorant (F M : ℝ → ℝ → ℝ) (a b : ℝ)
    (hFm : Measurable (Function.uncurry (fun u v : ℝ => F u v)))
    (hMm : Measurable (Function.uncurry (fun u v : ℝ => M u v))) (C : ℝ)
    (hMC : ∀ u v, u ∈ Set.Ioo 0 a → v ∈ Set.Ioo 0 b → |M u v| ≤ C)
    (hFM : ∀ u v, u ∈ Set.Ioo 0 a → v ∈ Set.Ioo 0 b → F u v ^ 2 ≤ M u v) :
    ∫ p in Set.Ioo 0 a ×ˢ Set.Ioo 0 b, F p.1 p.2 ^ 2
      ≤ ∫ p in Set.Ioo 0 a ×ˢ Set.Ioo 0 b, M p.1 p.2 := by
  have hFC : ∀ u v, u ∈ Set.Ioo 0 a → v ∈ Set.Ioo 0 b → |F u v ^ 2| ≤ C := by
    intro u v hu hv
    rw [abs_of_nonneg (sq_nonneg _)]
    exact le_trans (hFM u v hu hv) (le_trans (le_abs_self _) (hMC u v hu hv))
  refine MeasureTheory.integral_mono_ae ?_ ?_ ?_
  · rw [rect_prod_restrict a b]
    exact rect_integrable (fun u v => F u v ^ 2) a b (hFm.pow_const 2) C hFC
  · rw [rect_prod_restrict a b]
    exact rect_integrable M a b hMm C hMC
  · exact MeasureTheory.ae_restrict_of_forall_mem (by measurability)
      (fun p hp => hFM p.1 p.2 (Set.mem_prod.mp hp).1 (Set.mem_prod.mp hp).2)

-- 4. The windowed kernel and the moment identification.
/-- The sinc kernel cut off to the window `(1, R₁) × (1, R₂)`. -/
noncomputable def winKernel (R₁ R₂ u v : ℝ) : ℝ :=
  if (1 < u ∧ u < R₁) ∧ (1 < v ∧ v < R₂) then SphereLib.Slepian.sincKernel u v else 0

/-- The windowed kernel is the sinc kernel times the two window indicators. -/
theorem winKernel_eq (R₁ R₂ u v : ℝ) :
    winKernel R₁ R₂ u v = (if 1 < u ∧ u < R₁ then (1:ℝ) else 0)
        * (if 1 < v ∧ v < R₂ then (1:ℝ) else 0) * SphereLib.Slepian.sincKernel u v := by
  by_cases h1 : 1 < u ∧ u < R₁ <;> by_cases h2 : 1 < v ∧ v < R₂ <;> simp [winKernel, h1, h2]
theorem winKernel_abs_le (R₁ R₂ u v : ℝ) :
    |winKernel R₁ R₂ u v| ≤ |SphereLib.Slepian.sincKernel u v| := by
  by_cases h : (1 < u ∧ u < R₁) ∧ (1 < v ∧ v < R₂) <;> simp [winKernel, h]
theorem winKernel_sq_le (R₁ R₂ u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    winKernel R₁ R₂ u v ^ 2 ≤ 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2) := by
  by_cases h : (1 < u ∧ u < R₁) ∧ (1 < v ∧ v < R₂)
  · have hz : winKernel R₁ R₂ u v = SphereLib.Slepian.sincKernel u v := by simp [winKernel, h]
    rw [hz]
    exact sincKernel_sq_le u v hu hv
  · have hz : winKernel R₁ R₂ u v ^ 2 = 0 := by simp [winKernel, h]
    rw [hz]
    exact le_of_lt (by positivity : (0:ℝ) < 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2))

/-- A product of `0`/`1` factors is `1` exactly when every condition holds. -/
theorem ite_prod_one (n : ℕ) (P : Fin n → Prop) [DecidablePred P] :
    (∏ i : Fin n, (if P i then (1:ℝ) else 0)) = (if ∀ i, P i then (1:ℝ) else 0) := by
  by_cases h : ∀ i, P i
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i _ => if_pos (h i))
  · rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ (not_forall.mp h).choose)
      (if_neg (not_forall.mp h).choose_spec)

/-- The cyclic product of windowed kernel values factors as the sinc product times one
`0`/`1` window factor per axis. -/
theorem winKernel_prod_factor (R₁ R₂ : ℝ) (n : ℕ) (u v : Fin n → ℝ) :
    (∏ i : Fin n, winKernel R₁ R₂ (u i) (v i) * winKernel R₁ R₂ (u i) (v (finRotate n i)))
      = (∏ i : Fin n, SphereLib.Slepian.sincKernel (u i) (v i)
            * SphereLib.Slepian.sincKernel (u i) (v (finRotate n i)))
        * (if ∀ i, 1 < u i ∧ u i < R₁ then (1:ℝ) else 0)
        * (if ∀ i, 1 < v i ∧ v i < R₂ then (1:ℝ) else 0) := by
  have hindex : ∀ i : Fin n,
      winKernel R₁ R₂ (u i) (v i) * winKernel R₁ R₂ (u i) (v (finRotate n i))
        = (SphereLib.Slepian.sincKernel (u i) (v i)
            * SphereLib.Slepian.sincKernel (u i) (v (finRotate n i)))
          * (if 1 < u i ∧ u i < R₁ then (1:ℝ) else 0)
          * ((if 1 < v i ∧ v i < R₂ then (1:ℝ) else 0)
            * (if 1 < v (finRotate n i) ∧ v (finRotate n i) < R₂ then (1:ℝ) else 0)) := by
    intro i
    rw [winKernel_eq, winKernel_eq]
    by_cases h1 : 1 < u i ∧ u i < R₁ <;> by_cases h2 : 1 < v i ∧ v i < R₂ <;>
      by_cases h3 : 1 < v (finRotate n i) ∧ v (finRotate n i) < R₂ <;>
      simp [h1, h2, h3, mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.prod_congr rfl (fun i _ => hindex i)]
  simp only [Finset.prod_mul_distrib]
  rw [Equiv.prod_comp (finRotate n) (fun j => if 1 < v j ∧ v j < R₂ then (1:ℝ) else 0),
    ite_prod_one n (fun i => 1 < u i ∧ u i < R₁),
    ite_prod_one n (fun i => 1 < v i ∧ v i < R₂)]
  by_cases h : ∀ i : Fin n, 1 < v i ∧ v i < R₂ <;> simp [h]

-- Boxes of points of `Fin n → ℝ`; these are the domains of `cycMoment`.
def finBox (n : ℕ) (s r : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ : Fin n => Set.Ioo s r)
theorem mem_finBox (n : ℕ) (a : Fin n → ℝ) (s r : ℝ) :
    a ∈ finBox n s r ↔ ∀ i, s < a i ∧ a i < r := by
  simp [finBox]
theorem finBox_measurable (n : ℕ) (s r : ℝ) : MeasurableSet (finBox n s r) :=
  MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioo)

/-- The cyclic moment of the windowed kernel over the big rectangle is the cyclic moment of the
sinc kernel over the window: the window indicators in the integrand are exactly the indicator of
the small box. -/
theorem cycMoment_win (n : ℕ) (R₁ R₂ : ℝ) :
    SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (winKernel R₁ R₂)
      = SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
          SphereLib.Slepian.sincKernel := by
  change (∫ w in (finBox n 0 R₁) ×ˢ (finBox n 0 R₂),
      ∏ i : Fin n, winKernel R₁ R₂ (w.1 i) (w.2 i)
        * winKernel R₁ R₂ (w.1 i) (w.2 (finRotate n i)))
    = (∫ w in (finBox n 1 R₁) ×ˢ (finBox n 1 R₂),
      ∏ i : Fin n, SphereLib.Slepian.sincKernel (w.1 i) (w.2 i)
        * SphereLib.Slepian.sincKernel (w.1 i) (w.2 (finRotate n i)))
  have hsmall : ((finBox n 1 R₁) ×ˢ (finBox n 1 R₂)) ⊆ ((finBox n 0 R₁) ×ˢ (finBox n 0 R₂)) := by
    intro w hw
    have h1 : ∀ i, 1 < w.1 i ∧ w.1 i < R₁ :=
      (mem_finBox n w.1 1 R₁).mp ((Set.mem_prod.mp hw).1)
    have h2 : ∀ i, 1 < w.2 i ∧ w.2 i < R₂ :=
      (mem_finBox n w.2 1 R₂).mp ((Set.mem_prod.mp hw).2)
    exact Set.mem_prod.mpr
      ⟨(mem_finBox n w.1 0 R₁).mpr (fun i => ⟨by linarith [h1 i], (h1 i).2⟩),
        (mem_finBox n w.2 0 R₂).mpr (fun i => ⟨by linarith [h2 i], (h2 i).2⟩)⟩
  have hind : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
      Set.indicator ((finBox n 0 R₁) ×ˢ (finBox n 0 R₂)) (fun w => ∏ i : Fin n,
        winKernel R₁ R₂ (w.1 i) (w.2 i) * winKernel R₁ R₂ (w.1 i) (w.2 (finRotate n i))) w
      = Set.indicator ((finBox n 1 R₁) ×ˢ (finBox n 1 R₂)) (fun w => ∏ i : Fin n,
        SphereLib.Slepian.sincKernel (w.1 i) (w.2 i)
          * SphereLib.Slepian.sincKernel (w.1 i) (w.2 (finRotate n i))) w := by
    intro w
    by_cases hw' : w ∈ ((finBox n 1 R₁) ×ˢ (finBox n 1 R₂))
    · have hw : w ∈ ((finBox n 0 R₁) ×ˢ (finBox n 0 R₂)) := hsmall hw'
      rw [Set.indicator_of_mem hw _, Set.indicator_of_mem hw' _]
      have hu : ∀ i, 1 < w.1 i ∧ w.1 i < R₁ :=
        (mem_finBox n w.1 1 R₁).mp ((Set.mem_prod.mp hw').1)
      have hv : ∀ i, 1 < w.2 i ∧ w.2 i < R₂ :=
        (mem_finBox n w.2 1 R₂).mp ((Set.mem_prod.mp hw').2)
      rw [winKernel_prod_factor R₁ R₂ n w.1 w.2]
      simp [hu, hv]
    · by_cases hw : w ∈ ((finBox n 0 R₁) ×ˢ (finBox n 0 R₂))
      · rw [Set.indicator_of_mem hw _, Set.indicator_of_notMem hw' _]
        rw [winKernel_prod_factor R₁ R₂ n w.1 w.2]
        have hnot : ¬((∀ i, 1 < w.1 i ∧ w.1 i < R₁) ∧ (∀ i, 1 < w.2 i ∧ w.2 i < R₂)) :=
          fun hh => hw'
            ⟨(mem_finBox n w.1 1 R₁).mpr hh.1, (mem_finBox n w.2 1 R₂).mpr hh.2⟩
        rcases not_and_or.mp hnot with hA | hB
        · simp [hA]
        · simp [hB]
      · rw [Set.indicator_of_notMem hw _]
        rw [Set.indicator_of_notMem (fun hh => hw (hsmall hh)) _]
  rw [← MeasureTheory.integral_indicator ((finBox_measurable n 0 R₁).prod
      (finBox_measurable n 0 R₂)),
    ← MeasureTheory.integral_indicator ((finBox_measurable n 1 R₁).prod
      (finBox_measurable n 1 R₂))]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hind)

-- 5. Hilbert–Schmidt norm and form bound for the windowed kernel.
theorem winKernel_uncurry_measurable (R₁ R₂ : ℝ) :
    Measurable (Function.uncurry (fun u v : ℝ => winKernel R₁ R₂ u v)) := by
  have key : ∀ p : ℝ × ℝ,
      winKernel R₁ R₂ p.1 p.2
        = (Set.Ioo 1 R₁ ×ˢ Set.Ioo 1 R₂).indicator
            (fun q : ℝ × ℝ => SphereLib.Slepian.sincKernel q.1 q.2) p := by
    intro p
    have hdef : winKernel R₁ R₂ p.1 p.2
        = if (1 < p.1 ∧ p.1 < R₁) ∧ (1 < p.2 ∧ p.2 < R₂)
          then SphereLib.Slepian.sincKernel p.1 p.2 else 0 := rfl
    rw [hdef]
    by_cases hp : p ∈ Set.Ioo 1 R₁ ×ˢ Set.Ioo 1 R₂
    · have h1 : 1 < p.1 ∧ p.1 < R₁ := Set.mem_Ioo.mp ((Set.mem_prod.mp hp).1)
      have h2 : 1 < p.2 ∧ p.2 < R₂ := Set.mem_Ioo.mp ((Set.mem_prod.mp hp).2)
      simp [Set.indicator_of_mem hp, h1, h2]
    · have hnot : ¬((1 < p.1 ∧ p.1 < R₁) ∧ (1 < p.2 ∧ p.2 < R₂)) := by
        intro hh
        exact hp (Set.mem_prod.mpr ⟨Set.mem_Ioo.mpr hh.1, Set.mem_Ioo.mpr hh.2⟩)
      simp [Set.indicator_of_notMem hp, hnot]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (Set.Ioo 1 R₁ ×ˢ Set.Ioo 1 R₂).indicator
        (fun q : ℝ × ℝ => SphereLib.Slepian.sincKernel q.1 q.2) p) :=
    (SphereLib.Internal.CapLaw.SincKernelFormBound.sincKernel_uncurry_cont.measurable).indicator
      (by measurability)
  have heq : (Function.uncurry (fun u v : ℝ => winKernel R₁ R₂ u v))
      = (fun p : ℝ × ℝ =>
          (Set.Ioo 1 R₁ ×ˢ Set.Ioo 1 R₂).indicator
            (fun q : ℝ × ℝ => SphereLib.Slepian.sincKernel q.1 q.2) p) := by
    funext p
    exact key p
  rw [heq]
  exact hmeas

/-- The windowed kernel is Hilbert–Schmidt: it is dominated by the sinc kernel. -/
theorem isHS_winKernel (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    SphereLib.Analysis.IsHS (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (winKernel R₁ R₂) := by
  refine MeasureTheory.MemLp.of_le
    (SphereLib.Internal.CapLaw.SincKernelFormBound.main R₁ R₂ hR₁ hR₂).1
    (winKernel_uncurry_measurable R₁ R₂).aestronglyMeasurable ?_
  refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
  intro p hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact winKernel_abs_le R₁ R₂ p.1 p.2

/-- Integrating `(1_s f)²` over a bigger set gives `∫_s f²`. -/
theorem integral_indicator_sq (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsub : s ⊆ t) (f : ℝ → ℝ) :
    (∫ x in t, (s.indicator f x) ^ 2) = ∫ x in s, f x ^ 2 := by
  have hsq : ∀ x : ℝ, (s.indicator f x) ^ 2 = s.indicator (fun x => f x ^ 2) x := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [MeasureTheory.setIntegral_congr_fun ht (fun x _ => hsq x),
    MeasureTheory.setIntegral_indicator hs, Set.inter_eq_right.mpr hsub]

/-- The windowed kernel has form bound `1`, as a compression of the sinc kernel. -/
theorem formBound_winKernel (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    SphereLib.Analysis.FormBound (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (winKernel R₁ R₂) 1 := by
  intro f g hf hg
  have hmemf : MeasureTheory.MemLp ((Set.Ioo 1 R₁).indicator f) 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)) :=
    MeasureTheory.MemLp.indicator measurableSet_Ioo.nullMeasurableSet hf
  have hmemg : MeasureTheory.MemLp ((Set.Ioo 1 R₂).indicator g) 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 R₂)) :=
    MeasureTheory.MemLp.indicator measurableSet_Ioo.nullMeasurableSet hg

  have hFB := (SphereLib.Internal.CapLaw.SincKernelFormBound.main R₁ R₂
    (by linarith : (0:ℝ) < R₁) (by linarith : (0:ℝ) < R₂)).2
  have happ := hFB (fun x => (Set.Ioo 1 R₁).indicator f x)
    (fun y => (Set.Ioo 1 R₂).indicator g y) hmemf hmemg
  have hpt : ∀ p : ℝ × ℝ, p ∈ Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂ →
      f p.1 * winKernel R₁ R₂ p.1 p.2 * g p.2
        = (Set.Ioo 1 R₁).indicator f p.1 * SphereLib.Slepian.sincKernel p.1 p.2
            * (Set.Ioo 1 R₂).indicator g p.2 := by
    intro p hp
    by_cases h1 : p.1 ∈ Set.Ioo 1 R₁ <;> by_cases h2 : p.2 ∈ Set.Ioo 1 R₂
    · have a1 : 1 < p.1 ∧ p.1 < R₁ := Set.mem_Ioo.mp h1
      have a2 : 1 < p.2 ∧ p.2 < R₂ := Set.mem_Ioo.mp h2
      rw [Set.indicator_of_mem h1 _, Set.indicator_of_mem h2 _]
      simp [winKernel, a1, a2]
    · have b2 : ¬(1 < p.2 ∧ p.2 < R₂) := fun hh => h2 (Set.mem_Ioo.mpr hh)
      rw [Set.indicator_of_mem h1 _, Set.indicator_of_notMem h2 _]
      simp [winKernel, b2]
    · have b1 : ¬(1 < p.1 ∧ p.1 < R₁) := fun hh => h1 (Set.mem_Ioo.mpr hh)
      rw [Set.indicator_of_notMem h1 _, Set.indicator_of_mem h2 _]
      simp [winKernel, b1]
    · have b1 : ¬(1 < p.1 ∧ p.1 < R₁) := fun hh => h1 (Set.mem_Ioo.mpr hh)
      rw [Set.indicator_of_notMem h1 _, Set.indicator_of_notMem h2 _]
      simp [winKernel, b1]
  have hcongr : (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, f p.1 * winKernel R₁ R₂ p.1 p.2 * g p.2)
      = ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          (Set.Ioo 1 R₁).indicator f p.1 * SphereLib.Slepian.sincKernel p.1 p.2
            * (Set.Ioo 1 R₂).indicator g p.2 :=
    MeasureTheory.integral_congr_ae (MeasureTheory.ae_restrict_of_forall_mem (by measurability) hpt)
  have hintf : (∫ x in Set.Ioo 0 R₁, ((Set.Ioo 1 R₁).indicator f x) ^ 2)
      = ∫ x in Set.Ioo 1 R₁, f x ^ 2 := integral_indicator_sq (Set.Ioo 1 R₁) (Set.Ioo 0 R₁)
        measurableSet_Ioo measurableSet_Ioo (Set.Ioo_subset_Ioo (by norm_num) le_rfl) f
  have hintg : (∫ y in Set.Ioo 0 R₂, ((Set.Ioo 1 R₂).indicator g y) ^ 2)
      = ∫ y in Set.Ioo 1 R₂, g y ^ 2 := integral_indicator_sq (Set.Ioo 1 R₂) (Set.Ioo 0 R₂)
        measurableSet_Ioo measurableSet_Ioo (Set.Ioo_subset_Ioo (by norm_num) le_rfl) g
  have hle1 : (∫ x in Set.Ioo 1 R₁, f x ^ 2) ≤ ∫ x in Set.Ioo 0 R₁, f x ^ 2 :=
    MeasureTheory.integral_mono_measure
      (MeasureTheory.Measure.restrict_mono (Set.Ioo_subset_Ioo (by norm_num) le_rfl) le_rfl)
      (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun x _ => sq_nonneg (f x)))
      (MeasureTheory.MemLp.integrable_sq hf)
  have hle2 : (∫ y in Set.Ioo 1 R₂, g y ^ 2) ≤ ∫ y in Set.Ioo 0 R₂, g y ^ 2 :=
    MeasureTheory.integral_mono_measure
      (MeasureTheory.Measure.restrict_mono (Set.Ioo_subset_Ioo (by norm_num) le_rfl) le_rfl)
      (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun y _ => sq_nonneg (g y)))
      (MeasureTheory.MemLp.integrable_sq hg)
  calc |∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, f p.1 * winKernel R₁ R₂ p.1 p.2 * g p.2|
      = |∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          (Set.Ioo 1 R₁).indicator f p.1 * SphereLib.Slepian.sincKernel p.1 p.2
            * (Set.Ioo 1 R₂).indicator g p.2| := by rw [hcongr]
    _ ≤ 1 * Real.sqrt (∫ x in Set.Ioo 0 R₁, ((Set.Ioo 1 R₁).indicator f x) ^ 2)
          * Real.sqrt (∫ y in Set.Ioo 0 R₂, ((Set.Ioo 1 R₂).indicator g y) ^ 2) := happ
    _ = 1 * Real.sqrt (∫ x in Set.Ioo 1 R₁, f x ^ 2)
          * Real.sqrt (∫ y in Set.Ioo 1 R₂, g y ^ 2) := by rw [hintf, hintg]
    _ ≤ 1 * Real.sqrt (∫ x in Set.Ioo 0 R₁, f x ^ 2)
          * Real.sqrt (∫ y in Set.Ioo 0 R₂, g y ^ 2) := by
      have hA : 1 * Real.sqrt (∫ x in Set.Ioo 1 R₁, f x ^ 2)
          ≤ 1 * Real.sqrt (∫ x in Set.Ioo 0 R₁, f x ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle1) (by norm_num)
      have hB : Real.sqrt (∫ y in Set.Ioo 1 R₂, g y ^ 2)
          ≤ Real.sqrt (∫ y in Set.Ioo 0 R₂, g y ^ 2) := Real.sqrt_le_sqrt hle2
      exact mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity)

-- 6. Majorant integrals: the logarithmic bound and the uniform bound.
theorem majorant_log_bound (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    |4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)| ≤ 4 := by
  have hpos : (0:ℝ) < 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2) := by positivity
  have h1 : (1:ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : (1:ℝ) ≤ (1 + u + v) ^ 2 := by nlinarith
  rw [abs_of_pos hpos]
  exact div_le_self (by norm_num : (0:ℝ) ≤ 4) (one_le_mul_of_one_le_of_one_le h1 h2)
theorem majorant_prod_bound (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    |16 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2)| ≤ 16 := by
  have hpos : (0:ℝ) < 16 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2) := by positivity
  have h1 : (1:ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : (1:ℝ) ≤ (1 + u) ^ 2 := by nlinarith
  have h3 : (1:ℝ) ≤ (1 + v) ^ 2 := by nlinarith
  rw [abs_of_pos hpos]
  exact div_le_self (by norm_num : (0:ℝ) ≤ 16)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3)

/-- For `0 ≤ R` the factor `1 - 1/(1 + R)` lies in `[0, 1]`. -/
theorem one_sub_inv_mem (R : ℝ) (hR : 0 ≤ R) :
    (0:ℝ) ≤ 1 - 1 / (1 + R) ∧ 1 - 1 / (1 + R) ≤ 1 := by
  have h1 : (0:ℝ) ≤ 1 / (1 + R) := by positivity
  have h2 : (1:ℝ) / (1 + R) ≤ 1 :=
    div_le_self (by norm_num) (by linarith : (1:ℝ) ≤ 1 + R)
  exact ⟨by linarith, by linarith⟩

/-- The majorant `4 / (π² (1 + u + v)²)` integrates to at most `(4/π²)·(1 + log R₁ + log R₂)`. -/
theorem majorant_log_le (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + p.1 + p.2) ^ 2)
      ≤ (4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) := by
  have hMm : Measurable (Function.uncurry (fun u v : ℝ => 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2))) := by
    fun_prop
  have hbound : ∀ u v, u ∈ Set.Ioo 0 R₁ → v ∈ Set.Ioo 0 R₂ →
      |4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)| ≤ 4 :=
    fun u v hu hv => majorant_log_bound u v hu.1 hv.1
  have hFubini := rect_fubini (fun u v => 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2))
    R₁ R₂ hMm 4 hbound
  have hinner : ∀ x ∈ Set.Ioo 0 R₁,
      (∫ y in Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2)) ≤ 4 / (Real.pi ^ 2 * (1 + x)) := by
    intro x hx
    have hx0 : (0:ℝ) < x := (Set.mem_Ioo.mp hx).1
    have key : ∀ y : ℝ, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2)
        = (4 / Real.pi ^ 2) * (1 / (1 + x + y) ^ 2) := by
      intro y
      by_cases hy : (1:ℝ) + x + y = 0
      · simp [hy]
      · field_simp [hy, Real.pi_ne_zero] <;> try ring
    rw [MeasureTheory.setIntegral_congr_fun (by measurability) (fun y _ => key y),
      MeasureTheory.integral_const_mul]
    have hbridge : (∫ y in Set.Ioo 0 R₂, 1 / (1 + x + y) ^ 2)
        = ∫ y in (0:ℝ)..R₂, 1 / ((1 + x) + y) ^ 2 :=
      setIoo_integral_eq_interval (fun y => 1 / (1 + x + y) ^ 2) 0 R₂ (by linarith)
    rw [hbridge, interval_inv_sq (1 + x) R₂ (by linarith) (by linarith)]
    have heq : (4 / Real.pi ^ 2) * (1 / (1 + x)) = 4 / (Real.pi ^ 2 * (1 + x)) := by
      field_simp [show Real.pi ^ 2 ≠ 0 by positivity, show (1:ℝ) + x ≠ 0 by positivity] <;> try ring
    have hsmall : (1:ℝ) / (1 + x) - 1 / (1 + x + R₂) ≤ 1 / (1 + x) := by
      have : (0:ℝ) ≤ 1 / (1 + x + R₂) := div_nonneg (by norm_num) (by linarith)
      linarith
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity : (0:ℝ) ≤ 4 / Real.pi ^ 2)
  have hG : MeasureTheory.Integrable
      (fun x : ℝ => ∫ y in Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2))
      (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)) :=
    MeasureTheory.Integrable.integral_prod_left
      (rect_integrable (fun u v => 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)) R₁ R₂ hMm 4 hbound)
  have hG2 : MeasureTheory.Integrable (fun x : ℝ => 4 / (Real.pi ^ 2 * (1 + x)))
      (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)) := by
    refine MeasureTheory.Measure.integrableOn_of_bounded ?_
      ((by fun_prop : Measurable fun x : ℝ => 4 / (Real.pi ^ 2 * (1 + x))).aestronglyMeasurable)
      (M := 4) ?_
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    · refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
      intro x hx
      have hx0 : (0:ℝ) < x := (Set.mem_Ioo.mp hx).1
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 4 / (Real.pi ^ 2 * (1 + x)))]
      exact div_le_self (by norm_num : (0:ℝ) ≤ 4)
        (one_le_mul_of_one_le_of_one_le (by nlinarith [Real.pi_gt_three])
          (by linarith : (1:ℝ) ≤ 1 + x))
  have houter : (∫ x in Set.Ioo 0 R₁, ∫ y in Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2))
      ≤ ∫ x in Set.Ioo 0 R₁, 4 / (Real.pi ^ 2 * (1 + x)) :=
    MeasureTheory.integral_mono_ae hG hG2
      (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun x hx => hinner x hx))
  have houter2 : (∫ x in Set.Ioo 0 R₁, 4 / (Real.pi ^ 2 * (1 + x)))
      = (4 / Real.pi ^ 2) * Real.log (1 + R₁) := by
    have key : ∀ x : ℝ, 4 / (Real.pi ^ 2 * (1 + x)) = (4 / Real.pi ^ 2) * (1 + x)⁻¹ := by
      intro x
      by_cases hx : (1:ℝ) + x = 0
      · simp [hx]
      · field_simp [hx, Real.pi_ne_zero] <;> try ring
    rw [MeasureTheory.setIntegral_congr_fun (by measurability) (fun x _ => key x),
      MeasureTheory.integral_const_mul]
    have hbridge : (∫ x in Set.Ioo 0 R₁, (1 + x)⁻¹) = ∫ x in (0:ℝ)..R₁, (1 + x)⁻¹ :=
      setIoo_integral_eq_interval (fun x => (1 + x)⁻¹) 0 R₁ (by linarith)
    rw [hbridge, interval_one_add_inv R₁ (by linarith)]
  have hlog : Real.log (1 + R₁) ≤ 1 + Real.log R₁ + Real.log R₂ := by
    have h2 : (1:ℝ) + R₁ ≤ 2 * R₁ := by linarith
    have h3 : Real.log (1 + R₁) ≤ Real.log (2 * R₁) :=
      Real.log_le_log (by linarith : (0:ℝ) < 1 + R₁) h2
    have h4 : Real.log (2 * R₁) = Real.log 2 + Real.log R₁ :=
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : R₁ ≠ 0)
    have h5 : Real.log 2 ≤ (1:ℝ) := le_trans Real.log_two_lt_d9.le (by norm_num)
    have h6 : (0:ℝ) ≤ Real.log R₂ := Real.log_nonneg (by linarith)
    linarith
  rw [hFubini]
  calc (∫ x in Set.Ioo 0 R₁, ∫ y in Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2))
      ≤ ∫ x in Set.Ioo 0 R₁, 4 / (Real.pi ^ 2 * (1 + x)) := houter
    _ = (4 / Real.pi ^ 2) * Real.log (1 + R₁) := houter2
    _ ≤ (4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)

/-- The separable majorant `16 / (π² (1 + u)² (1 + v)²)` integrates to at most `16/π²`. -/
theorem majorant_prod_le (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, 16 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2)
      ≤ 16 / Real.pi ^ 2 := by
  have key : ∀ x y : ℝ, 16 / (Real.pi ^ 2 * (1 + x) ^ 2 * (1 + y) ^ 2)
      = (16 / (Real.pi ^ 2 * (1 + x) ^ 2)) * (1 / (1 + y) ^ 2) := by
    intro x y
    by_cases hx : (1:ℝ) + x = 0
    · simp [hx]
    by_cases hy : (1:ℝ) + y = 0
    · simp [hy]
    field_simp [hx, hy, Real.pi_ne_zero] <;> try ring
  have hsplit : (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        16 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2))
      = (∫ x in Set.Ioo 0 R₁, 16 / (Real.pi ^ 2 * (1 + x) ^ 2))
          * ∫ y in Set.Ioo 0 R₂, 1 / (1 + y) ^ 2 := by
    rw [MeasureTheory.setIntegral_congr_fun (by measurability) (fun p _ => key p.1 p.2),
      MeasureTheory.Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod_mul
      (fun x : ℝ => 16 / (Real.pi ^ 2 * (1 + x) ^ 2)) (fun y : ℝ => 1 / (1 + y) ^ 2) _ _
  have hx1 : (∫ x in Set.Ioo 0 R₁, 16 / (Real.pi ^ 2 * (1 + x) ^ 2))
      = (16 / Real.pi ^ 2) * (1 - 1 / (1 + R₁)) := by
    have key2 : ∀ x : ℝ, 16 / (Real.pi ^ 2 * (1 + x) ^ 2)
        = (16 / Real.pi ^ 2) * (1 / (1 + x) ^ 2) := by
      intro x
      by_cases hx : (1:ℝ) + x = 0
      · simp [hx]
      · field_simp [hx, Real.pi_ne_zero] <;> try ring
    rw [MeasureTheory.setIntegral_congr_fun (by measurability) (fun x _ => key2 x),
      MeasureTheory.integral_const_mul,
      setIoo_integral_eq_interval (fun x => 1 / (1 + x) ^ 2) 0 R₁ (by linarith),
      interval_inv_sq 1 R₁ (by norm_num) (by linarith), div_one]
  have hy1 : (∫ y in Set.Ioo 0 R₂, 1 / (1 + y) ^ 2) = 1 - 1 / (1 + R₂) := by
    rw [setIoo_integral_eq_interval (fun y => 1 / (1 + y) ^ 2) 0 R₂ (by linarith),
      interval_inv_sq 1 R₂ (by norm_num) (by linarith), div_one]
  rw [hsplit, hx1, hy1]
  have hprod : (1 - 1 / (1 + R₁)) * (1 - 1 / (1 + R₂)) ≤ 1 :=
    mul_le_one₀ (one_sub_inv_mem R₁ (by linarith)).2
      (one_sub_inv_mem R₂ (by linarith)).1 (one_sub_inv_mem R₂ (by linarith)).2
  have hfin : ((16:ℝ) / Real.pi ^ 2) * ((1 - 1 / (1 + R₁)) * (1 - 1 / (1 + R₂)))
      ≤ (16 / Real.pi ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left hprod (by positivity)
  simpa [mul_assoc] using hfin

-- 7. The three Hilbert–Schmidt bounds.
theorem hs_sinc_le (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel
      ≤ (4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) := by
  change (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, SphereLib.Slepian.sincKernel p.1 p.2 ^ 2) ≤ _
  refine le_trans (integral_sq_le_majorant (fun u v => SphereLib.Slepian.sincKernel u v)
      (fun u v => 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)) R₁ R₂
      SphereLib.Internal.CapLaw.SincKernelFormBound.sincKernel_uncurry_cont.measurable
      (by fun_prop) 4 (fun u v hu hv => majorant_log_bound u v hu.1 hv.1)
      (fun u v hu hv => sincKernel_sq_le u v (le_of_lt hu.1) (le_of_lt hv.1)))
    (majorant_log_le R₁ R₂ hR₁ hR₂)
theorem hs_win_le (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (winKernel R₁ R₂)
      ≤ (4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) := by
  change (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, winKernel R₁ R₂ p.1 p.2 ^ 2) ≤ _
  refine le_trans (integral_sq_le_majorant (fun u v => winKernel R₁ R₂ u v)
      (fun u v => 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)) R₁ R₂
      (winKernel_uncurry_measurable R₁ R₂) (by fun_prop) 4
      (fun u v hu hv => majorant_log_bound u v hu.1 hv.1)
      (fun u v hu hv => winKernel_sq_le R₁ R₂ u v (le_of_lt hu.1) (le_of_lt hv.1)))
    (majorant_log_le R₁ R₂ hR₁ hR₂)

/-- Outside the window the sinc kernel is small: `(sincKernel − winKernel) ²` is bounded by the
separable majorant `16 / (π² (1 + u)² (1 + v)²)`. -/
theorem diff_sq_pointwise (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    ∀ p : ℝ × ℝ, p ∈ Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂ →
      (SphereLib.Slepian.sincKernel p.1 p.2 - winKernel R₁ R₂ p.1 p.2) ^ 2
        ≤ 16 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2) := by
  intro p hp
  have hu : (0:ℝ) < p.1 := (Set.mem_prod.mp hp).1.1
  have hv : (0:ℝ) < p.2 := (Set.mem_prod.mp hp).2.1
  have hu' : p.1 < R₁ := (Set.mem_prod.mp hp).1.2
  have hv' : p.2 < R₂ := (Set.mem_prod.mp hp).2.2
  have hpos : (0:ℝ) < 16 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2) := by positivity
  by_cases hcond : (1 < p.1 ∧ p.1 < R₁) ∧ (1 < p.2 ∧ p.2 < R₂)
  · have hz : (SphereLib.Slepian.sincKernel p.1 p.2 - winKernel R₁ R₂ p.1 p.2) ^ 2 = 0 := by
      simp [winKernel, hcond]
    rw [hz]
    exact le_of_lt hpos
  · have hz : (SphereLib.Slepian.sincKernel p.1 p.2 - winKernel R₁ R₂ p.1 p.2) ^ 2
        = SphereLib.Slepian.sincKernel p.1 p.2 ^ 2 := by
      simp [winKernel, hcond]
    rw [hz]
    have hcases : p.1 ≤ 1 ∨ p.2 ≤ 1 := by
      by_contra hh
      rcases not_or.mp hh with ⟨h1, h2⟩
      exact hcond ⟨⟨lt_of_not_ge h1, hu'⟩, lt_of_not_ge h2, hv'⟩
    have hsq : (1 + p.1) ^ 2 * (1 + p.2) ^ 2 ≤ 4 * (1 + p.1 + p.2) ^ 2 := by
      rcases hcases with hle | hle
      · have hA : (1 + p.1) ^ 2 ≤ 4 := by nlinarith
        have hB : (1 + p.2) ^ 2 ≤ (1 + p.1 + p.2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        exact le_trans (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hB (by norm_num))
      · have hA : (1 + p.2) ^ 2 ≤ 4 := by nlinarith
        have hB : (1 + p.1) ^ 2 ≤ (1 + p.1 + p.2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have e1 : (1 + p.1) ^ 2 * (1 + p.2) ^ 2 ≤ (1 + p.1 + p.2) ^ 2 * (1 + p.2) ^ 2 :=
          mul_le_mul_of_nonneg_right hB (sq_nonneg _)
        have e2 : (1 + p.1 + p.2) ^ 2 * (1 + p.2) ^ 2 ≤ (1 + p.1 + p.2) ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left hA (sq_nonneg _)
        nlinarith [e1, e2]
    have hle2 : 4 / (Real.pi ^ 2 * (1 + p.1 + p.2) ^ 2)
        ≤ 16 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2) := by
      have hden : (0:ℝ) < Real.pi ^ 2 * (1 + p.1 + p.2) ^ 2 := by positivity
      have hden2 : (0:ℝ) < Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2 := by positivity
      rw [div_le_div_iff₀ hden hden2]
      have t : (4:ℝ) * Real.pi ^ 2 * ((1 + p.1) ^ 2 * (1 + p.2) ^ 2)
          ≤ 4 * Real.pi ^ 2 * (4 * (1 + p.1 + p.2) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      nlinarith
    exact le_trans (sincKernel_sq_le p.1 p.2 (le_of_lt hu) (le_of_lt hv)) hle2
theorem hs_diff_le (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
        (fun x y => SphereLib.Slepian.sincKernel x y - winKernel R₁ R₂ x y)
      ≤ 16 / Real.pi ^ 2 := by
  change (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
      (SphereLib.Slepian.sincKernel p.1 p.2 - winKernel R₁ R₂ p.1 p.2) ^ 2) ≤ _
  have hDm : Measurable (Function.uncurry
      (fun u v : ℝ => SphereLib.Slepian.sincKernel u v - winKernel R₁ R₂ u v)) :=
    (SphereLib.Internal.CapLaw.SincKernelFormBound.sincKernel_uncurry_cont.measurable).sub
      (winKernel_uncurry_measurable R₁ R₂)
  refine le_trans (integral_sq_le_majorant
      (fun u v => SphereLib.Slepian.sincKernel u v - winKernel R₁ R₂ u v)
      (fun u v => 16 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2)) R₁ R₂ hDm
      (by fun_prop) 16 (fun u v hu hv => majorant_prod_bound u v hu.1 hv.1)
      (fun u v hu hv => diff_sq_pointwise R₁ R₂ hR₁ hR₂ (u, v) (Set.mem_prod.mpr ⟨hu, hv⟩)))
    (majorant_prod_le R₁ R₂ hR₁ hR₂)

-- 8. Assembly: the CYCTEL transfer bound and the three HS estimates.
theorem mul_le_mul3 (a b b' c c' : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b') (hc : 0 ≤ c)
    (h1 : b ≤ b') (h2 : c ≤ c') : a * b * c ≤ a * b' * c' := by
  have e1 : a * b ≤ a * b' := mul_le_mul_of_nonneg_left h1 ha
  have e2 : (a * b') * c ≤ (a * b') * c' := mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hb')
  exact le_trans (mul_le_mul_of_nonneg_right e1 hc) e2
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
  |SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
      SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) SphereLib.Slepian.sincKernel| ≤
    C * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by
  intro n hn
  refine ⟨2 * (n:ℝ) * Real.sqrt (16 / Real.pi ^ 2) * Real.sqrt (4 / Real.pi ^ 2), ?_⟩
  intro R₁ R₂ hR₁ hR₂
  have hFB := SphereLib.Internal.CapLaw.SincKernelFormBound.main R₁ R₂
    (by linarith : (0:ℝ) < R₁) (by linarith : (0:ℝ) < R₂)
  have hCY := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.main n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
    SphereLib.Slepian.sincKernel (winKernel R₁ R₂) hn
    (by measurability) (by measurability)
    hFB.1 (isHS_winKernel R₁ R₂ (by linarith) (by linarith))
    hFB.2 (formBound_winKernel R₁ R₂ hR₁ hR₂)
  have hcut := cycMoment_win n R₁ R₂
  have hd : SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
        (fun x y => SphereLib.Slepian.sincKernel x y - winKernel R₁ R₂ x y)
      ≤ 16 / Real.pi ^ 2 :=
    hs_diff_le R₁ R₂ hR₁ hR₂
  have hmax : max
        (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
          SphereLib.Slepian.sincKernel))
        (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (winKernel R₁ R₂)))
      ≤ Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by
    have e2 : Real.sqrt ((4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂))
        = Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) :=
      Real.sqrt_mul (by positivity) _
    refine max_le ?_ ?_ <;> rw [← e2]
    · exact Real.sqrt_le_sqrt (hs_sinc_le R₁ R₂ hR₁ hR₂)
    · exact Real.sqrt_le_sqrt (hs_win_le R₁ R₂ hR₁ hR₂)
  rw [← hcut]
  calc |SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
          SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (winKernel R₁ R₂)|
      ≤ 2 * (n:ℝ) *
          Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
            (fun x y => SphereLib.Slepian.sincKernel x y - winKernel R₁ R₂ x y)) *
          max (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
            SphereLib.Slepian.sincKernel))
            (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
              (winKernel R₁ R₂))) :=
      hCY
    _ ≤ 2 * (n:ℝ) * Real.sqrt (16 / Real.pi ^ 2) *
          (Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂)) :=
      mul_le_mul3 (2 * (n:ℝ))
        (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
          (fun x y => SphereLib.Slepian.sincKernel x y - winKernel R₁ R₂ x y)))
        (Real.sqrt (16 / Real.pi ^ 2))
        (max (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
            SphereLib.Slepian.sincKernel))
          (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
            (winKernel R₁ R₂))))
        (Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂))
        (by positivity) (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
        (Real.sqrt_le_sqrt hd) hmax
    _ = (2 * (n:ℝ) * Real.sqrt (16 / Real.pi ^ 2) * Real.sqrt (4 / Real.pi ^ 2)) *
          Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by ring

end SphereLib.Internal.CapLaw.SincMomentBoundaryTrim
