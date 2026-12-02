import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Slepian.Internal.SincFormBound.Proof
import SphereLib.Analysis.Internal.CyclicTelescoping

/-! The proof of `SincModelMoments.Trim`. -/

namespace SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof

-- TRIM_whole: uniform logarithmic bound for the trimmed sinc cyclic moment.
-- Chunk 1: pointwise kernel bounds and one-dimensional integral lemmas.

theorem sincKernel_eq_sinc (u v : ℝ) :
    SphereLib.Slepian.sincKernel u v = Real.sinc (u + v) / Real.pi := by
  by_cases h : u + v = 0
  · simp [SphereLib.Slepian.sincKernel, h, Real.sinc_zero]
  · rw [SphereLib.Slepian.sincKernel, ite_eq_right h, Real.sinc_of_ne_zero h]
    field_simp [h, Real.pi_ne_zero]

theorem sincKernel_abs_le_one (u v : ℝ) :
    |SphereLib.Slepian.sincKernel u v| ≤ 1 / Real.pi := by
  rw [sincKernel_eq_sinc u v, abs_div, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sinc_le_one (u + v)) (le_of_lt Real.pi_pos)

theorem sinc_sq_mul_le (x : ℝ) (hx : 0 ≤ x) : Real.sinc x ^ 2 * (1 + x) ^ 2 ≤ 4 := by
  by_cases hx1 : x ≤ 1
  · have hbase : Real.sinc x ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sinc_le_one x, sq_abs (Real.sinc x), abs_nonneg (Real.sinc x)]
    have hden : (1 + x) ^ 2 ≤ 4 := by nlinarith
    have h1 : Real.sinc x ^ 2 * (1 + x) ^ 2 ≤ 1 * (4:ℝ) :=
      mul_le_mul hbase hden (sq_nonneg (1 + x)) (by norm_num)
    simpa using h1
  · have hxgt : 1 < x := lt_of_not_ge hx1
    have hxne : x ≠ 0 := by positivity
    have hs : Real.sinc x = Real.sin x / x := Real.sinc_of_ne_zero hxne
    have hsin : Real.sin x ^ 2 ≤ 1 := by
      nlinarith [Real.sin_le_one x, Real.neg_one_le_sin x, sq_abs (Real.sin x),
        abs_nonneg (Real.sin x)]
    have h1 : Real.sin x ^ 2 * (1 + x) ^ 2 ≤ (1 + x) ^ 2 := by
      have htmp : Real.sin x ^ 2 * (1 + x) ^ 2 ≤ 1 * (1 + x) ^ 2 :=
        mul_le_mul hsin (le_refl ((1 + x) ^ 2)) (sq_nonneg (1 + x)) (by norm_num)
      simpa using htmp
    have h2 : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have h3 : Real.sin x ^ 2 * (1 + x) ^ 2 ≤ 4 * x ^ 2 := le_trans h1 h2
    have h4 : Real.sinc x ^ 2 * (1 + x) ^ 2 = (Real.sin x ^ 2 * (1 + x) ^ 2) / x ^ 2 := by
      rw [hs]
      field_simp [hxne]
    rw [h4]
    have h6 : (Real.sin x ^ 2 * (1 + x) ^ 2) / x ^ 2 ≤ (4 * x ^ 2) / x ^ 2 :=
      div_le_div_of_nonneg_right h3 (sq_nonneg x)
    have h5 : (4 * x ^ 2) / x ^ 2 = (4:ℝ) := by field_simp [pow_ne_zero 2 hxne]
    rw [h5] at h6
    exact h6

theorem sincKernel_sq_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    SphereLib.Slepian.sincKernel u v ^ 2 ≤ 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2) := by
  have hxy : 0 ≤ u + v := add_nonneg hu hv
  have hstep : Real.sinc (u + v) ^ 2 * (1 + (u + v)) ^ 2 ≤ 4 := sinc_sq_mul_le (u + v) hxy
  have hker : SphereLib.Slepian.sincKernel u v ^ 2 = (Real.sinc (u + v) / Real.pi) ^ 2 := by
    rw [sincKernel_eq_sinc]
  rw [hker]
  have hdiv : (Real.sinc (u + v) / Real.pi) ^ 2
      = Real.sinc (u + v) ^ 2 / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero]
  rw [hdiv]
  have hpi : (0:ℝ) < Real.pi ^ 2 := by positivity
  have hpos : (0:ℝ) < (1 + u + v) ^ 2 := by positivity
  rw [div_le_div_iff₀ hpi (mul_pos hpi hpos)]
  have hsq : (1 + (u + v)) ^ 2 = (1 + u + v) ^ 2 := by ring
  nlinarith [le_of_lt hpi, sq_nonneg (Real.pi ^ 2)]

theorem sincKernel_sq_le_left (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    SphereLib.Slepian.sincKernel u v ^ 2 ≤ 4 / (Real.pi ^ 2 * (1 + u) ^ 2) := by
  have h := sincKernel_sq_le u v hu hv
  have h2 : (0:ℝ) < Real.pi ^ 2 := by positivity
  have h3 : (0:ℝ) < (1 + u) ^ 2 := by positivity
  have h4 : (0:ℝ) < (1 + u + v) ^ 2 := by positivity
  have hmono : (1 + u) ^ 2 ≤ (1 + u + v) ^ 2 := by
    have : (1:ℝ) + u ≤ 1 + u + v := by linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  have hfrac : 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)
      ≤ 4 / (Real.pi ^ 2 * (1 + u) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos h2 h3)
      (mul_le_mul_of_nonneg_left hmono (le_of_lt h2))
  exact le_trans h hfrac

theorem sincKernel_sq_le_right (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    SphereLib.Slepian.sincKernel u v ^ 2 ≤ 4 / (Real.pi ^ 2 * (1 + v) ^ 2) := by
  have h := sincKernel_sq_le u v hu hv
  have h2 : (0:ℝ) < Real.pi ^ 2 := by positivity
  have h3 : (0:ℝ) < (1 + v) ^ 2 := by positivity
  have hmono : (1 + v) ^ 2 ≤ (1 + u + v) ^ 2 := by
    have : (1:ℝ) + v ≤ 1 + u + v := by linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  have hfrac : 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)
      ≤ 4 / (Real.pi ^ 2 * (1 + v) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos h2 h3)
      (mul_le_mul_of_nonneg_left hmono (le_of_lt h2))
  exact le_trans h hfrac

-- one-dimensional integral computations

theorem int_inv_sq (c b : ℝ) (hc : 0 < c) (hb : 0 ≤ b) :
    ∫ y in (0:ℝ)..b, (c + y) ^ (-2:ℤ) = 1 / c - 1 / (c + b) := by
  have hshift : (∫ y in (0:ℝ)..b, (c + y) ^ (-2:ℤ)) = ∫ x in (c + (0:ℝ))..(c + b), x ^ (-2:ℤ) :=
    intervalIntegral.integral_comp_add_left (f := fun x : ℝ => x ^ (-2:ℤ)) (a := (0:ℝ)) (b := b)
      (d := c)
  rw [hshift, add_zero]
  have hz := integral_zpow (a := c) (b := c + b) (n := (-2:ℤ))
    (Or.inr ⟨by norm_num, by
      intro hh
      rcases Set.mem_uIcc.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact lt_irrefl (0:ℝ) (lt_of_lt_of_le hc h1)
      · have : (0:ℝ) < c + b := by linarith
        exact lt_irrefl (0:ℝ) (lt_of_lt_of_le this h1)⟩)
  rw [hz]
  norm_num
  field_simp [ne_of_gt hc, ne_of_gt (by linarith : (0:ℝ) < c + b)]
  ring

theorem int_inv_sq_form (c b : ℝ) (hc : 0 < c) (hb : 0 ≤ b) :
    ∫ y in (0:ℝ)..b, 1 / (c + y) ^ 2 = 1 / c - 1 / (c + b) := by
  have key : ∀ y : ℝ, 1 / (c + y) ^ 2 = (c + y) ^ (-2:ℤ) := by
    intro y
    simp [zpow_neg, div_eq_mul_inv]
  conv_lhs => congr; ext y; rw [key y]
  exact int_inv_sq c b hc hb

theorem int_inv_sq_form_le (c b : ℝ) (hc : 0 < c) (hb : 0 ≤ b) :
    ∫ y in (0:ℝ)..b, 1 / (c + y) ^ 2 ≤ 1 / c := by
  rw [int_inv_sq_form c b hc hb]
  have h2 : (0:ℝ) ≤ 1 / (c + b) := by positivity
  linarith

theorem int_one_add_inv (R : ℝ) (hR : 0 ≤ R) :
    ∫ x in (0:ℝ)..R, (1 + x)⁻¹ = Real.log (1 + R) := by
  have hshift : (∫ x in (0:ℝ)..R, (1 + x)⁻¹) = ∫ y in ((1:ℝ) + 0)..(1 + R), y⁻¹ :=
    intervalIntegral.integral_comp_add_left (f := fun y : ℝ => y⁻¹) (a := (0:ℝ)) (b := R) (d := 1)
  rw [hshift]
  simp only [add_zero]
  have hinv := integral_inv_of_pos (a := (1:ℝ)) (b := 1 + R) (by norm_num) (by linarith)
  rw [hinv]
  rw [div_one]

theorem int_one_add_inv_le (R : ℝ) (hR : 1 ≤ R) :
    ∫ x in (0:ℝ)..R, (1 + x)⁻¹ ≤ 1 + Real.log R := by
  rw [int_one_add_inv R (by linarith)]
  have h1 : (1:ℝ) + R ≤ 2 * R := by linarith
  have h2 : Real.log (1 + R) ≤ Real.log (2 * R) :=
    Real.log_le_log (by linarith : (0:ℝ) < 1 + R) h1
  have h3 : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : R ≠ 0)
  have h4 : Real.log 2 ≤ (1:ℝ) := le_trans Real.log_two_lt_d9.le (by norm_num)
  linarith


-- two-dimensional machinery

theorem rect_finite (a b : ℝ) : MeasureTheory.IsFiniteMeasure
    (MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)) := by
  rw [MeasureTheory.isFiniteMeasure_restrict]
  have hv : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
      = MeasureTheory.volume.prod MeasureTheory.volume := rfl
  rw [hv, MeasureTheory.Measure.prod_prod]
  simp only [Real.volume_Ioo, sub_zero]
  apply ENNReal.mul_ne_top <;> simp

theorem integrable_Ioo (g : ℝ → ℝ) (a : ℝ) (hgm : Measurable g) (C : ℝ)
    (hg : ∀ x, x ∈ Set.Ioo 0 a → |g x| ≤ C) :
    MeasureTheory.Integrable (fun x : ℝ => g x)
      (MeasureTheory.volume.restrict (Set.Ioo 0 a)) := by
  haveI hμ : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.Ioo 0 a)) :=
    (by infer_instance : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo 0 a)))
  have hsm : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => g x)
      (MeasureTheory.volume.restrict (Set.Ioo 0 a)) := hgm.aestronglyMeasurable
  have hbd : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo 0 a)), ‖g x‖ ≤ C := by
    refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
    intro x hx
    rw [Real.norm_eq_abs]
    exact hg x hx
  have hmem : MeasureTheory.MemLp (fun x : ℝ => g x) 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 a)) :=
    MeasureTheory.MemLp.of_bound hsm C hbd
  exact MeasureTheory.MemLp.integrable (by norm_num) hmem

theorem integrable_rect (H : ℝ → ℝ → ℝ) (a b : ℝ)
    (hHm : Measurable (Function.uncurry (fun u v : ℝ => H u v)))
    (C : ℝ) (hC : ∀ u v, u ∈ Set.Ioo 0 a → v ∈ Set.Ioo 0 b → |H u v| ≤ C) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => H p.1 p.2)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 a)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 b))) := by
  have hprod : MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)
      = (MeasureTheory.volume.restrict (Set.Ioo 0 a)).prod
          (MeasureTheory.volume.restrict (Set.Ioo 0 b)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
  haveI hμ : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)) := rect_finite a b
  have hsm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => H p.1 p.2)
      (MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)) := by
    refine MeasureTheory.AEStronglyMeasurable.congr hHm.aestronglyMeasurable ?_
    filter_upwards with p
    rfl
  have hbd : ∀ᵐ p ∂(MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)),
      ‖H p.1 p.2‖ ≤ C := by
    refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
    intro p hp
    have h1 : p.1 ∈ Set.Ioo 0 a := (Set.mem_prod.mp hp).1
    have h2 : p.2 ∈ Set.Ioo 0 b := (Set.mem_prod.mp hp).2
    rw [Real.norm_eq_abs]
    exact hC p.1 p.2 h1 h2
  have hmem : MeasureTheory.MemLp (fun p : ℝ × ℝ => H p.1 p.2) 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)) :=
    MeasureTheory.MemLp.of_bound hsm C hbd
  have hint : MeasureTheory.Integrable (fun p : ℝ × ℝ => H p.1 p.2)
      (MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)) :=
    MeasureTheory.MemLp.integrable (by norm_num) hmem
  rw [← hprod]
  exact hint

theorem integral_prod_rect (H : ℝ → ℝ → ℝ) (a b : ℝ)
    (hHm : Measurable (Function.uncurry (fun u v : ℝ => H u v)))
    (C : ℝ) (hC : ∀ u v, u ∈ Set.Ioo 0 a → v ∈ Set.Ioo 0 b → |H u v| ≤ C) :
    ∫ p in Set.Ioo 0 a ×ˢ Set.Ioo 0 b, H p.1 p.2
      = ∫ x in Set.Ioo 0 a, ∫ y in Set.Ioo 0 b, H x y := by
  have hprod : MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)
      = (MeasureTheory.volume.restrict (Set.Ioo 0 a)).prod
          (MeasureTheory.volume.restrict (Set.Ioo 0 b)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
  have hH : MeasureTheory.Integrable (fun p : ℝ × ℝ => H p.1 p.2)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 a)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 b))) :=
    integrable_rect H a b hHm C hC
  have hmain := MeasureTheory.integral_prod (μ := MeasureTheory.volume.restrict (Set.Ioo 0 a))
    (ν := MeasureTheory.volume.restrict (Set.Ioo 0 b)) (fun p : ℝ × ℝ => H p.1 p.2) hH
  have hgoal : ∫ p in Set.Ioo 0 a ×ˢ Set.Ioo 0 b, H p.1 p.2
      = ∫ p, H p.1 p.2
          ∂((MeasureTheory.volume.restrict (Set.Ioo 0 a)).prod
            (MeasureTheory.volume.restrict (Set.Ioo 0 b))) := by rw [hprod]
  rw [hgoal]
  exact hmain

theorem setIoo_integral_eq_interval (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  have hset : ∫ x in Set.Ioo a b, f x = ∫ x in Set.Ioc a b, f x := by
    rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  have hset2 : ∫ x in Set.Ioc a b, f x = ∫ x in a..b, f x :=
    (intervalIntegral.integral_of_le hab).symm
  rw [hset, hset2]


-- the cutoff kernel

noncomputable def Ycut (R₁ R₂ : ℝ) (u v : ℝ) : ℝ :=
  if (1 < u ∧ u < R₁) ∧ (1 < v ∧ v < R₂) then SphereLib.Slepian.sincKernel u v else 0

theorem Ycut_eq (R₁ R₂ u v : ℝ) :
    Ycut R₁ R₂ u v
      = (if 1 < u ∧ u < R₁ then (1:ℝ) else 0) * (if 1 < v ∧ v < R₂ then (1:ℝ) else 0)
          * SphereLib.Slepian.sincKernel u v := by
  by_cases h1 : 1 < u ∧ u < R₁ <;> by_cases h2 : 1 < v ∧ v < R₂ <;> simp [Ycut, h1, h2]

theorem Ycut_abs_le (R₁ R₂ u v : ℝ) :
    |Ycut R₁ R₂ u v| ≤ |SphereLib.Slepian.sincKernel u v| := by
  by_cases h : (1 < u ∧ u < R₁) ∧ (1 < v ∧ v < R₂) <;> simp [Ycut, h]

theorem Ycut_abs_le_one (R₁ R₂ u v : ℝ) : |Ycut R₁ R₂ u v| ≤ 1 / Real.pi :=
  le_trans (Ycut_abs_le R₁ R₂ u v) (sincKernel_abs_le_one u v)

theorem Ycut_sq_le (R₁ R₂ u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Ycut R₁ R₂ u v ^ 2 ≤ 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2) := by
  by_cases h : (1 < u ∧ u < R₁) ∧ (1 < v ∧ v < R₂)
  · simp [Ycut, h]
    exact sincKernel_sq_le u v hu hv
  · simp [Ycut, h]
    have h2 : (0:ℝ) < Real.pi ^ 2 * (1 + u + v) ^ 2 := by positivity
    exact le_of_lt (div_pos (by norm_num) h2)

theorem prod_ind (n : ℕ) (P : Fin n → Prop) [DecidablePred P] :
    (∏ i : Fin n, (if P i then (1:ℝ) else 0)) = (if ∀ i, P i then (1:ℝ) else 0) := by
  by_cases h : ∀ i, P i
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i _ => if_pos (h i))
  · rw [if_neg h]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (f := fun i : Fin n => if P i then (1:ℝ) else 0)
      (Finset.mem_univ i₀) (if_neg hi₀)

theorem Ycut_prod_factor (R₁ R₂ : ℝ) (n : ℕ) (u v : Fin n → ℝ) :
    (∏ i : Fin n, Ycut R₁ R₂ (u i) (v i) * Ycut R₁ R₂ (u i) (v (finRotate n i)))
      = (∏ i : Fin n, SphereLib.Slepian.sincKernel (u i) (v i)
            * SphereLib.Slepian.sincKernel (u i) (v (finRotate n i)))
        * (if ∀ i, 1 < u i ∧ u i < R₁ then (1:ℝ) else 0)
        * (if ∀ i, 1 < v i ∧ v i < R₂ then (1:ℝ) else 0) := by
  have step1 : ∀ i : Fin n,
      Ycut R₁ R₂ (u i) (v i) * Ycut R₁ R₂ (u i) (v (finRotate n i))
        = (SphereLib.Slepian.sincKernel (u i) (v i)
            * SphereLib.Slepian.sincKernel (u i) (v (finRotate n i)))
          * (if 1 < u i ∧ u i < R₁ then (1:ℝ) else 0)
          * ((if 1 < v i ∧ v i < R₂ then (1:ℝ) else 0)
            * (if 1 < v (finRotate n i) ∧ v (finRotate n i) < R₂
                then (1:ℝ) else 0)) := by
    intro i
    rw [Ycut_eq, Ycut_eq]
    by_cases h1 : 1 < u i ∧ u i < R₁ <;> by_cases h2 : 1 < v i ∧ v i < R₂ <;>
      by_cases h3 : 1 < v (finRotate n i) ∧ v (finRotate n i) < R₂ <;>
      simp [h1, h2, h3, mul_assoc, mul_left_comm, mul_comm]
  have step2 : (∏ i : Fin n, Ycut R₁ R₂ (u i) (v i) * Ycut R₁ R₂ (u i) (v (finRotate n i)))
      = (∏ i : Fin n, (SphereLib.Slepian.sincKernel (u i) (v i)
            * SphereLib.Slepian.sincKernel (u i) (v (finRotate n i)))
          * (if 1 < u i ∧ u i < R₁ then (1:ℝ) else 0)
          * ((if 1 < v i ∧ v i < R₂ then (1:ℝ) else 0)
            * (if 1 < v (finRotate n i) ∧ v (finRotate n i) < R₂
                then (1:ℝ) else 0))) :=
    Finset.prod_congr rfl (fun i _ => step1 i)
  rw [step2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hthird : (∏ i : Fin n,
        (if 1 < v i ∧ v i < R₂ then (1:ℝ) else 0)
          * (if 1 < v (finRotate n i) ∧ v (finRotate n i) < R₂ then (1:ℝ) else 0))
      = (∏ i : Fin n, (if 1 < v i ∧ v i < R₂ then (1:ℝ) else 0))
          * (∏ i : Fin n, (if 1 < v (finRotate n i) ∧ v (finRotate n i) < R₂
              then (1:ℝ) else 0)) :=
    Finset.prod_mul_distrib
  rw [hthird]
  have hperm : (∏ i : Fin n, (if 1 < v (finRotate n i) ∧ v (finRotate n i) < R₂
        then (1:ℝ) else 0))
      = ∏ i : Fin n, (if 1 < v i ∧ v i < R₂ then (1:ℝ) else 0) :=
    Equiv.prod_comp (finRotate n) (fun j => if 1 < v j ∧ v j < R₂ then (1:ℝ) else 0)
  rw [hperm]
  rw [prod_ind n (fun i => 1 < u i ∧ u i < R₁), prod_ind n (fun i => 1 < v i ∧ v i < R₂)]
  by_cases h : ∀ i : Fin n, 1 < v i ∧ v i < R₂ <;> simp [h]

theorem pi_mem_iff (n : ℕ) (a : Fin n → ℝ) (s r : ℝ) :
    (a ∈ Set.pi Set.univ (fun _ : Fin n => Set.Ioo s r)) ↔ ∀ i, s < a i ∧ a i < r := by
  constructor
  · intro h i
    exact Set.mem_Ioo.mp (Set.mem_pi.mp h i (Set.mem_univ i))
  · intro h
    refine Set.mem_pi.mpr ?_
    intro i _
    exact Set.mem_Ioo.mpr (h i)

theorem cycMoment_cutoff (n : ℕ) (R₁ R₂ : ℝ) :
    SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂)
      = SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
          SphereLib.Slepian.sincKernel := by
  have hpi01 : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₁)) :=
    MeasurableSet.pi Set.countable_univ
      (fun i _ => measurableSet_Ioo)
  have hpi02 : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₂)) :=
    MeasurableSet.pi Set.countable_univ
      (fun i _ => measurableSet_Ioo)
  have hpi11 : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₁)) :=
    MeasurableSet.pi Set.countable_univ
      (fun i _ => measurableSet_Ioo)
  have hpi12 : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₂)) :=
    MeasurableSet.pi Set.countable_univ
      (fun i _ => measurableSet_Ioo)
  have hD : MeasurableSet ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₁)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₂))) := hpi01.prod hpi02
  have hD' : MeasurableSet ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₁)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₂))) := hpi11.prod hpi12
  have hsub : ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₁)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₂)))
      ⊆ ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₁)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₂))) := by
    intro w hw
    have h1 : ∀ i, 1 < w.1 i ∧ w.1 i < R₁ :=
      (pi_mem_iff n w.1 1 R₁).mp ((Set.mem_prod.mp hw).1)
    have h2 : ∀ i, 1 < w.2 i ∧ w.2 i < R₂ :=
      (pi_mem_iff n w.2 1 R₂).mp ((Set.mem_prod.mp hw).2)
    refine Set.mem_prod.mpr ?_
    constructor
    · exact (pi_mem_iff n w.1 0 R₁).mpr (fun i => ⟨by linarith [h1 i], (h1 i).2⟩)
    · exact (pi_mem_iff n w.2 0 R₂).mpr (fun i => ⟨by linarith [h2 i], (h2 i).2⟩)
  have hind : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
      Set.indicator ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₁)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₂)))
        (fun w => ∏ i : Fin n, Ycut R₁ R₂ (w.1 i) (w.2 i)
          * Ycut R₁ R₂ (w.1 i) (w.2 (finRotate n i))) w
      = Set.indicator ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₁)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₂)))
        (fun w => ∏ i : Fin n, SphereLib.Slepian.sincKernel (w.1 i) (w.2 i)
          * SphereLib.Slepian.sincKernel (w.1 i) (w.2 (finRotate n i))) w := by
    intro w
    by_cases hw' : w ∈ ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₁)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₂)))
    · have hw : w ∈ ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₁)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₂))) := hsub hw'
      rw [Set.indicator_of_mem hw _, Set.indicator_of_mem hw' _]
      have hfac := Ycut_prod_factor R₁ R₂ n w.1 w.2
      have hu : ∀ i, 1 < w.1 i ∧ w.1 i < R₁ :=
        (pi_mem_iff n w.1 1 R₁).mp ((Set.mem_prod.mp hw').1)
      have hv : ∀ i, 1 < w.2 i ∧ w.2 i < R₂ :=
        (pi_mem_iff n w.2 1 R₂).mp ((Set.mem_prod.mp hw').2)
      rw [hfac, if_pos hu, if_pos hv, mul_one, mul_one]
    · by_cases hw : w ∈ ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₁)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₂)))
      · rw [Set.indicator_of_mem hw _, Set.indicator_of_notMem hw' _]
        have hfac := Ycut_prod_factor R₁ R₂ n w.1 w.2
        have hchar : ((w ∈ ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₁)) ×ˢ
              (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₂))))
            ↔ ((∀ i, 1 < w.1 i ∧ w.1 i < R₁) ∧ (∀ i, 1 < w.2 i ∧ w.2 i < R₂))) := by
          rw [Set.mem_prod, pi_mem_iff n w.1 1 R₁, pi_mem_iff n w.2 1 R₂]
        have hnot : ¬((∀ i, 1 < w.1 i ∧ w.1 i < R₁) ∧ (∀ i, 1 < w.2 i ∧ w.2 i < R₂)) :=
          fun hh => hw' (hchar.mpr hh)
        rw [hfac]
        rcases not_and_or.mp hnot with hA | hB
        · rw [if_neg hA, mul_zero, zero_mul]
        · rw [if_neg hB, mul_zero]
      · rw [Set.indicator_of_notMem hw _]
        rw [Set.indicator_of_notMem (fun hh => hw (hsub hh)) _]
  have hmain : (∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₁)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 R₂)),
        ∏ i : Fin n, Ycut R₁ R₂ (w.1 i) (w.2 i)
          * Ycut R₁ R₂ (w.1 i) (w.2 (finRotate n i)))
      = ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₁)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 1 R₂)),
        ∏ i : Fin n, SphereLib.Slepian.sincKernel (w.1 i) (w.2 i)
          * SphereLib.Slepian.sincKernel (w.1 i) (w.2 (finRotate n i)) := by
    rw [← MeasureTheory.integral_indicator hD, ← MeasureTheory.integral_indicator hD']
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hind)
  exact hmain


-- Hilbert--Schmidt and form bound for the cutoff kernel

theorem Ycut_uncurry_measurable (R₁ R₂ : ℝ) :
    Measurable (Function.uncurry (fun u v : ℝ => Ycut R₁ R₂ u v)) := by
  have key : ∀ p : ℝ × ℝ,
      Ycut R₁ R₂ p.1 p.2
        = (Set.Ioo 1 R₁ ×ˢ Set.Ioo 1 R₂).piecewise
            (fun q : ℝ × ℝ => SphereLib.Slepian.sincKernel q.1 q.2) (fun _ => 0) p := by
    intro p
    have hdef : Ycut R₁ R₂ p.1 p.2
        = if (1 < p.1 ∧ p.1 < R₁) ∧ (1 < p.2 ∧ p.2 < R₂)
          then SphereLib.Slepian.sincKernel p.1 p.2 else 0 := rfl
    rw [hdef]
    by_cases hp : p ∈ Set.Ioo 1 R₁ ×ˢ Set.Ioo 1 R₂
    · have h1 : 1 < p.1 ∧ p.1 < R₁ := Set.mem_Ioo.mp ((Set.mem_prod.mp hp).1)
      have h2 : 1 < p.2 ∧ p.2 < R₂ := Set.mem_Ioo.mp ((Set.mem_prod.mp hp).2)
      simp [Set.piecewise, hp, h1, h2]
    · have hnot : ¬((1 < p.1 ∧ p.1 < R₁) ∧ (1 < p.2 ∧ p.2 < R₂)) := by
        intro hh
        exact hp (Set.mem_prod.mpr ⟨Set.mem_Ioo.mpr hh.1, Set.mem_Ioo.mpr hh.2⟩)
      simp [Set.piecewise, hp, hnot]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (Set.Ioo 1 R₁ ×ˢ Set.Ioo 1 R₂).piecewise
        (fun q : ℝ × ℝ => SphereLib.Slepian.sincKernel q.1 q.2) (fun _ => 0) p) :=
    Measurable.piecewise (measurableSet_Ioo.prod measurableSet_Ioo)
      (SphereLib.Slepian.Internal.SincFormBound.Proof.sincKernel_uncurry_cont.measurable)
      measurable_const
  have heq : (Function.uncurry (fun u v : ℝ => Ycut R₁ R₂ u v))
      = (fun p : ℝ × ℝ =>
          (Set.Ioo 1 R₁ ×ˢ Set.Ioo 1 R₂).piecewise
            (fun q : ℝ × ℝ => SphereLib.Slepian.sincKernel q.1 q.2) (fun _ => 0) p) := by
    funext p
    exact key p
  rw [heq]
  exact hmeas

theorem isHS_ycut (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    SphereLib.Analysis.IsHS (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂) := by
  have hX := (SphereLib.Slepian.Internal.SincFormBound.Proof.main R₁ R₂ hR₁ hR₂).1
  have hm := Ycut_uncurry_measurable R₁ R₂
  refine MeasureTheory.MemLp.of_le hX ?_ ?_
  · exact hm.aestronglyMeasurable
  · refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
    intro p hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact Ycut_abs_le R₁ R₂ p.1 p.2

theorem formBound_ycut (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    SphereLib.Analysis.FormBound (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂) 1 := by
  intro f g hf hg
  have hsub1 : Set.Ioo 1 R₁ ⊆ Set.Ioo 0 R₁ := Set.Ioo_subset_Ioo (by norm_num) le_rfl
  have hsub2 : Set.Ioo 1 R₂ ⊆ Set.Ioo 0 R₂ := Set.Ioo_subset_Ioo (by norm_num) le_rfl
  have hmemf : MeasureTheory.MemLp ((Set.Ioo 1 R₁).indicator f) 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)) :=
    MeasureTheory.MemLp.indicator measurableSet_Ioo.nullMeasurableSet hf
  have hmemg : MeasureTheory.MemLp ((Set.Ioo 1 R₂).indicator g) 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 R₂)) :=
    MeasureTheory.MemLp.indicator measurableSet_Ioo.nullMeasurableSet hg
  have hFB := (SphereLib.Slepian.Internal.SincFormBound.Proof.main R₁ R₂
    (by linarith : (0:ℝ) < R₁) (by linarith : (0:ℝ) < R₂)).2
  have happ := hFB (fun x => (Set.Ioo 1 R₁).indicator f x)
    (fun y => (Set.Ioo 1 R₂).indicator g y) hmemf hmemg
  have hpt : ∀ p : ℝ × ℝ, p ∈ Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂ →
      f p.1 * Ycut R₁ R₂ p.1 p.2 * g p.2
        = (Set.Ioo 1 R₁).indicator f p.1 * SphereLib.Slepian.sincKernel p.1 p.2
            * (Set.Ioo 1 R₂).indicator g p.2 := by
    intro p hp
    by_cases h1 : p.1 ∈ Set.Ioo 1 R₁ <;> by_cases h2 : p.2 ∈ Set.Ioo 1 R₂
    · have a1 : 1 < p.1 ∧ p.1 < R₁ := Set.mem_Ioo.mp h1
      have a2 : 1 < p.2 ∧ p.2 < R₂ := Set.mem_Ioo.mp h2
      rw [Set.indicator_of_mem h1 _, Set.indicator_of_mem h2 _]
      simp [Ycut, a1, a2]
    · have b2 : ¬(1 < p.2 ∧ p.2 < R₂) := fun hh => h2 (Set.mem_Ioo.mpr hh)
      rw [Set.indicator_of_mem h1 _, Set.indicator_of_notMem h2 _]
      simp [Ycut, b2]
    · have b1 : ¬(1 < p.1 ∧ p.1 < R₁) := fun hh => h1 (Set.mem_Ioo.mpr hh)
      rw [Set.indicator_of_notMem h1 _, Set.indicator_of_mem h2 _]
      simp [Ycut, b1]
    · have b1 : ¬(1 < p.1 ∧ p.1 < R₁) := fun hh => h1 (Set.mem_Ioo.mpr hh)
      rw [Set.indicator_of_notMem h1 _, Set.indicator_of_notMem h2 _]
      simp [Ycut, b1]
  have hcongr : (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, f p.1 * Ycut R₁ R₂ p.1 p.2 * g p.2)
      = ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          (Set.Ioo 1 R₁).indicator f p.1 * SphereLib.Slepian.sincKernel p.1 p.2
            * (Set.Ioo 1 R₂).indicator g p.2 :=
    MeasureTheory.integral_congr_ae
      (MeasureTheory.ae_restrict_of_forall_mem (by measurability) hpt)
  have hsqf : ∀ x : ℝ, ((Set.Ioo 1 R₁).indicator f x) ^ 2
      = (Set.Ioo 1 R₁).indicator (fun x => f x ^ 2) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo 1 R₁ <;> simp [hx]
  have hsqg : ∀ x : ℝ, ((Set.Ioo 1 R₂).indicator g x) ^ 2
      = (Set.Ioo 1 R₂).indicator (fun x => g x ^ 2) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo 1 R₂ <;> simp [hx]
  have hintf : (∫ x in Set.Ioo 0 R₁, ((Set.Ioo 1 R₁).indicator f x) ^ 2)
      = ∫ x in Set.Ioo 1 R₁, f x ^ 2 := by
    rw [MeasureTheory.integral_congr_ae
        (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun x _ => hsqf x)),
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub1]
  have hintg : (∫ y in Set.Ioo 0 R₂, ((Set.Ioo 1 R₂).indicator g y) ^ 2)
      = ∫ y in Set.Ioo 1 R₂, g y ^ 2 := by
    rw [MeasureTheory.integral_congr_ae
        (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun x _ => hsqg x)),
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub2]
  have hle1 : (∫ x in Set.Ioo 1 R₁, f x ^ 2) ≤ ∫ x in Set.Ioo 0 R₁, f x ^ 2 :=
    MeasureTheory.integral_mono_measure
      (MeasureTheory.Measure.restrict_mono hsub1 le_rfl)
      (MeasureTheory.ae_restrict_of_forall_mem (by measurability)
        (fun x _ => sq_nonneg (f x)))
      (MeasureTheory.MemLp.integrable_sq hf)
  have hle2 : (∫ y in Set.Ioo 1 R₂, g y ^ 2) ≤ ∫ y in Set.Ioo 0 R₂, g y ^ 2 :=
    MeasureTheory.integral_mono_measure
      (MeasureTheory.Measure.restrict_mono hsub2 le_rfl)
      (MeasureTheory.ae_restrict_of_forall_mem (by measurability)
        (fun y _ => sq_nonneg (g y)))
      (MeasureTheory.MemLp.integrable_sq hg)
  calc |∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, f p.1 * Ycut R₁ R₂ p.1 p.2 * g p.2|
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
          ≤ Real.sqrt (∫ y in Set.Ioo 0 R₂, g y ^ 2) :=
        Real.sqrt_le_sqrt hle2
      exact mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity)


-- Hilbert--Schmidt norm bounds

theorem mul_le_mul3 (a b b' c c' : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b') (hc : 0 ≤ c)
    (h1 : b ≤ b') (h2 : c ≤ c') : a * b * c ≤ a * b' * c' := by
  have e1 : a * b ≤ a * b' := mul_le_mul_of_nonneg_left h1 ha
  have e2 : (a * b') * c ≤ (a * b') * c' := mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hb')
  exact le_trans (mul_le_mul_of_nonneg_right e1 hc) e2

theorem pi_sq_one_le : (1:ℝ) ≤ Real.pi ^ 2 := by
  have h := Real.pi_gt_three
  nlinarith [Real.pi_pos]

theorem one_le_sq (x : ℝ) (hx : 0 < x) : (1:ℝ) ≤ (1 + x) ^ 2 := by
  have : (1:ℝ) ≤ 1 + x := by linarith
  nlinarith

theorem one_le_pi_sq_sq (x : ℝ) (hx : 0 < x) : (1:ℝ) ≤ Real.pi ^ 2 * (1 + x) ^ 2 :=
  one_le_mul_of_one_le_of_one_le pi_sq_one_le (one_le_sq x hx)

theorem one_le_pi_sq_sq2 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1:ℝ) ≤ Real.pi ^ 2 * (1 + x) ^ 2 * (1 + y) ^ 2 := by
  have h1 : (1:ℝ) ≤ Real.pi ^ 2 * (1 + x) ^ 2 := one_le_pi_sq_sq x hx
  have h2 : (1:ℝ) ≤ (1 + y) ^ 2 := one_le_sq y hy
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem integrable_rect_on (H : ℝ → ℝ → ℝ) (a b : ℝ)
    (hHm : Measurable (Function.uncurry (fun u v : ℝ => H u v)))
    (C : ℝ) (hC : ∀ u v, u ∈ Set.Ioo 0 a → v ∈ Set.Ioo 0 b → |H u v| ≤ C) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => H p.1 p.2)
      (MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)) := by
  have hprod : MeasureTheory.volume.restrict (Set.Ioo 0 a ×ˢ Set.Ioo 0 b)
      = (MeasureTheory.volume.restrict (Set.Ioo 0 a)).prod
          (MeasureTheory.volume.restrict (Set.Ioo 0 b)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
  rw [hprod]
  exact integrable_rect H a b hHm C hC

theorem inner_majorant_le (x R₂ : ℝ) (hx : 0 < x) (hR₂ : 0 ≤ R₂) :
    (∫ y in Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2)) ≤ 4 / (Real.pi ^ 2 * (1 + x)) := by
  have key : ∀ y : ℝ, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2)
      = (4 / Real.pi ^ 2) * (1 / (1 + x + y) ^ 2) := by
    intro y
    by_cases hy : (1:ℝ) + x + y = 0
    · simp [hy]
    · field_simp [hy, Real.pi_ne_zero] <;> try ring
  rw [MeasureTheory.integral_congr_ae
      (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun y _ => key y))]
  rw [MeasureTheory.integral_const_mul]
  have hbridge : (∫ y in Set.Ioo 0 R₂, 1 / (1 + x + y) ^ 2)
      = ∫ y in (0:ℝ)..R₂, 1 / ((1 + x) + y) ^ 2 :=
    setIoo_integral_eq_interval (fun y => 1 / (1 + x + y) ^ 2) 0 R₂ hR₂
  rw [hbridge]
  have hinner : (∫ y in (0:ℝ)..R₂, 1 / ((1 + x) + y) ^ 2) ≤ 1 / (1 + x) :=
    int_inv_sq_form_le (1 + x) R₂ (by linarith) hR₂
  have hmul : (4 / Real.pi ^ 2) * (∫ y in (0:ℝ)..R₂, 1 / ((1 + x) + y) ^ 2)
      ≤ (4 / Real.pi ^ 2) * (1 / (1 + x)) :=
    mul_le_mul_of_nonneg_left hinner (by positivity)
  refine le_trans hmul ?_
  have heq : (4 / Real.pi ^ 2) * (1 / (1 + x)) = 4 / (Real.pi ^ 2 * (1 + x)) := by
    have hpos : Real.pi ^ 2 ≠ 0 := by positivity
    have hxne : (1:ℝ) + x ≠ 0 := by positivity
    field_simp [hpos, hxne] <;> try ring
  rw [heq]

theorem rect_majorant_bound (F : ℝ → ℝ → ℝ) (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    (hFm : Measurable (Function.uncurry (fun u v : ℝ => F u v)))
    (hF : ∀ u v, u ∈ Set.Ioo 0 R₁ → v ∈ Set.Ioo 0 R₂ →
      F u v ^ 2 ≤ 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)) :
    (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, F p.1 p.2 ^ 2)
      ≤ (4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) := by
  have hMm : Measurable (Function.uncurry (fun u v : ℝ => 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2))) := by
    fun_prop
  have hF2m : Measurable (Function.uncurry (fun u v : ℝ => F u v ^ 2)) :=
    hFm.pow_const (2:ℕ)
  have hboundF : ∀ u v, u ∈ Set.Ioo 0 R₁ → v ∈ Set.Ioo 0 R₂ → |F u v ^ 2| ≤ 4 := by
    intro u v hu hv
    have hu' : 0 < u := hu.1
    have hv' : 0 < v := hv.1
    have h2 : F u v ^ 2 ≤ 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2) := hF u v hu hv
    have h5 : (1:ℝ) ≤ Real.pi ^ 2 * (1 + u + v) ^ 2 := by
      have h6 : (1:ℝ) ≤ Real.pi ^ 2 := pi_sq_one_le
      have h7 : (1:ℝ) ≤ (1 + u + v) ^ 2 := by
        have : (1:ℝ) ≤ 1 + u + v := by linarith
        nlinarith
      exact one_le_mul_of_one_le_of_one_le h6 h7
    have h4 : 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2) ≤ 4 :=
      div_le_self (by norm_num : (0:ℝ) ≤ 4) h5
    rw [abs_of_nonneg (sq_nonneg _)]
    exact le_trans h2 h4
  have hboundM : ∀ u v, u ∈ Set.Ioo 0 R₁ → v ∈ Set.Ioo 0 R₂ →
      |4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)| ≤ 4 := by
    intro u v hu hv
    have hu' : 0 < u := hu.1
    have hv' : 0 < v := hv.1
    have h3 : (0:ℝ) < 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2) := by positivity
    have h5 : (1:ℝ) ≤ Real.pi ^ 2 * (1 + u + v) ^ 2 := by
      have h6 : (1:ℝ) ≤ Real.pi ^ 2 := pi_sq_one_le
      have h7 : (1:ℝ) ≤ (1 + u + v) ^ 2 := by
        have : (1:ℝ) ≤ 1 + u + v := by linarith
        nlinarith
      exact one_le_mul_of_one_le_of_one_le h6 h7
    rw [abs_of_pos h3]
    exact div_le_self (by norm_num : (0:ℝ) ≤ 4) h5
  have hmono : (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, F p.1 p.2 ^ 2)
      ≤ ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + p.1 + p.2) ^ 2) := by
    refine MeasureTheory.integral_mono_ae
      (integrable_rect_on (fun u v => F u v ^ 2) R₁ R₂ hF2m 4 hboundF)
      (integrable_rect_on (fun u v => 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)) R₁ R₂ hMm 4 hboundM) ?_
    refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
    intro p hp
    exact hF p.1 p.2 (Set.mem_prod.mp hp).1 (Set.mem_prod.mp hp).2
  have hFubini : (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + p.1 + p.2) ^ 2))
      = ∫ x in Set.Ioo 0 R₁, ∫ y in Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2) :=
    integral_prod_rect (fun u v => 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)) R₁ R₂ hMm 4 hboundM
  have hG : MeasureTheory.Integrable
      (fun x : ℝ => ∫ y in Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2))
      (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)) :=
    MeasureTheory.Integrable.integral_prod_left
      (integrable_rect (fun u v => 4 / (Real.pi ^ 2 * (1 + u + v) ^ 2)) R₁ R₂ hMm 4 hboundM)
  have hG2 : MeasureTheory.Integrable (fun x : ℝ => 4 / (Real.pi ^ 2 * (1 + x)))
      (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)) :=
    integrable_Ioo (fun x => 4 / (Real.pi ^ 2 * (1 + x))) R₁ (by fun_prop) 4 (fun x hx => by
      have hx' : 0 < x := hx.1
      have h3 : (0:ℝ) < 4 / (Real.pi ^ 2 * (1 + x)) := by positivity
      rw [abs_of_pos h3]
      exact div_le_self (by norm_num : (0:ℝ) ≤ 4)
        (one_le_mul_of_one_le_of_one_le pi_sq_one_le (by linarith : (1:ℝ) ≤ 1 + x)))
  have houter : (∫ x in Set.Ioo 0 R₁, ∫ y in Set.Ioo 0 R₂, 4 / (Real.pi ^ 2 * (1 + x + y) ^ 2))
      ≤ ∫ x in Set.Ioo 0 R₁, 4 / (Real.pi ^ 2 * (1 + x)) := by
    refine MeasureTheory.integral_mono_ae hG hG2 ?_
    refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
    intro x hx
    exact inner_majorant_le x R₂ hx.1 (by linarith)
  have houter2 : (∫ x in Set.Ioo 0 R₁, 4 / (Real.pi ^ 2 * (1 + x)))
      = (4 / Real.pi ^ 2) * Real.log (1 + R₁) := by
    have key : ∀ x : ℝ, 4 / (Real.pi ^ 2 * (1 + x))
        = (4 / Real.pi ^ 2) * ((1 + x)⁻¹) := by
      intro x
      by_cases hx : (1:ℝ) + x = 0
      · simp [hx]
      · field_simp [hx, Real.pi_ne_zero] <;> try ring
    rw [MeasureTheory.integral_congr_ae
        (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun x _ => key x))]
    rw [MeasureTheory.integral_const_mul]
    have hbridge : (∫ x in Set.Ioo 0 R₁, (1 + x)⁻¹) = ∫ x in (0:ℝ)..R₁, (1 + x)⁻¹ :=
      setIoo_integral_eq_interval (fun x => (1 + x)⁻¹) 0 R₁ (by linarith)
    rw [hbridge, int_one_add_inv R₁ (by linarith)]
  have hlog : Real.log (1 + R₁) ≤ 1 + Real.log R₁ + Real.log R₂ := by
    have h1 : Real.log (1 + R₁) ≤ 1 + Real.log R₁ := by
      have h2 : (1:ℝ) + R₁ ≤ 2 * R₁ := by linarith
      have h3 : Real.log (1 + R₁) ≤ Real.log (2 * R₁) :=
        Real.log_le_log (by linarith : (0:ℝ) < 1 + R₁) h2
      have h4 : Real.log (2 * R₁) = Real.log 2 + Real.log R₁ :=
        Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : R₁ ≠ 0)
      have h5 : Real.log 2 ≤ (1:ℝ) := le_trans Real.log_two_lt_d9.le (by norm_num)
      linarith
    have h6 : (0:ℝ) ≤ Real.log R₂ := Real.log_nonneg (by linarith)
    linarith
  refine le_trans hmono (le_trans (by rw [hFubini]) (le_trans houter ?_))
  rw [houter2]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

theorem hs_sinc_le (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel
      ≤ (4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) := by
  have hdef : SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
        SphereLib.Slepian.sincKernel
      = ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, SphereLib.Slepian.sincKernel p.1 p.2 ^ 2 := rfl
  rw [hdef]
  exact rect_majorant_bound (fun u v => SphereLib.Slepian.sincKernel u v) R₁ R₂ hR₁ hR₂
    SphereLib.Slepian.Internal.SincFormBound.Proof.sincKernel_uncurry_cont.measurable
    (fun u v hu hv => sincKernel_sq_le u v (le_of_lt hu.1) (le_of_lt hv.1))

theorem hs_ycut_le (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂)
      ≤ (4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) := by
  have hdef : SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂)
      = ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, Ycut R₁ R₂ p.1 p.2 ^ 2 := rfl
  rw [hdef]
  exact rect_majorant_bound (fun u v => Ycut R₁ R₂ u v) R₁ R₂ hR₁ hR₂
    (Ycut_uncurry_measurable R₁ R₂)
    (fun u v hu hv => Ycut_sq_le R₁ R₂ u v (le_of_lt hu.1) (le_of_lt hv.1))

theorem diff_sq_pointwise (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    ∀ p : ℝ × ℝ, p ∈ Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂ →
      (SphereLib.Slepian.sincKernel p.1 p.2 - Ycut R₁ R₂ p.1 p.2) ^ 2
        ≤ 32 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2) := by
  intro p hp
  have hu : (0:ℝ) < p.1 := (Set.mem_prod.mp hp).1.1
  have hv : (0:ℝ) < p.2 := (Set.mem_prod.mp hp).2.1
  have hu' : p.1 < R₁ := (Set.mem_prod.mp hp).1.2
  have hv' : p.2 < R₂ := (Set.mem_prod.mp hp).2.2
  have hpos : (0:ℝ) < 32 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2) := by positivity
  by_cases hcond : (1 < p.1 ∧ p.1 < R₁) ∧ (1 < p.2 ∧ p.2 < R₂)
  · have hY : Ycut R₁ R₂ p.1 p.2 = SphereLib.Slepian.sincKernel p.1 p.2 := by
      simp [Ycut, hcond]
    have hz : (0:ℝ) ^ 2 = 0 := by norm_num
    rw [hY, sub_self, hz]
    exact le_of_lt hpos
  · have hY : Ycut R₁ R₂ p.1 p.2 = 0 := by
      simp [Ycut, hcond]
    rw [hY, sub_zero]
    have hcases : p.1 ≤ 1 ∨ p.2 ≤ 1 := by
      by_contra hh
      rcases not_or.mp hh with ⟨h1, h2⟩
      have h1' : 1 < p.1 := lt_of_not_ge h1
      have h2' : 1 < p.2 := lt_of_not_ge h2
      exact hcond ⟨⟨h1', hu'⟩, h2', hv'⟩
    rcases hcases with hle | hle
    · have hright : SphereLib.Slepian.sincKernel p.1 p.2 ^ 2
          ≤ 4 / (Real.pi ^ 2 * (1 + p.2) ^ 2) :=
        sincKernel_sq_le_right p.1 p.2 (le_of_lt hu) (le_of_lt hv)
      have hle2 : 4 / (Real.pi ^ 2 * (1 + p.2) ^ 2)
          ≤ 32 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2) := by
        have hden : (0:ℝ) < Real.pi ^ 2 * (1 + p.2) ^ 2 := by positivity
        have hden2 : (0:ℝ) < Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2 := by positivity
        rw [div_le_div_iff₀ hden hden2]
        have hpm : (1 + p.1) ^ 2 ≤ 8 := by nlinarith
        nlinarith [sq_nonneg (1 + p.2)]
      exact le_trans hright hle2
    · have hright : SphereLib.Slepian.sincKernel p.1 p.2 ^ 2
          ≤ 4 / (Real.pi ^ 2 * (1 + p.1) ^ 2) :=
        sincKernel_sq_le_left p.1 p.2 (le_of_lt hu) (le_of_lt hv)
      have hle2 : 4 / (Real.pi ^ 2 * (1 + p.1) ^ 2)
          ≤ 32 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2) := by
        have hden : (0:ℝ) < Real.pi ^ 2 * (1 + p.1) ^ 2 := by positivity
        have hden2 : (0:ℝ) < Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2 := by positivity
        rw [div_le_div_iff₀ hden hden2]
        have hpm : (1 + p.2) ^ 2 ≤ 8 := by nlinarith
        nlinarith [sq_nonneg (1 + p.1)]
      exact le_trans hright hle2

theorem diff_majorant_bound (R₁ R₂ : ℝ) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        (SphereLib.Slepian.sincKernel p.1 p.2 - Ycut R₁ R₂ p.1 p.2) ^ 2)
      ≤ 32 / Real.pi ^ 2 := by
  have hMm : Measurable (Function.uncurry
      (fun u v : ℝ => 32 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2))) := by
    fun_prop
  have hDm : Measurable (Function.uncurry
      (fun u v : ℝ => (SphereLib.Slepian.sincKernel u v - Ycut R₁ R₂ u v) ^ 2)) := by
    have h1 : Measurable (Function.uncurry (fun u v : ℝ => SphereLib.Slepian.sincKernel u v)) :=
      SphereLib.Slepian.Internal.SincFormBound.Proof.sincKernel_uncurry_cont.measurable
    have h2 : Measurable (Function.uncurry (fun u v : ℝ => Ycut R₁ R₂ u v)) :=
      Ycut_uncurry_measurable R₁ R₂
    have h3 : Measurable (fun p : ℝ × ℝ =>
        (Function.uncurry (fun u v : ℝ => SphereLib.Slepian.sincKernel u v) p
          - Function.uncurry (fun u v : ℝ => Ycut R₁ R₂ u v) p) ^ 2) :=
      (h1.sub h2).pow_const (2:ℕ)
    exact h3
  have hboundD : ∀ u v, u ∈ Set.Ioo 0 R₁ → v ∈ Set.Ioo 0 R₂ →
      |(SphereLib.Slepian.sincKernel u v - Ycut R₁ R₂ u v) ^ 2| ≤ 32 := by
    intro u v hu hv
    have hu' : 0 < u := hu.1
    have hv' : 0 < v := hv.1
    rw [abs_of_nonneg (sq_nonneg _)]
    have h2 : (SphereLib.Slepian.sincKernel u v - Ycut R₁ R₂ u v) ^ 2
        ≤ 32 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2) :=
      diff_sq_pointwise R₁ R₂ hR₁ hR₂ (u, v) (Set.mem_prod.mpr ⟨hu, hv⟩)
    have h5 : (1:ℝ) ≤ Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2 :=
      one_le_pi_sq_sq2 u v hu' hv'
    have h4 : 32 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2) ≤ 32 :=
      div_le_self (by norm_num : (0:ℝ) ≤ 32) h5
    exact le_trans h2 h4
  have hboundM : ∀ u v, u ∈ Set.Ioo 0 R₁ → v ∈ Set.Ioo 0 R₂ →
      |32 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2)| ≤ 32 := by
    intro u v hu hv
    have hu' : 0 < u := hu.1
    have hv' : 0 < v := hv.1
    have h3 : (0:ℝ) < 32 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2) := by positivity
    have h5 : (1:ℝ) ≤ Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2 :=
      one_le_pi_sq_sq2 u v hu' hv'
    rw [abs_of_pos h3]
    exact div_le_self (by norm_num : (0:ℝ) ≤ 32) h5
  have hmono : (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        (SphereLib.Slepian.sincKernel p.1 p.2 - Ycut R₁ R₂ p.1 p.2) ^ 2)
      ≤ ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          32 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2) := by
    refine MeasureTheory.integral_mono_ae
      (integrable_rect_on (fun u v => (SphereLib.Slepian.sincKernel u v - Ycut R₁ R₂ u v) ^ 2)
        R₁ R₂ hDm 32 hboundD)
      (integrable_rect_on (fun u v => 32 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2))
        R₁ R₂ hMm 32 hboundM) ?_
    refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
    intro p hp
    exact diff_sq_pointwise R₁ R₂ hR₁ hR₂ p hp
  have hFubini : (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        32 / (Real.pi ^ 2 * (1 + p.1) ^ 2 * (1 + p.2) ^ 2))
      = ∫ x in Set.Ioo 0 R₁, ∫ y in Set.Ioo 0 R₂,
          32 / (Real.pi ^ 2 * (1 + x) ^ 2 * (1 + y) ^ 2) :=
    integral_prod_rect (fun u v => 32 / (Real.pi ^ 2 * (1 + u) ^ 2 * (1 + v) ^ 2))
      R₁ R₂ hMm 32 hboundM
  have key : ∀ x y : ℝ, 32 / (Real.pi ^ 2 * (1 + x) ^ 2 * (1 + y) ^ 2)
      = (32 / (Real.pi ^ 2 * (1 + x) ^ 2)) * (1 / (1 + y) ^ 2) := by
    intro x y
    by_cases hx : (1:ℝ) + x = 0
    · simp [hx]
    by_cases hy : (1:ℝ) + y = 0
    · simp [hy]
    field_simp [hx, hy, Real.pi_ne_zero] <;> try ring
  have hinner : ∀ x ∈ Set.Ioo 0 R₁,
      (∫ y in Set.Ioo 0 R₂, 32 / (Real.pi ^ 2 * (1 + x) ^ 2 * (1 + y) ^ 2))
        = (32 / (Real.pi ^ 2 * (1 + x) ^ 2)) * (1 - 1 / (1 + R₂)) := by
    intro x hx
    rw [MeasureTheory.integral_congr_ae
        (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun y _ => key x y))]
    rw [MeasureTheory.integral_const_mul]
    have hbridge : (∫ y in Set.Ioo 0 R₂, 1 / (1 + y) ^ 2) = ∫ y in (0:ℝ)..R₂, 1 / (1 + y) ^ 2 :=
      setIoo_integral_eq_interval (fun y => 1 / (1 + y) ^ 2) 0 R₂ (by linarith)
    rw [hbridge, int_inv_sq_form 1 R₂ (by norm_num) (by linarith), div_one]
  have houter : (∫ x in Set.Ioo 0 R₁, ∫ y in Set.Ioo 0 R₂,
        32 / (Real.pi ^ 2 * (1 + x) ^ 2 * (1 + y) ^ 2))
      = (∫ x in Set.Ioo 0 R₁, 32 / (Real.pi ^ 2 * (1 + x) ^ 2)) * (1 - 1 / (1 + R₂)) := by
    have hconv : (fun x : ℝ => ∫ y in Set.Ioo 0 R₂,
          32 / (Real.pi ^ 2 * (1 + x) ^ 2 * (1 + y) ^ 2))
        =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 R₁)]
        (fun x : ℝ => (32 / (Real.pi ^ 2 * (1 + x) ^ 2)) * (1 - 1 / (1 + R₂))) := by
      refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
      intro x hx
      exact hinner x hx
    rw [MeasureTheory.integral_congr_ae hconv]
    exact MeasureTheory.integral_mul_const (1 - 1 / (1 + R₂))
      (fun x : ℝ => 32 / (Real.pi ^ 2 * (1 + x) ^ 2))
  have houterval : (∫ x in Set.Ioo 0 R₁, 32 / (Real.pi ^ 2 * (1 + x) ^ 2))
      = (32 / Real.pi ^ 2) * (1 - 1 / (1 + R₁)) := by
    have key2 : ∀ x : ℝ, 32 / (Real.pi ^ 2 * (1 + x) ^ 2)
        = (32 / Real.pi ^ 2) * (1 / (1 + x) ^ 2) := by
      intro x
      by_cases hx : (1:ℝ) + x = 0
      · simp [hx]
      · field_simp [hx, Real.pi_ne_zero] <;> try ring
    rw [MeasureTheory.integral_congr_ae
        (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun x _ => key2 x))]
    rw [MeasureTheory.integral_const_mul]
    have hbridge : (∫ x in Set.Ioo 0 R₁, 1 / (1 + x) ^ 2) = ∫ x in (0:ℝ)..R₁, 1 / (1 + x) ^ 2 :=
      setIoo_integral_eq_interval (fun x => 1 / (1 + x) ^ 2) 0 R₁ (by linarith)
    rw [hbridge, int_inv_sq_form 1 R₁ (by norm_num) (by linarith), div_one]
  have hI1 : (1:ℝ) - 1 / (1 + R₁) ≤ 1 := by
    have : (0:ℝ) ≤ 1 / (1 + R₁) := div_nonneg (by norm_num) (by linarith)
    linarith
  have hI2 : (1:ℝ) - 1 / (1 + R₂) ≤ 1 := by
    have : (0:ℝ) ≤ 1 / (1 + R₂) := div_nonneg (by norm_num) (by linarith)
    linarith
  have hI1n : (0:ℝ) ≤ (1:ℝ) - 1 / (1 + R₁) := by
    have : (1:ℝ) / (1 + R₁) ≤ 1 := by
      rw [div_le_one (by linarith : (0:ℝ) < 1 + R₁)]
      linarith
    linarith
  have hI2n : (0:ℝ) ≤ (1:ℝ) - 1 / (1 + R₂) := by
    have : (1:ℝ) / (1 + R₂) ≤ 1 := by
      rw [div_le_one (by linarith : (0:ℝ) < 1 + R₂)]
      linarith
    linarith
  refine le_trans hmono (le_trans (by rw [hFubini]) ?_)
  rw [houter, houterval]
  have hassoc : ((32:ℝ) / Real.pi ^ 2) * (1 - 1 / (1 + R₁)) * (1 - 1 / (1 + R₂))
      = ((32:ℝ) / Real.pi ^ 2) * ((1 - 1 / (1 + R₁)) * (1 - 1 / (1 + R₂))) := by ring
  rw [hassoc]
  have hprod : (1 - 1 / (1 + R₁)) * (1 - 1 / (1 + R₂)) ≤ 1 :=
    mul_le_one₀ hI1 hI2n hI2
  have hfin : ((32:ℝ) / Real.pi ^ 2) * ((1 - 1 / (1 + R₁)) * (1 - 1 / (1 + R₂)))
      ≤ (32 / Real.pi ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left hprod (by positivity)
  simpa using hfin

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
  |SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
      SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) SphereLib.Slepian.sincKernel| ≤
    C * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by
  intro n hn
  refine ⟨2 * (n:ℝ) * Real.sqrt (32 / Real.pi ^ 2) * Real.sqrt (4 / Real.pi ^ 2), ?_⟩
  intro R₁ R₂ hR₁ hR₂
  have hR₁' : (0:ℝ) < R₁ := by linarith
  have hR₂' : (0:ℝ) < R₂ := by linarith
  have hFB := SphereLib.Slepian.Internal.SincFormBound.Proof.main R₁ R₂ hR₁' hR₂'
  have hCY := SphereLib.Analysis.Internal.CyclicTelescoping.main n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
    SphereLib.Slepian.sincKernel (Ycut R₁ R₂) hn
    (by measurability) (by measurability)
    hFB.1 (isHS_ycut R₁ R₂ hR₁' hR₂') hFB.2 (formBound_ycut R₁ R₂ hR₁ hR₂)
  have hcut := cycMoment_cutoff n R₁ R₂
  have hd : SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
        (fun x y => SphereLib.Slepian.sincKernel x y - Ycut R₁ R₂ x y)
      ≤ 32 / Real.pi ^ 2 := by
    have hdef : SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
          (fun x y => SphereLib.Slepian.sincKernel x y - Ycut R₁ R₂ x y)
        = ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
            (SphereLib.Slepian.sincKernel p.1 p.2 - Ycut R₁ R₂ p.1 p.2) ^ 2 := rfl
    rw [hdef]
    exact diff_majorant_bound R₁ R₂ hR₁ hR₂
  have hx : SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
        SphereLib.Slepian.sincKernel
      ≤ (4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) :=
    hs_sinc_le R₁ R₂ hR₁ hR₂
  have hy : SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂)
      ≤ (4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) :=
    hs_ycut_le R₁ R₂ hR₁ hR₂
  have hmax : max
        (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
          SphereLib.Slepian.sincKernel))
        (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂)))
      ≤ Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by
    have e2 : Real.sqrt ((4 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂))
        = Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) :=
      Real.sqrt_mul (by positivity) _
    have a1 : Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
        SphereLib.Slepian.sincKernel)
        ≤ Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by
      rw [← e2]
      exact Real.sqrt_le_sqrt hx
    have a2 : Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂))
        ≤ Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by
      rw [← e2]
      exact Real.sqrt_le_sqrt hy
    exact max_le a1 a2
  rw [← hcut]
  calc |SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
          SphereLib.Slepian.sincKernel -
        SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂)|
      ≤ 2 * (n:ℝ) *
          Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
            (fun x y => SphereLib.Slepian.sincKernel x y - Ycut R₁ R₂ x y)) *
          max (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
            SphereLib.Slepian.sincKernel))
            (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂))) :=
      hCY
    _ ≤ 2 * (n:ℝ) * Real.sqrt (32 / Real.pi ^ 2) *
          (Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂)) :=
      mul_le_mul3 (2 * (n:ℝ))
        (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
          (fun x y => SphereLib.Slepian.sincKernel x y - Ycut R₁ R₂ x y)))
        (Real.sqrt (32 / Real.pi ^ 2))
        (max (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
            SphereLib.Slepian.sincKernel))
          (Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (Ycut R₁ R₂))))
        (Real.sqrt (4 / Real.pi ^ 2) * Real.sqrt (1 + Real.log R₁ + Real.log R₂))
        (by positivity) (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
        (Real.sqrt_le_sqrt hd) hmax
    _ = (2 * (n:ℝ) * Real.sqrt (32 / Real.pi ^ 2) * Real.sqrt (4 / Real.pi ^ 2)) *
          Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by ring


end SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof
