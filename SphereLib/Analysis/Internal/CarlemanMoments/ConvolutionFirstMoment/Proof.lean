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
import SphereLib.Analysis.Internal.SechIntegrals.Proof

/-! The proof of `CarlemanMoments.ConvolutionFirstMoment`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof

theorem cosh_abs_lower (t : ℝ) : |t| ≤ Real.cosh t := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have h1 : |t| ≤ Real.sinh |t| := (Real.self_le_sinh_iff).2 ht
  have hs : 0 ≤ Real.sinh |t| := (Real.sinh_nonneg_iff).2 ht
  have hc : 0 ≤ Real.cosh |t| := (Real.cosh_pos |t|).le
  have hsq : (Real.sinh |t|) ^ 2 ≤ (Real.cosh |t|) ^ 2 := by
    rw [Real.cosh_sq']
    nlinarith
  have h2 : Real.sinh |t| ≤ Real.cosh |t| :=
    (sq_le_sq₀ hs hc).mp hsq
  simpa only [Real.cosh_abs] using h1.trans h2

theorem sech_half_bound (t : ℝ) :
    1 / Real.cosh t ≤ (1 / Real.cosh (t / 2)) ^ 2 := by
  have hc : Real.cosh (t / 2) ^ 2 ≤ Real.cosh t := by
    calc
      Real.cosh (t / 2) ^ 2 ≤ Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
        nlinarith [sq_nonneg (Real.sinh (t / 2))]
      _ = Real.cosh (2 * (t / 2)) := (Real.cosh_two_mul _).symm
      _ = Real.cosh t := by congr 1; ring
  calc
    1 / Real.cosh t ≤ 1 / (Real.cosh (t / 2) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hc
    _ = (1 / Real.cosh (t / 2)) ^ 2 := by
      field_simp [ne_of_gt (Real.cosh_pos (t / 2))]

theorem sech_pi_sq_integral :
    (∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ 2) = 2 / Real.pi := by
  have h := SphereLib.Analysis.Internal.SechIntegrals.Proof.main 0
  have hs : 2 / 4 * (Real.pi⁻¹ * 2⁻¹ *
      (∫ ξ : ℝ, (Real.cosh (Real.pi * ξ) ^ 2)⁻¹)) =
      (Real.pi ^ 2)⁻¹ * 2⁻¹ := by
    simpa using h
  have hs' : (∫ ξ : ℝ, (Real.cosh (Real.pi * ξ) ^ 2)⁻¹) = 2 / Real.pi := by
    field_simp [Real.pi_ne_zero] at hs ⊢
    nlinarith
  simpa [one_div, inv_pow, pow_two] using hs'

theorem sech_sq_integral :
    (∫ t : ℝ, (1 / Real.cosh t) ^ 2) = 2 := by
  let f : ℝ → ℝ := fun z => (1 / Real.cosh z) ^ 2
  have hp : (∫ ξ : ℝ, f (Real.pi * ξ)) = 2 / Real.pi := by
    simpa [f] using sech_pi_sq_integral
  have hscale : (∫ ξ : ℝ, f (Real.pi * ξ)) =
      (1 / Real.pi) * (∫ t : ℝ, f t) := by
    rw [MeasureTheory.Measure.integral_comp_mul_left]
    simp [smul_eq_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  rw [hp] at hscale
  field_simp [Real.pi_ne_zero] at hscale
  nlinarith

theorem sech_sq_integrable :
    MeasureTheory.Integrable (fun t : ℝ => (1 / Real.cosh t) ^ 2) := by
  by_contra hnot
  have hz : (∫ t : ℝ, (1 / Real.cosh t) ^ 2) = 0 :=
    MeasureTheory.integral_undef hnot
  rw [sech_sq_integral] at hz
  have hp : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  linarith

theorem sech_scaled_integrable :
    MeasureTheory.Integrable (fun z : ℝ => (1 / Real.cosh (z / 4)) ^ 2) := by
  have h := (MeasureTheory.integrable_comp_mul_left_iff
    (g := fun t : ℝ => (1 / Real.cosh t) ^ 2) (R := (1 / 4 : ℝ)) (by norm_num)).mpr
    sech_sq_integrable
  simpa [div_eq_mul_inv, mul_comm] using h

theorem sech_scaled_integral :
    (∫ z : ℝ, (1 / Real.cosh (z / 4)) ^ 2) = 8 := by
  let f : ℝ → ℝ := fun t => (1 / Real.cosh t) ^ 2
  have hscale : (∫ z : ℝ, f (z / 4)) =
      4 * (∫ t : ℝ, f t) := by
    rw [MeasureTheory.Measure.integral_comp_div]
    simp [smul_eq_mul]
  rw [sech_sq_integral] at hscale
  norm_num [f] at hscale ⊢
  exact hscale

theorem first_kernel_bound (y : ℝ) :
    |y| * (1 / (2 * Real.pi * Real.cosh (y / 2))) ≤ 1 / Real.pi := by
  have hnum : |y| ≤ 2 * Real.cosh (y / 2) := by
    have h := cosh_abs_lower (y / 2)
    have hab : |y / 2| = |y| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hab] at h
    linarith
  calc
    |y| * (1 / (2 * Real.pi * Real.cosh (y / 2))) ≤
        (2 * Real.cosh (y / 2)) * (1 / (2 * Real.pi * Real.cosh (y / 2))) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 1 / Real.pi := by
      field_simp [Real.pi_ne_zero, (Real.cosh_pos (y / 2)).ne']

theorem second_kernel_bound (x y : ℝ) :
    1 / (2 * Real.pi * Real.cosh ((x - y) / 2)) ≤
      (1 / (2 * Real.pi)) * (1 / Real.cosh ((x - y) / 4)) ^ 2 := by
  have hs := sech_half_bound ((x - y) / 2)
  have ht : ((x - y) / 2) / 2 = (x - y) / 4 := by ring
  rw [ht] at hs
  calc
    1 / (2 * Real.pi * Real.cosh ((x - y) / 2)) =
        (1 / (2 * Real.pi)) * (1 / Real.cosh ((x - y) / 2)) := by
      field_simp [Real.pi_ne_zero, (Real.cosh_pos ((x - y) / 2)).ne']
    _ ≤ (1 / (2 * Real.pi)) * (1 / Real.cosh ((x - y) / 4)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)

theorem product_kernel_bound (x y : ℝ) :
    |y| * (1 / (2 * Real.pi * Real.cosh (y / 2))) *
      (1 / (2 * Real.pi * Real.cosh ((x - y) / 2)) ) ≤
      (1 / (2 * Real.pi ^ 2)) * (1 / Real.cosh ((x - y) / 4)) ^ 2 := by
  calc
    _ ≤ (1 / Real.pi) * ((1 / (2 * Real.pi)) *
        (1 / Real.cosh ((x - y) / 4)) ^ 2) :=
      mul_le_mul (first_kernel_bound y) (second_kernel_bound x y) (by positivity) (by positivity)
    _ = (1 / (2 * Real.pi ^ 2)) * (1 / Real.cosh ((x - y) / 4)) ^ 2 := by
      field_simp [Real.pi_ne_zero]

theorem main : ∀ x : ℝ,
  0 ≤ (∫ y : ℝ,
    |y| * (1 / (2 * Real.pi * Real.cosh (y / 2))) *
      (1 / (2 * Real.pi * Real.cosh ((x - y) / 2)))) ∧
  (∫ y : ℝ,
    |y| * (1 / (2 * Real.pi * Real.cosh (y / 2))) *
      (1 / (2 * Real.pi * Real.cosh ((x - y) / 2)))) ≤ 1 / 2 := by
  intro x
  constructor
  · positivity
  ·
    let k : ℝ → ℝ := fun z => (1 / Real.cosh z) ^ 2
    let c : ℝ := 1 / (2 * Real.pi ^ 2)
    have hscaled : MeasureTheory.Integrable (fun z : ℝ => k (z / 4)) := by
      simpa [k] using sech_scaled_integrable
    have hpres := MeasureTheory.volume.measurePreserving_sub_left x
    have hkernel : MeasureTheory.Integrable (fun y : ℝ => k ((x - y) / 4)) := by
      have hcomp := hpres.integrable_comp_of_integrable hscaled
      simpa [Function.comp_def, k] using hcomp
    have hmass : (∫ y : ℝ, k ((x - y) / 4)) = 8 := by
      calc
        (∫ y : ℝ, k ((x - y) / 4)) =
            ∫ y : ℝ, (fun z : ℝ => k (z / 4)) (x - y) := by rfl
        _ = ∫ z : ℝ, (fun z : ℝ => k (z / 4)) z :=
          hpres.integral_comp (Homeomorph.subLeft x).measurableEmbedding
            (fun z : ℝ => k (z / 4))
        _ = 8 := by simpa [k] using sech_scaled_integral
    have hmajor : MeasureTheory.Integrable (fun y : ℝ => c * k ((x - y) / 4)) :=
      hkernel.const_mul c
    have hmajorval : (∫ y : ℝ, c * k ((x - y) / 4)) = c * 8 := by
      rw [MeasureTheory.integral_const_mul, hmass]
    have hmono :
        (∫ y : ℝ,
          |y| * (1 / (2 * Real.pi * Real.cosh (y / 2))) *
            (1 / (2 * Real.pi * Real.cosh ((x - y) / 2))) ) ≤
          ∫ y : ℝ, c * k ((x - y) / 4) :=
      MeasureTheory.integral_mono_of_nonneg
        (MeasureTheory.ae_of_all _ (fun y => by positivity)) hmajor
        (MeasureTheory.ae_of_all _ (fun y => product_kernel_bound x y))
    have hpi2 : 8 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    calc
      (∫ y : ℝ,
        |y| * (1 / (2 * Real.pi * Real.cosh (y / 2))) *
          (1 / (2 * Real.pi * Real.cosh ((x - y) / 2))) ) ≤
          ∫ y : ℝ, c * k ((x - y) / 4) := hmono
      _ = c * 8 := hmajorval
      _ ≤ 1 / 2 := by
        dsimp [c]
        calc
          (1 / (2 * Real.pi ^ 2)) * 8 = 4 / (Real.pi ^ 2) := by
            field_simp [Real.pi_ne_zero] <;> ring
          _ ≤ 1 / 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
            nlinarith [hpi2]


end SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof
