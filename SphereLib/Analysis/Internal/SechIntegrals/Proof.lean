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

/-! The proof of `SechIntegrals`. -/

namespace SphereLib.Analysis.Internal.SechIntegrals.Proof

theorem main : ∀ j : ℕ, 2 / (4 : ℝ) ^ (j + 1) * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * (j + 1))) =
  1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j := by
  intro j
  let f : ℝ → ℝ := fun x => Real.exp (2 * Real.pi * x) / (1 + Real.exp (2 * Real.pi * x))
  let df : ℝ → ℝ := fun x => 2 * Real.pi * (f x * (1 - f x))
  let g : ℝ → ℝ := fun t => (t * (1 - t)) ^ j
  have hderiv (x : ℝ) : HasDerivAt f (df x) x := by
    dsimp [f, df]
    have harg : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) x := by
      convert (hasDerivAt_id x).const_mul (2 * Real.pi) using 1
      · ext y
        simp
      · ring
    have he : HasDerivAt (fun y : ℝ => Real.exp (2 * Real.pi * y))
        ((2 * Real.pi) * Real.exp (2 * Real.pi * x)) x := by
      convert (hasDerivAt_exp (x := 2 * Real.pi * x)).comp x harg using 1
      · ext y
        simp only [Function.comp_apply]
        rw [Real.exp_eq_exp_ℝ]
      · rw [Real.exp_eq_exp_ℝ]
        ring
    have hden : HasDerivAt (fun y : ℝ => 1 + Real.exp (2 * Real.pi * y))
        ((2 * Real.pi) * Real.exp (2 * Real.pi * x)) x := by
      simpa using he.add_const 1
    have hne : 1 + Real.exp (2 * Real.pi * x) ≠ 0 := by positivity
    convert he.div hden hne using 1 <;> field_simp <;> ring
  have hpos (x : ℝ) : 0 < f x := by
    dsimp [f]
    positivity
  have hlt (x : ℝ) : f x < 1 := by
    dsimp [f]
    have he : 0 < Real.exp (2 * Real.pi * x) := Real.exp_pos _
    have hden : 0 < 1 + Real.exp (2 * Real.pi * x) := by positivity
    rw [div_lt_one hden]
    linarith
  have hdf_nonneg (x : ℝ) : 0 ≤ df x := by
    dsimp [df]
    have hx : 0 ≤ 1 - f x := le_of_lt (by linarith [hlt x])
    positivity
  have hmap : f '' Set.univ = Set.Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨x, -, rfl⟩
      exact ⟨hpos x, hlt x⟩
    · intro ht
      refine ⟨Real.log (t / (1 - t)) / (2 * Real.pi), Set.mem_univ _, ?_⟩
      dsimp [f]
      have hratio : 0 < t / (1 - t) := div_pos ht.1 (by linarith [ht.2])
      have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
      rw [show 2 * Real.pi * (Real.log (t / (1 - t)) / (2 * Real.pi)) = Real.log (t / (1 - t)) by field_simp [Real.pi_ne_zero]]
      rw [Real.exp_log hratio]
      field_simp [h1t]
      <;> ring
  have hinj : Set.InjOn f Set.univ := by
    intro x hx y hy hxy
    have hmul : Real.exp (2 * Real.pi * x) = Real.exp (2 * Real.pi * y) := by
      dsimp [f] at hxy
      have hxpos : 0 < Real.exp (2 * Real.pi * x) := Real.exp_pos _
      have hypos : 0 < Real.exp (2 * Real.pi * y) := Real.exp_pos _
      field_simp at hxy <;> nlinarith
    have harg := Real.exp_injective hmul
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hxy' : (2 * Real.pi) * x = (2 * Real.pi) * y := by nlinarith [harg]
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hpi) hxy'
  have hchange : (∫ t in Set.Ioo (0 : ℝ) 1, g t) = ∫ x : ℝ, df x * g (f x) := by
    calc
      (∫ t in Set.Ioo (0 : ℝ) 1, g t) = ∫ t in f '' Set.univ, g t := by rw [hmap]
      _ = ∫ x : ℝ, |df x| * g (f x) := by
        simpa [smul_eq_mul] using
          (MeasureTheory.integral_image_eq_integral_abs_deriv_smul
            (s := Set.univ) (f := f) (f' := df)
            (by simp : MeasurableSet (Set.univ : Set ℝ))
            (fun x hx => (hderiv x).hasDerivWithinAt) hinj g)
      _ = ∫ x : ℝ, df x * g (f x) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        rw [abs_of_nonneg (hdf_nonneg x)]
  have hinterval : (∫ t in (0 : ℝ)..1, g t) = ∫ t in Set.Ioo (0 : ℝ) 1, g t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hsec (x : ℝ) : (1 / Real.cosh (Real.pi * x)) ^ 2 = 4 * (f x * (1 - f x)) := by
    dsimp [f]
    have he2 : Real.exp (2 * Real.pi * x) = (Real.exp (Real.pi * x)) ^ 2 := by
      rw [show 2 * Real.pi * x = Real.pi * x + Real.pi * x by ring, Real.exp_add]
      ring
    rw [Real.cosh_eq, Real.exp_neg]
    rw [he2]
    field_simp [Real.exp_ne_zero]
    <;> ring
  have hpoint (x : ℝ) :
      (1 / Real.cosh (Real.pi * x)) ^ (2 * (j + 1)) =
        (4 : ℝ) ^ (j + 1) / (2 * Real.pi) * (df x * g (f x)) := by
    calc
      _ = ((1 / Real.cosh (Real.pi * x)) ^ 2) ^ (j + 1) := by rw [pow_mul]
      _ = (4 * (f x * (1 - f x))) ^ (j + 1) := by rw [hsec]
      _ = (4 : ℝ) ^ (j + 1) * (f x * (1 - f x)) ^ (j + 1) := by rw [mul_pow]
      _ = (4 : ℝ) ^ (j + 1) / (2 * Real.pi) *
          (2 * Real.pi * (f x * (1 - f x)) * (f x * (1 - f x)) ^ j) := by
        field_simp [Real.pi_ne_zero]
        <;> ring
      _ = (4 : ℝ) ^ (j + 1) / (2 * Real.pi) * (df x * g (f x)) := by rfl
  have hint : (∫ x : ℝ, (1 / Real.cosh (Real.pi * x)) ^ (2 * (j + 1))) =
      (4 : ℝ) ^ (j + 1) / (2 * Real.pi) * (∫ x : ℝ, df x * g (f x)) := by
    calc
      _ = ∫ x : ℝ, ((4 : ℝ) ^ (j + 1) / (2 * Real.pi)) * (df x * g (f x)) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        exact hpoint x
      _ = ((4 : ℝ) ^ (j + 1) / (2 * Real.pi)) * (∫ x : ℝ, df x * g (f x)) := by
        rw [MeasureTheory.integral_const_mul]
  have hint2 : (∫ x : ℝ, (1 / Real.cosh (Real.pi * x)) ^ (2 * (j + 1))) =
      (4 : ℝ) ^ (j + 1) / (2 * Real.pi) * (∫ t in (0 : ℝ)..1, g t) := by
    rw [hint, ← hchange, ← hinterval]
  calc
    2 / (4 : ℝ) ^ (j + 1) * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * (j + 1)))
        = 1 / (2 * Real.pi ^ 2) * (∫ t in (0 : ℝ)..1, g t) := by
          rw [hint2]
          have h4 : (4 : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [Real.pi_ne_zero, h4]
          <;> ring
    _ = 1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j := by rfl

end SphereLib.Analysis.Internal.SechIntegrals.Proof
