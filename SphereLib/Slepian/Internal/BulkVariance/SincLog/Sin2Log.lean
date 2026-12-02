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
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs
import SphereLib.Slepian.Internal.TotalVariance.LogOsc

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs

/-! The proof of `BulkVariance.SincLog.Sin2Log`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.SincLog.Sin2Log

lemma sl_sin2_integrable_start :
    IntervalIntegrable (fun x : ℝ => Real.sin x ^ 2 / x) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  apply MeasureTheory.Measure.integrableOn_of_bounded
    (μ := MeasureTheory.volume) (s := Set.Ioc (0 : ℝ) 1)
  · exact measure_Ioc_lt_top.ne
  · exact (by measurability : Measurable (fun x : ℝ => Real.sin x ^ 2 / x)).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    have hx0 : 0 < x := hx.1
    have hs : |Real.sin x| ≤ x := by
      calc
        |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
        _ = x := abs_of_pos hx0
    have hs2 : Real.sin x ^ 2 ≤ x ^ 2 := by
      have hsq := (sq_le_sq₀ (abs_nonneg (Real.sin x)) hx0.le).2 hs
      simpa only [sq_abs] using hsq
    have hnonneg : 0 ≤ Real.sin x ^ 2 / x := div_nonneg (sq_nonneg _) hx0.le
    have hup : Real.sin x ^ 2 / x ≤ 1 := by
      rw [div_le_one hx0]
      calc
        Real.sin x ^ 2 ≤ x ^ 2 := hs2
        _ ≤ x := by nlinarith [hx.2]
    simpa [abs_of_nonneg hnonneg] using hup

lemma sl_sin2_start_bounds :
    0 ≤ (∫ x in (0 : ℝ)..1, Real.sin x ^ 2 / x) ∧
      (∫ x in (0 : ℝ)..1, Real.sin x ^ 2 / x) ≤ 1 := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  have hf := sl_sin2_integrable_start
  have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  constructor
  · calc
      0 = ∫ x in (0 : ℝ)..1, (0 : ℝ) := by simp
      _ ≤ ∫ x in (0 : ℝ)..1, Real.sin x ^ 2 / x :=
        intervalIntegral.integral_mono_on hle hzero hf (by
          intro x hx
          have hx0 : 0 ≤ x := hx.1
          by_cases hxz : x = 0
          · simp [hxz]
          · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxz)
            exact div_nonneg (sq_nonneg _) hxpos.le)
  · calc
      (∫ x in (0 : ℝ)..1, Real.sin x ^ 2 / x) ≤ ∫ x in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hle hf hone (by
          intro x hx
          by_cases hxz : x = 0
          · simp [hxz]
          · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxz)
            have hs : |Real.sin x| ≤ x := by
              calc
                |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
                _ = x := abs_of_pos hxpos
            have hs2 : Real.sin x ^ 2 ≤ x ^ 2 := by
              have hsq := (sq_le_sq₀ (abs_nonneg (Real.sin x)) hxpos.le).2 hs
              simpa only [sq_abs] using hsq
            have hn : 0 ≤ Real.sin x ^ 2 / x := div_nonneg (sq_nonneg _) hxpos.le
            have hu : Real.sin x ^ 2 / x ≤ 1 := by
              rw [div_le_one hxpos]
              calc
                Real.sin x ^ 2 ≤ x ^ 2 := hs2
                _ ≤ x := by nlinarith [hx.2]
            exact hu)
      _ = 1 := by simp

lemma sl_sin2_cos_integrable (X : ℝ) (hX : 1 ≤ X) :
    IntervalIntegrable (fun x : ℝ => Real.cos (2 * x) * x⁻¹)
      MeasureTheory.volume 1 X := by
  have hpos : ∀ x ∈ Set.uIcc (1 : ℝ) X, 0 < x := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 : ℝ) X := by
      simpa only [Set.uIcc_of_le hX] using hx
    exact lt_of_lt_of_le (by norm_num) hx'.1
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 1 X := by
    apply intervalIntegral.intervalIntegrable_inv (f := fun x : ℝ => x)
    · intro x hx
      exact ne_of_gt (hpos x hx)
    · fun_prop
  have hsin : ContinuousOn (fun x : ℝ => Real.cos (2 * x)) (Set.uIcc 1 X) := by fun_prop
  have hinvcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc 1 X) := by
    exact continuousOn_id.inv₀ (by intro x hx; exact ne_of_gt (hpos x hx))
  exact (hsin.mul hinvcont).intervalIntegrable

lemma sl_sin2_cos_osc_bound (X : ℝ) (hX : 1 ≤ X) :
    |∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹| ≤ 2 := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hpos : ∀ x ∈ Set.uIcc (1 : ℝ) X, 0 < x := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 : ℝ) X := by
      simpa only [Set.uIcc_of_le hX] using hx
    exact lt_of_lt_of_le (by norm_num) hx'.1
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 1 X := by
    apply intervalIntegral.intervalIntegrable_inv (f := fun x : ℝ => x)
    · intro x hx
      exact ne_of_gt (hpos x hx)
    · fun_prop
  have hinvsq : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) MeasureTheory.volume 1 X := by
    apply intervalIntegral.intervalIntegrable_inv (f := fun x : ℝ => x ^ 2)
    · intro x hx
      exact pow_ne_zero 2 (ne_of_gt (hpos x hx))
    · fun_prop
  have hnegInvSq : IntervalIntegrable (fun x : ℝ => -(x ^ 2)⁻¹) MeasureTheory.volume 1 X :=
    hinvsq.neg
  have hsinQcont : ContinuousOn
      (fun x : ℝ => Real.sin (2 * x) * (x ^ 2)⁻¹) (Set.uIcc 1 X) := by
    have hs : ContinuousOn (fun x : ℝ => Real.sin (2 * x)) (Set.uIcc 1 X) := by fun_prop
    have hq : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc 1 X) := by
      exact (continuousOn_id.pow 2).inv₀ (by
        intro x hx
        exact pow_ne_zero 2 (ne_of_gt (hpos x hx)))
    exact hs.mul hq
  have hsinQ : IntervalIntegrable
      (fun x : ℝ => Real.sin (2 * x) * (x ^ 2)⁻¹) MeasureTheory.volume 1 X :=
    hsinQcont.intervalIntegrable
  have hdu : ∀ x ∈ Set.uIcc (1 : ℝ) X,
      HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := by
    intro x hx
    exact hasDerivAt_inv (ne_of_gt (hpos x hx))
  have hdv : ∀ x ∈ Set.uIcc (1 : ℝ) X,
      HasDerivAt (fun y : ℝ => Real.sin (2 * y)) (2 * Real.cos (2 * x)) x := by
    intro x hx
    have hi : HasDerivAt (fun y : ℝ => y * 2) 2 x := by
      simpa using (hasDerivAt_id x).mul_const 2
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (x * 2)).comp x hi
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ => x⁻¹)
    (u' := fun x : ℝ => -(x ^ 2)⁻¹)
    (v := fun x : ℝ => Real.sin (2 * x))
    (v' := fun x : ℝ => 2 * Real.cos (2 * x))
    hdu hdv hnegInvSq (by
      have hs : ContinuousOn (fun x : ℝ => 2 * Real.cos (2 * x)) (Set.uIcc 1 X) := by fun_prop
      exact hs.intervalIntegrable)
  have hleft :
      (∫ x in (1 : ℝ)..X, x⁻¹ * (2 * Real.cos (2 * x))) =
        2 * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹) := by
    calc
      _ = ∫ x in (1 : ℝ)..X, 2 * (Real.cos (2 * x) * x⁻¹) := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      _ = 2 * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹) := by
        rw [intervalIntegral.integral_const_mul]
  have hrel :
      2 * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹) =
        X⁻¹ * Real.sin (2 * X) - (1 : ℝ)⁻¹ * Real.sin 2 +
          ∫ x in (1 : ℝ)..X, Real.sin (2 * x) * (x ^ 2)⁻¹ := by
    rw [← hleft]
    have hparts' := hparts
    have hsincomm :
        (∫ x in (1 : ℝ)..X, (-(x ^ 2)⁻¹) * Real.sin (2 * x)) =
          - ∫ x in (1 : ℝ)..X, Real.sin (2 * x) * (x ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    rw [hsincomm] at hparts'
    simpa [mul_comm, mul_left_comm, mul_assoc] using hparts'
  have hQ : (∫ x in (1 : ℝ)..X, (x ^ 2)⁻¹) = 1 - X⁻¹ := by
    simpa using
      (SphereLib.Slepian.Internal.TotalVariance.LogOsc.t2_inv_sq_integral
        1 X (by norm_num) hXpos (by simpa using hX))
  have hQle : (∫ x in (1 : ℝ)..X, (x ^ 2)⁻¹) ≤ 1 := by
    rw [hQ]
    have hInv : 0 ≤ X⁻¹ := by positivity
    linarith
  have hsinAbs :
      |∫ x in (1 : ℝ)..X, Real.sin (2 * x) * (x ^ 2)⁻¹| ≤ 1 := by
    have hupper :
        (∫ x in (1 : ℝ)..X, Real.sin (2 * x) * (x ^ 2)⁻¹) ≤
          ∫ x in (1 : ℝ)..X, (x ^ 2)⁻¹ := by
      apply intervalIntegral.integral_mono_on hX hsinQ hinvsq
      intro x hx
      have hq : 0 ≤ (x ^ 2)⁻¹ := by positivity
      have hs := abs_le.mp (Real.abs_sin_le_one (2 * x))
      calc
        Real.sin (2 * x) * (x ^ 2)⁻¹ ≤ 1 * (x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hs.2 hq
        _ = (x ^ 2)⁻¹ := by ring
    have hlower :
        -(∫ x in (1 : ℝ)..X, (x ^ 2)⁻¹) ≤
          ∫ x in (1 : ℝ)..X, Real.sin (2 * x) * (x ^ 2)⁻¹ := by
      calc
        -(∫ x in (1 : ℝ)..X, (x ^ 2)⁻¹) =
            ∫ x in (1 : ℝ)..X, -(x ^ 2)⁻¹ := by rw [intervalIntegral.integral_neg]
        _ ≤ ∫ x in (1 : ℝ)..X, Real.sin (2 * x) * (x ^ 2)⁻¹ := by
          apply intervalIntegral.integral_mono_on hX hnegInvSq hsinQ
          intro x hx
          have hq : 0 ≤ (x ^ 2)⁻¹ := by positivity
          have hs := abs_le.mp (Real.abs_sin_le_one (2 * x))
          calc
            -(x ^ 2)⁻¹ = (-1) * (x ^ 2)⁻¹ := by ring
            _ ≤ Real.sin (2 * x) * (x ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hs.1 hq
    rw [abs_le]
    constructor <;> linarith
  have hendX : |X⁻¹ * Real.sin (2 * X)| ≤ 1 := by
    rw [abs_mul]
    have hi : 0 ≤ X⁻¹ := by positivity
    rw [abs_of_nonneg hi]
    calc
      X⁻¹ * |Real.sin (2 * X)| ≤ X⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hi
      _ ≤ 1 := by
        rw [mul_one, inv_le_one₀ hXpos]
        exact hX
  have hend1 : |(1 : ℝ)⁻¹ * Real.sin 2| ≤ 1 := by
    norm_num [abs_mul, Real.abs_sin_le_one]
  have hbdry : |X⁻¹ * Real.sin (2 * X) - (1 : ℝ)⁻¹ * Real.sin 2| ≤ 2 := by
    calc
      _ ≤ |X⁻¹ * Real.sin (2 * X)| + |(1 : ℝ)⁻¹ * Real.sin 2| := by
        simpa [sub_eq_add_neg, abs_neg] using
          (abs_add_le (X⁻¹ * Real.sin (2 * X)) (-((1 : ℝ)⁻¹ * Real.sin 2)))
      _ ≤ 2 := by linarith
  have htwo :
      |2 * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹)| ≤ 3 := by
    rw [hrel]
    calc
      |X⁻¹ * Real.sin (2 * X) - (1 : ℝ)⁻¹ * Real.sin 2 +
          ∫ x in (1 : ℝ)..X, Real.sin (2 * x) * (x ^ 2)⁻¹|
        ≤ |X⁻¹ * Real.sin (2 * X) - (1 : ℝ)⁻¹ * Real.sin 2| +
          |∫ x in (1 : ℝ)..X, Real.sin (2 * x) * (x ^ 2)⁻¹| := abs_add_le _ _
      _ ≤ 3 := by linarith
  have habs :
      |2 * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹)| =
        2 * |∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs] at htwo
  nlinarith

lemma sl_sin2_high_integrable (X : ℝ) (hX : 1 ≤ X) :
    IntervalIntegrable (fun x : ℝ => Real.sin x ^ 2 / x) MeasureTheory.volume 1 X := by
  have hs : ContinuousOn (fun x : ℝ => Real.sin x ^ 2 / x) (Set.uIcc 1 X) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : x ∈ Set.Icc (1 : ℝ) X := by
        simpa only [Set.uIcc_of_le hX] using hx
      linarith [hx'.1]
  exact hs.intervalIntegrable

lemma sl_sin2_high_decomp (X : ℝ) (hX : 1 ≤ X) :
    (∫ x in (1 : ℝ)..X, Real.sin x ^ 2 / x) =
      Real.log X / 2 -
        (1 / 2) * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hsinInt := sl_sin2_high_integrable X hX
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 1 X := by
    apply intervalIntegral.intervalIntegrable_inv (f := fun x : ℝ => x)
    · intro x hx
      have hx' : x ∈ Set.Icc (1 : ℝ) X := by
        simpa only [Set.uIcc_of_le hX] using hx
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx'.1)
    · fun_prop
  have hcos := sl_sin2_cos_integrable X hX
  have hlog := SphereLib.Slepian.Internal.TotalVariance.LogOsc.t2_log_integral
    1 X (by norm_num) hXpos (by simpa using hX)
  have hlog' : (∫ x in (1 : ℝ)..X, x⁻¹) = Real.log X := by
    simpa using hlog
  have hpoint : ∀ x ∈ Set.Icc (1 : ℝ) X,
      Real.sin x ^ 2 / x = (1 / 2) * x⁻¹ - (1 / 2) * (Real.cos (2 * x) * x⁻¹) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)
    rw [Real.sin_sq_eq_half_sub]
    field_simp [hx0]
  calc
    (∫ x in (1 : ℝ)..X, Real.sin x ^ 2 / x) =
        ∫ x in (1 : ℝ)..X, ((1 / 2) * x⁻¹ - (1 / 2) * (Real.cos (2 * x) * x⁻¹)) := by
          apply intervalIntegral.integral_congr
          intro x hx
          have hx' : x ∈ Set.Icc (1 : ℝ) X := by
            simpa only [Set.uIcc_of_le hX] using hx
          exact hpoint x hx'
    _ = (1 / 2) * (∫ x in (1 : ℝ)..X, x⁻¹) -
          (1 / 2) * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹) := by
          rw [intervalIntegral.integral_sub (hinv.const_mul (1 / 2)) (hcos.const_mul (1 / 2)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = Real.log X / 2 -
          (1 / 2) * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹) := by rw [hlog']; ring

theorem main : slSin2Log := by
  refine ⟨2, ?_⟩
  intro X hX
  have hlow := sl_sin2_start_bounds
  have hhigh := sl_sin2_high_decomp X hX
  have hosc := sl_sin2_cos_osc_bound X hX
  have hsplit :
      (∫ x in (0 : ℝ)..X, Real.sin x ^ 2 / x) =
        (∫ x in (0 : ℝ)..1, Real.sin x ^ 2 / x) +
          (∫ x in (1 : ℝ)..X, Real.sin x ^ 2 / x) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      sl_sin2_integrable_start (sl_sin2_high_integrable X hX)
  have hlowabs : |∫ x in (0 : ℝ)..1, Real.sin x ^ 2 / x| ≤ 1 := by
    rw [abs_of_nonneg hlow.1]
    exact hlow.2
  have hoscHalf : |(1 / 2) * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith
  calc
    |(∫ x in (0 : ℝ)..X, Real.sin x ^ 2 / x) - Real.log X / 2| =
        |(∫ x in (0 : ℝ)..1, Real.sin x ^ 2 / x) -
          (1 / 2) * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹)| := by
          rw [hsplit, hhigh]
          ring
    _ ≤ |∫ x in (0 : ℝ)..1, Real.sin x ^ 2 / x| +
          |(1 / 2) * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹)| := by
          simpa [sub_eq_add_neg] using
            (abs_add_le (∫ x in (0 : ℝ)..1, Real.sin x ^ 2 / x)
              (-((1 / 2) * (∫ x in (1 : ℝ)..X, Real.cos (2 * x) * x⁻¹))))
    _ ≤ 2 := by linarith


end SphereLib.Slepian.Internal.BulkVariance.SincLog.Sin2Log
