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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs

/-! The proof of `BulkVariance.SincLog.SquareApply`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.SincLog.SquareApply

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3squareFormula →
      SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slSquareApply := by
  intro hsq
  intro k A hk hA
  let f : ℝ → ℝ := fun r => (k / Real.pi) ^ 2 * Real.sinc (k * r) ^ 2
  have hf : Continuous f := by
    dsimp [f]
    exact continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)
  have hmass :
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc k) 0 A 0 A =
        ∫ t in (0 : ℝ)..A, ∫ s in (0 : ℝ)..A, f (t + s) := by
    simp only [SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass]
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc, f, mul_pow]
  have hdecomp := hsq f A hf (le_of_lt hA)
  let R : ℝ := ∫ r in A..(2 * A), (2 * A - r) * f r
  have hfirst :
      (∫ r in (0 : ℝ)..A, r * f r) =
        (1 / Real.pi ^ 2) * (∫ z in (0 : ℝ)..k * A, Real.sin z ^ 2 / z) := by
    have hpoint : ∀ r ∈ Set.Ioo (0 : ℝ) A,
        r * f r = (k / Real.pi ^ 2) * (Real.sin (k * r) ^ 2 / (k * r)) := by
      intro r hr
      have hr0 : r ≠ 0 := ne_of_gt hr.1
      have hkr : k * r ≠ 0 := mul_ne_zero hk.ne' hr0
      dsimp [f]
      rw [Real.sinc_of_ne_zero hkr]
      field_simp
      <;> ring
    calc
      (∫ r in (0 : ℝ)..A, r * f r) =
          ∫ r in (0 : ℝ)..A, (k / Real.pi ^ 2) * (Real.sin (k * r) ^ 2 / (k * r)) := by
            apply intervalIntegral.integral_congr_Ioo_of_le (le_of_lt hA)
            exact hpoint
      _ = (k / Real.pi ^ 2) *
          (∫ r in (0 : ℝ)..A, Real.sin (k * r) ^ 2 / (k * r)) := by
            rw [intervalIntegral.integral_const_mul]
      _ = (1 / Real.pi ^ 2) * (∫ z in (0 : ℝ)..k * A, Real.sin z ^ 2 / z) := by
            rw [intervalIntegral.integral_comp_mul_left (f := fun z : ℝ => Real.sin z ^ 2 / z) hk.ne']
            simp only [smul_eq_mul] <;> field_simp <;> ring
  have hRnonneg : 0 ≤ R := by
    apply intervalIntegral.integral_nonneg (by linarith [hA])
    intro r hr
    have hfac : 0 ≤ 2 * A - r := sub_nonneg.mpr hr.2
    have hfnonneg : 0 ≤ f r := by
      dsimp [f]
      positivity
    exact mul_nonneg hfac hfnonneg
  have hRbound : R ≤ 1 / (2 * Real.pi ^ 2) := by
    have hupper : ∀ r ∈ Set.Icc A (2 * A),
        (2 * A - r) * f r ≤ (2 * A - r) / (Real.pi ^ 2 * A ^ 2) := by
      intro r hr
      have hrlo : A ≤ r := hr.1
      have hrpos : 0 < r := lt_of_lt_of_le hA hrlo
      have hkr : k * r ≠ 0 := mul_ne_zero hk.ne' hrpos.ne'
      have hsinc : Real.sinc (k * r) = Real.sin (k * r) / (k * r) :=
        Real.sinc_of_ne_zero hkr
      have hfsq : f r = Real.sin (k * r) ^ 2 / (Real.pi ^ 2 * r ^ 2) := by
        dsimp [f]
        rw [hsinc]
        field_simp
        <;> ring
      have hsin : Real.sin (k * r) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hden : 0 < Real.pi ^ 2 * r ^ 2 := by positivity
      have hflow : f r ≤ 1 / (Real.pi ^ 2 * r ^ 2) := by
        rw [hfsq]
        exact (div_le_div_of_nonneg_right hsin (le_of_lt hden))
      have hA2 : A ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (r - A)]
      have hdenmono : Real.pi ^ 2 * A ^ 2 ≤ Real.pi ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_left hA2 (sq_nonneg Real.pi)
      have hbound : 1 / (Real.pi ^ 2 * r ^ 2) ≤ 1 / (Real.pi ^ 2 * A ^ 2) := by
        exact one_div_le_one_div_of_le (by positivity) hdenmono
      have hfac : 0 ≤ 2 * A - r := sub_nonneg.mpr hr.2
      calc
        (2 * A - r) * f r ≤ (2 * A - r) * (1 / (Real.pi ^ 2 * A ^ 2)) :=
          mul_le_mul_of_nonneg_left (hflow.trans hbound) hfac
        _ = (2 * A - r) / (Real.pi ^ 2 * A ^ 2) := by ring
    have hweightCont : ContinuousOn (fun r : ℝ => 2 * A - r) (Set.Icc A (2 * A)) :=
      continuousOn_const.sub continuousOn_id
    have hfi : IntervalIntegrable (fun r : ℝ => (2 * A - r) * f r)
        MeasureTheory.volume A (2 * A) := by
      exact (hweightCont.mul hf.continuousOn).intervalIntegrable_of_Icc (by linarith [hA])
    have hgcont : ContinuousOn (fun r : ℝ => (2 * A - r) / (Real.pi ^ 2 * A ^ 2))
        (Set.Icc A (2 * A)) := hweightCont.div_const _
    have hgi : IntervalIntegrable (fun r : ℝ => (2 * A - r) / (Real.pi ^ 2 * A ^ 2))
        MeasureTheory.volume A (2 * A) := hgcont.intervalIntegrable_of_Icc (by linarith [hA])
    have hmono : R ≤ ∫ r in A..(2 * A), (2 * A - r) / (Real.pi ^ 2 * A ^ 2) := by
      dsimp [R]
      exact intervalIntegral.integral_mono_on (by linarith [hA]) hfi hgi hupper
    have hlin :
        (∫ r in A..(2 * A), (2 * A - r) / (Real.pi ^ 2 * A ^ 2)) = 1 / (2 * Real.pi ^ 2) := by
      have hfun : (fun r : ℝ => (2 * A - r) / (Real.pi ^ 2 * A ^ 2)) =
          fun r => (2 * A) / (Real.pi ^ 2 * A ^ 2) - (1 / (Real.pi ^ 2 * A ^ 2)) * r := by
        funext r
        ring
      rw [hfun, intervalIntegral.integral_sub]
      · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
        simp only [smul_eq_mul]
        norm_num <;> field_simp [Real.pi_ne_zero, hA.ne'] <;> ring
      · exact intervalIntegrable_const
      · exact (intervalIntegral.intervalIntegrable_id).const_mul _
    linarith [hmono, hlin]
  have hRbound' : R ≤ 1 / Real.pi ^ 2 := by
    calc
      R ≤ 1 / (2 * Real.pi ^ 2) := hRbound
      _ = (1 / Real.pi ^ 2) / 2 := by ring
      _ ≤ 1 / Real.pi ^ 2 := div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨R, hRnonneg, hRbound', ?_⟩
  calc
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc k) 0 A 0 A =
        (1 / Real.pi ^ 2) * (∫ z in (0 : ℝ)..k * A, Real.sin z ^ 2 / z) + R := by
          calc
            _ = ∫ t in (0 : ℝ)..A, ∫ s in (0 : ℝ)..A, f (t + s) := hmass
            _ = (∫ r in (0 : ℝ)..A, r * f r) +
                ∫ r in A..(2 * A), (2 * A - r) * f r := hdecomp
            _ = (1 / Real.pi ^ 2) * (∫ z in (0 : ℝ)..k * A, Real.sin z ^ 2 / z) + R := by
                  rw [hfirst]


end SphereLib.Slepian.Internal.BulkVariance.SincLog.SquareApply
