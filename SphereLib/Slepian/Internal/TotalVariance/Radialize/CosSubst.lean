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
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! The proof of `TotalVariance.Radialize.CosSubst`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Radialize.CosSubst

theorem main : SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs.radzCosSubst := by
  intro F M hF hM
  -- The image of `[0, π]` under `Real.cos` is `[-1, 1]`.
  have hcos_image : Real.cos '' Set.Icc 0 Real.pi = Set.Icc (-1 : ℝ) 1 := by
    rw [ContinuousOn.image_Icc_of_antitoneOn (f := Real.cos) (a := (0 : ℝ)) (b := Real.pi)
      (show (0 : ℝ) ≤ Real.pi from Real.pi_nonneg) (Real.continuous_cos.continuousOn)
      Real.antitoneOn_cos]
    simp [Real.cos_pi, Real.cos_zero]
  -- Change of variables `u = cos r` on the level of set integrals.
  have hchange : (∫ u in Set.Icc (-1 : ℝ) 1, F u) =
      ∫ r in Set.Icc 0 Real.pi, F (Real.cos r) * Real.sin r := by
    have h1 : (∫ x in Real.cos '' Set.Icc 0 Real.pi, F x) =
        ∫ x in Set.Icc 0 Real.pi, |-Real.sin x| * F (Real.cos x) := by
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Set.Icc 0 Real.pi) (f := Real.cos) (f' := fun r => -Real.sin r) (g := F)
        measurableSet_Icc (fun r _ => (Real.hasDerivAt_cos r).hasDerivWithinAt) Real.injOn_cos
      simpa [smul_eq_mul] using h
    have h2 : Set.EqOn (fun x : ℝ => |-Real.sin x| * F (Real.cos x))
        (fun x : ℝ => F (Real.cos x) * Real.sin x) (Set.Icc 0 Real.pi) := by
      intro r hr
      show |-Real.sin r| * F (Real.cos r) = F (Real.cos r) * Real.sin r
      have hs : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc hr
      rw [abs_neg, abs_of_nonneg hs, mul_comm]
    rw [hcos_image] at h1
    rw [h1]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc h2
  -- Interval integrals agree with set integrals on closed intervals.
  have hL : (∫ u in (-1 : ℝ)..1, F u) = ∫ u in Set.Icc (-1 : ℝ) 1, F u := by
    rw [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact (MeasureTheory.integral_Icc_eq_integral_Ioc
      (x := (-1 : ℝ)) (y := 1) (f := F) (μ := MeasureTheory.volume)).symm
  have hR : (∫ r in (0 : ℝ)..Real.pi, F (Real.cos r) * Real.sin r)
      = ∫ r in Set.Icc 0 Real.pi, F (Real.cos r) * Real.sin r := by
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ Real.pi from Real.pi_nonneg)]
    exact (MeasureTheory.integral_Icc_eq_integral_Ioc
      (x := (0 : ℝ)) (y := Real.pi)
      (f := fun r => F (Real.cos r) * Real.sin r) (μ := MeasureTheory.volume)).symm
  rw [hL, hR]
  exact hchange


end SphereLib.Slepian.Internal.TotalVariance.Radialize.CosSubst
