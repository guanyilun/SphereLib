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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.SquareFormula`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.SquareFormula

theorem main : SphereLib.Slepian.Internal.BulkVariance.Defs.t3squareFormula := by
  intro f a hf ha
  let F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
  have hFd (x : ℝ) : HasDerivAt F (f x) x := by
    dsimp [F]
    exact hf.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hFc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hFd x).continuousAt
  have hinner (t : ℝ) : (∫ s in (0 : ℝ)..a, f (t + s)) = F (t + a) - F t := by
    calc
      (∫ s in (0 : ℝ)..a, f (t + s)) = ∫ x in t..(t + a), f x := by
        simpa using (intervalIntegral.integral_comp_add_left (f := f) (a := (0 : ℝ)) (b := a) t)
      _ = F (t + a) - F t := by
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hFd x) (hf.intervalIntegrable t (t + a))
  have hFshift : Continuous (fun t : ℝ => F (t + a)) := by
    exact hFc.comp (continuous_id.add continuous_const)
  have houter :
      (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, f (t + s)) =
        (∫ t in (0 : ℝ)..a, F (t + a)) - ∫ t in (0 : ℝ)..a, F t := by
    calc
      (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, f (t + s)) =
          ∫ t in (0 : ℝ)..a, (F (t + a) - F t) := by
        congr 1
        funext t
        exact hinner t
      _ = (∫ t in (0 : ℝ)..a, F (t + a)) - ∫ t in (0 : ℝ)..a, F t := by
        exact intervalIntegral.integral_sub (hFshift.intervalIntegrable 0 a)
          (hFc.intervalIntegrable 0 a)
  have hshift :
      (∫ t in (0 : ℝ)..a, F (t + a)) = ∫ r in a..(2 * a), F r := by
    simpa [two_mul] using (intervalIntegral.integral_comp_add_right (f := F) (a := (0 : ℝ)) (b := a) a)
  have hpart1 :
      (∫ r in (0 : ℝ)..a, r * f r) =
        a * F a - ∫ r in (0 : ℝ)..a, F r := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := a)
      (u := fun r : ℝ => r) (u' := fun _ : ℝ => (1 : ℝ))
      (v := F) (v' := f)
      (fun r hr => hasDerivAt_id r) (fun r hr => hFd r)
      intervalIntegrable_const (hf.intervalIntegrable 0 a)
    simpa using h
  have hweight (x : ℝ) : HasDerivAt (fun y : ℝ => 2 * a - y) (-1) x := by
    convert (hasDerivAt_const x (2 * a)).sub (hasDerivAt_id x) using 1
    · funext y
      rfl
    · norm_num
  have hpart2 :
      (∫ r in a..(2 * a), (2 * a - r) * f r) =
        -(a * F a) + ∫ r in a..(2 * a), F r := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := 2 * a)
      (u := fun r : ℝ => 2 * a - r) (u' := fun _ : ℝ => (-1 : ℝ))
      (v := F) (v' := f)
      (fun r hr => hweight r) (fun r hr => hFd r)
      intervalIntegrable_const (hf.intervalIntegrable a (2 * a))
    rw [h]
    have hcoef : 2 * a - a = a := by ring
    rw [sub_self, zero_mul, hcoef]
    simp
  calc
    (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, f (t + s)) =
        (∫ r in a..(2 * a), F r) - ∫ r in (0 : ℝ)..a, F r := by
      rw [houter, hshift]
    _ = (∫ r in (0 : ℝ)..a, r * f r) +
        ∫ r in a..(2 * a), (2 * a - r) * f r := by
      calc
        (∫ r in a..(2 * a), F r) - ∫ r in (0 : ℝ)..a, F r =
            (a * F a - ∫ r in (0 : ℝ)..a, F r) +
              (-(a * F a) + ∫ r in a..(2 * a), F r) := by ring
        _ = (∫ r in (0 : ℝ)..a, r * f r) +
              ∫ r in a..(2 * a), (2 * a - r) * f r := by
          rw [← hpart1, ← hpart2]


end SphereLib.Slepian.Internal.BulkVariance.SquareFormula
