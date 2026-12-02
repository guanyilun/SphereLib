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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.LegendreNorm`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.LegendreNorm

theorem main : ∀ l : ℕ, (∫ x in (-1 : ℝ)..1, (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval x ^ 2) = 2 / (2 * (l : ℝ) + 1) := by
  intro l
  have affine (f : ℝ → ℝ) :
      (∫ x in (-1 : ℝ)..1, f x) = 2 * ∫ t in (0 : ℝ)..1, f (1 - 2 * t) := by
    have h := (intervalIntegral.mul_integral_comp_sub_mul
      (a := (0 : ℝ)) (b := 1) (f := f) (c := 2) (d := 1)).symm
    norm_num only [mul_zero, sub_zero, mul_one, show (1 : ℝ) - 2 = -1 by norm_num] at h
    exact h
  have legEval (t : ℝ) :
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (1 - 2 * t) =
        Polynomial.aeval t (Polynomial.shiftedLegendre l) := by
    change (SphereLib.Slepian.legendrePoly l).eval (1 - 2 * t) = _
    unfold SphereLib.Slepian.legendrePoly
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have ht : 1 / 2 * (1 - (1 - 2 * t)) = t := by ring
    rw [ht, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rfl
  rw [affine (fun x => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval x ^ 2)]
  simp only [legEval, SphereLib.Legendre.integral_shiftedLegendre_sq]
  ring


end SphereLib.Slepian.Internal.TotalVariance.LegendreNorm
