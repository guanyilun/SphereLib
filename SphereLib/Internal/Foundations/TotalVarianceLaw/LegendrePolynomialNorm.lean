import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs

/-! leaf T2_t2_legendre_norm of blueprint T2 -/

namespace SphereLib.Internal.Foundations.TotalVarianceLaw.LegendrePolynomialNorm

theorem main : ∀ l : ℕ, (∫ x in (-1 : ℝ)..1, (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l).eval x ^ 2) = 2 / (2 * (l : ℝ) + 1) := by
  intro l
  have affine (f : ℝ → ℝ) :
      (∫ x in (-1 : ℝ)..1, f x) = 2 * ∫ t in (0 : ℝ)..1, f (1 - 2 * t) := by
    have h := (intervalIntegral.mul_integral_comp_sub_mul
      (a := (0 : ℝ)) (b := 1) (f := f) (c := 2) (d := 1)).symm
    norm_num only [mul_zero, sub_zero, mul_one, show (1 : ℝ) - 2 = -1 by norm_num] at h
    exact h
  have legEval (t : ℝ) :
      (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l).eval (1 - 2 * t) =
        Polynomial.aeval t (Polynomial.shiftedLegendre l) := by
    change (SphereLib.Slepian.legendrePoly l).eval (1 - 2 * t) = _
    unfold SphereLib.Slepian.legendrePoly
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have ht : 1 / 2 * (1 - (1 - 2 * t)) = t := by ring
    rw [ht, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rfl
  rw [affine (fun x => (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l).eval x ^ 2)]
  simp only [legEval, SphereLib.Legendre.integral_shiftedLegendre_sq]
  ring


end SphereLib.Internal.Foundations.TotalVarianceLaw.LegendrePolynomialNorm
