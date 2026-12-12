import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.CapTraceFormula.Defs
open SphereLib.Internal.CapLaw.CapTraceFormula.Defs

/-! leaf T1_t1_square_eval of blueprint T1 -/

namespace SphereLib.Internal.CapLaw.CapTraceFormula.LegendreSquarePolynomialIdentity

theorem main (l m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    SphereLib.Slepian.assocLegendreN l m x ^ 2 =
      ((2 * (l : ℝ) + 1) / 2) * (SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Square l m).eval x := by
  have hw : 0 ≤ 1 - x ^ 2 := by
    rcases hx with ⟨hlo, hhi⟩
    nlinarith
  have hnorm : 0 ≤ (2 * (l : ℝ) + 1) / 2 *
      ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) := by
    positivity
  have hpower : ((1 - x ^ 2) ^ ((m : ℝ) / 2)) ^ 2 = (1 - x ^ 2) ^ m := by
    calc
      ((1 - x ^ 2) ^ ((m : ℝ) / 2)) ^ 2 =
          ((1 - x ^ 2) ^ ((m : ℝ) / 2)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = (1 - x ^ 2) ^ (((m : ℝ) / 2) * 2) := (Real.rpow_mul hw _ _).symm
      _ = (1 - x ^ 2) ^ (m : ℝ) := by
        congr 1
        ring
      _ = (1 - x ^ 2) ^ m := Real.rpow_natCast _ _
  unfold SphereLib.Slepian.assocLegendreN
    SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Square
    SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Weight
    SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Jet
    SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Ratio
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, mul_pow]
  rw [Real.sq_sqrt hnorm, hpower] <;> ring


end SphereLib.Internal.CapLaw.CapTraceFormula.LegendreSquarePolynomialIdentity
