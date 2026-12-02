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
import SphereLib.Slepian.Internal.CapGram.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.CapGram.Defs

/-! The proof of `CapGram.SquareEval`. -/

namespace SphereLib.Slepian.Internal.CapGram.SquareEval

theorem main (l m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    SphereLib.Slepian.assocLegendreN l m x ^ 2 =
      ((2 * (l : ℝ) + 1) / 2) * (SphereLib.Slepian.Internal.CapGram.Defs.t1Square l m).eval x := by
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
    SphereLib.Slepian.Internal.CapGram.Defs.t1Square
    SphereLib.Slepian.Internal.CapGram.Defs.t1Weight
    SphereLib.Slepian.Internal.CapGram.Defs.t1Jet
    SphereLib.Slepian.Internal.CapGram.Defs.t1Ratio
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, mul_pow]
  rw [Real.sq_sqrt hnorm, hpower] <;> ring


end SphereLib.Slepian.Internal.CapGram.SquareEval
