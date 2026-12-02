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

/-! The proof of `TotalVariance.Cd`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Cd

theorem main
    (h0 : ∀ x : ℝ, (t2P 0).eval x = 1)
    (h1 : ∀ x : ℝ, (t2P 1).eval x = x)
    (hrec : ∀ (l : ℕ) (x : ℝ), ((l : ℝ) + 2) * (t2P (l+2)).eval x =
      (2 * (l : ℝ) + 3) * x * (t2P (l+1)).eval x - ((l : ℝ) + 1) * (t2P l).eval x) :
    ∀ (L : ℕ) (x : ℝ), (1 - x) * (t2Q L).eval x = t2N L * ((t2P L).eval x - (t2P (L+1)).eval x) := by
  intro L x
  have htel : ∀ n : ℕ, (1 - x) * (t2Q n).eval x =
      ((n : ℝ) + 1) * ((t2P n).eval x - (t2P (n+1)).eval x) := by
    intro n
    induction n with
    | zero =>
        simp [t2Q, h0 x, h1 x]
    | succ n ih =>
        have hsum : (t2Q (n+1)).eval x = (t2Q n).eval x +
            (2 * ((n+1 : ℕ) : ℝ) + 1) * (t2P (n+1)).eval x := by
          simp [t2Q, Finset.sum_range_succ]
        rw [hsum, mul_add, ih]
        have hr := hrec n x
        push_cast at hr ⊢
        nlinarith
  simpa [t2N] using htel L


end SphereLib.Slepian.Internal.TotalVariance.Cd
