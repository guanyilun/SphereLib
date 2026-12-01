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
import SphereLib.Internal.lean_service.P052_whole

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! node P052 assembled -/

namespace SphereLib.Internal.lean_service.P052

theorem whole : ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi →
  Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
      ((l.factorial * l.factorial : ℕ) : ℝ))) *
    ((Polynomial.C (Real.cos (β / 2)) * Polynomial.X + Polynomial.C (Real.sin (β / 2))) ^ l *
      (Polynomial.C (-Real.sin (β / 2)) * Polynomial.X + Polynomial.C (Real.cos (β / 2))) ^ l).coeff (l + m) =
  (-1 : ℝ) ^ m *
    Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) *
    (1 - Real.cos β ^ 2) ^ ((m : ℝ) / 2) *
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β) := SphereLib.Internal.lean_service.P052_whole.main

theorem main : ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi →
  Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
      ((l.factorial * l.factorial : ℕ) : ℝ))) *
    ((Polynomial.C (Real.cos (β / 2)) * Polynomial.X + Polynomial.C (Real.sin (β / 2))) ^ l *
      (Polynomial.C (-Real.sin (β / 2)) * Polynomial.X + Polynomial.C (Real.cos (β / 2))) ^ l).coeff (l + m) =
  (-1 : ℝ) ^ m *
    Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) *
    (1 - Real.cos β ^ 2) ^ ((m : ℝ) / 2) *
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β) := whole


end SphereLib.Internal.lean_service.P052
