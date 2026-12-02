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
import SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity.Proof

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! `BulkVariance.ThreeTerm.AssocIdentity`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity

theorem whole : ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi →
  Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
      ((l.factorial * l.factorial : ℕ) : ℝ))) *
    ((Polynomial.C (Real.cos (β / 2)) * Polynomial.X + Polynomial.C (Real.sin (β / 2))) ^ l *
      (Polynomial.C (-Real.sin (β / 2)) * Polynomial.X + Polynomial.C (Real.cos (β / 2))) ^ l).coeff (l + m) =
  (-1 : ℝ) ^ m *
    Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) *
    (1 - Real.cos β ^ 2) ^ ((m : ℝ) / 2) *
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β) := SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity.Proof.main

theorem main : ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi →
  Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
      ((l.factorial * l.factorial : ℕ) : ℝ))) *
    ((Polynomial.C (Real.cos (β / 2)) * Polynomial.X + Polynomial.C (Real.sin (β / 2))) ^ l *
      (Polynomial.C (-Real.sin (β / 2)) * Polynomial.X + Polynomial.C (Real.cos (β / 2))) ^ l).coeff (l + m) =
  (-1 : ℝ) ^ m *
    Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) *
    (1 - Real.cos β ^ 2) ^ ((m : ℝ) / 2) *
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β) := whole


end SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity
