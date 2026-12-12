import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.ExponentialSumIntegralDifference.HalfShiftedExponentialSumIdentity

/-! node ECDIFF assembled -/

namespace SphereLib.Internal.Interval.ExponentialSumIntegralDifference

theorem whole : ∀ (R : ℕ) (t : ℝ), t ≠ 0 → |t| < 1 →
  (∑ u ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * t : ℝ))) -
    (∫ s in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ))) =
  (Complex.exp (2 * Real.pi * Complex.I * ((R * t : ℝ) : ℂ)) - 1) / (2 * Complex.I) *
    ((1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t) : ℝ) : ℂ) := SphereLib.Internal.Interval.ExponentialSumIntegralDifference.HalfShiftedExponentialSumIdentity.main

theorem main : ∀ (R : ℕ) (t : ℝ), t ≠ 0 → |t| < 1 →
  (∑ u ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * t : ℝ))) -
    (∫ s in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ))) =
  (Complex.exp (2 * Real.pi * Complex.I * ((R * t : ℝ) : ℂ)) - 1) / (2 * Complex.I) *
    ((1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t) : ℝ) : ℂ) := whole


end SphereLib.Internal.Interval.ExponentialSumIntegralDifference
