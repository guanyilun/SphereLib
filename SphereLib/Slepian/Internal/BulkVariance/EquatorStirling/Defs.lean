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

/-! Definitions used by the proof of `BulkVariance.EquatorStirling`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs

/-- The model at the equator: the phase integral vanishes and `q'(π/2) = 0`. -/
def esModel : Prop :=
  ∀ l m : ℕ, (m : ℝ) < t3k l →
    t3v l m (Real.pi / 2) =
        Real.sqrt (2 / Real.pi) / Real.sqrt (t3q l m (Real.pi / 2)) * Real.cos (((l : ℝ) - m) * Real.pi / 2) ∧
    deriv (t3v l m) (Real.pi / 2) =
        -(Real.sqrt (2 / Real.pi) * t3k l * Real.sqrt (t3q l m (Real.pi / 2)) * Real.sin (((l : ℝ) - m) * Real.pi / 2))

/-- Even `l - m`: the exact equator value matches the model amplitude to `O(1/k)` (Stirling). -/
def esEven : Prop :=
  t3binomRate → ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ C > 0, ∀ l m : ℕ, m ≤ l → Even (l - m) → (m : ℝ) ≤ ρ * t3k l →
    |Real.sqrt (t3k l * t3binom ((l + m) / 2) * t3binom ((l - m) / 2)) -
      Real.sqrt (2 / Real.pi) / Real.sqrt (t3q l m (Real.pi / 2))| ≤ C / t3k l

/-- Odd `l - m`: the exact equator derivative matches the model's to `O(1)` (Stirling). -/
def esOdd : Prop :=
  t3binomRate → ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ C > 0, ∀ l m : ℕ, m < l → ¬ Even (l - m) → (m : ℝ) ≤ ρ * t3k l →
    |Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
        Real.sqrt (t3k (l - 1) * t3binom ((l - 1 + m) / 2) * t3binom ((l - 1 - m) / 2)) -
      Real.sqrt (2 / Real.pi) * t3k l * Real.sqrt (t3q l m (Real.pi / 2))| ≤ C


end SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs
