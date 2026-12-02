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
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs

/-! Definitions used by the proof of `BulkVariance.AdjacentPhase`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs

/-- The recursion coefficient is half the equatorial `q`, up to `O(1/k)`. -/
def apCoeff : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ C > 0, ∀ L m : ℕ, (m : ℝ) ≤ ρ * t3k L →
    |t3a L m - Real.sqrt (1 - ((m : ℝ) / t3k L) ^ 2) / 2| ≤ C / t3k L

/-- Adjacent degrees have `q` within `O(1/k)`. -/
def apQGap : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ C > 0, ∀ (L m : ℕ) (t : ℝ), 0 < Real.sin t →
    (m : ℝ) / t3k L / Real.sin t ≤ ρ → |t3q (L + 1) m t - t3q L m t| ≤ C / t3k L

/-- Taylor in `κ` for `κ q_κ = √(κ² - ν²)`: one step from `k` to `k + 1` is `1/q_k` up to `O(1/k)`. -/
def apPointwise : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ C > 0, ∀ k ν : ℝ, 1 / 2 ≤ k → 0 ≤ ν → ν ≤ ρ * k →
    |Real.sqrt ((k + 1) ^ 2 - ν ^ 2) - Real.sqrt (k ^ 2 - ν ^ 2) - k / Real.sqrt (k ^ 2 - ν ^ 2)| ≤ C / k

/-- The primitive of `1/q`: `∫_{π/2}^t dz / √(1 - (μ/sin z)²) = arccos(cos t / √(1-μ²)) - π/2`. -/
def apPrimitive : Prop :=
  ∀ μ t : ℝ, 0 ≤ μ → μ < 1 → (∀ z ∈ Set.uIcc (Real.pi / 2) t, μ < Real.sin z) →
    (∫ z in Real.pi / 2..t, 1 / Real.sqrt (1 - (μ / Real.sin z) ^ 2)) =
      Real.arccos (Real.cos t / Real.sqrt (1 - μ ^ 2)) - Real.pi / 2


end SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs
