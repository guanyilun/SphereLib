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

/-! Definitions used by the proof of `BulkVariance.CollarError`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs

/-- The dominating profile: `k²` near the diagonal, `1/(s - t)` away from it. -/
noncomputable def cePhi (k t s : ℝ) : ℝ := if s - t < 1 / k then k ^ 2 else 1 / (s - t)

/-- The sinc model is `O(k)`, and `O(1/(s - t))` off the diagonal. -/
def ceModelBounds : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C > 0, ∀ (k : ℝ) (q : ℝ → ℝ) (t s : ℝ), 0 < k → t ≤ s →
    (∀ z ∈ Set.Icc t s, 1 / B ≤ q z ∧ q z ≤ B) → ContinuousOn q (Set.Icc t s) →
      |t3model k q t s| ≤ C * k ∧ (t < s → |t3model k q t s| ≤ C / (s - t))

/-- The profile has bounded mass on the collar square, uniformly in `k`. -/
def ceDominating : Prop :=
  ∀ Θ d : ℝ, 0 < d → ∃ C > 0, ∀ k : ℝ, 1 / 2 ≤ k →
    (∫ t in (Θ - d)..Θ, ∫ s in Θ..(Θ + d), cePhi k t s) ≤ C

/-- Pointwise: `|K² - M²| ≤ 3 B² (1 + φ_k)` from the core, model and shell bounds. -/
def cePointwise : Prop :=
  ∀ B : ℝ, 0 < B → ∀ (k K M t s : ℝ), 1 / 2 ≤ k → t ≤ s → |K| ≤ B * k → |M| ≤ B * k →
    (t < s → |M| ≤ B / (s - t)) → (1 / k ≤ s - t → |K - M| ≤ B) →
      |K ^ 2 - M ^ 2| ≤ 3 * B ^ 2 * (1 + cePhi k t s)


end SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs
