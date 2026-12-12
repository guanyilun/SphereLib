import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! definitions of blueprint H3CE -/

namespace SphereLib.Internal.CapLaw.KernelCollarMassComparison.Defs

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


end SphereLib.Internal.CapLaw.KernelCollarMassComparison.Defs
