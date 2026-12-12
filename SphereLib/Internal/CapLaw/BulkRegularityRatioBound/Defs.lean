import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! definitions of blueprint H3CR -/

namespace SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs

/-- `q(t) = √(1 - (c / sin t)²)` with `c = m / k`. -/
noncomputable def crQ (c t : ℝ) : ℝ := Real.sqrt (1 - (c / Real.sin t) ^ 2)

/-- `q'(t) = c² cos t / (sin³ t · q)`. -/
noncomputable def crQ1 (c t : ℝ) : ℝ := c ^ 2 * Real.cos t / (Real.sin t ^ 3 * crQ c t)

/-- `q''(t)`, the derivative of `crQ1`. -/
noncomputable def crQ2 (c t : ℝ) : ℝ :=
  c ^ 2 * (-Real.sin t ^ 4 * crQ c t - Real.cos t * (3 * Real.sin t ^ 2 * Real.cos t * crQ c t + Real.sin t ^ 3 * crQ1 c t)) /
    (Real.sin t ^ 6 * crQ c t ^ 2)

/-- In the bulk, on the collar: the ratio is at most `ρ = (1-δ)/(1-δ/2)`, `m/k ≤ 1`, and `sin t` is bounded below. -/
def crRatio : Prop :=
  ∀ (Θ δ d : ℝ) (L m l : ℕ) (t : ℝ), 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 → t3good Θ δ d → t3bulk Θ δ L m →
    (l = L ∨ l = L + 1) → t ∈ t3J Θ d →
      (1 - δ / 2) * Real.sin Θ ≤ Real.sin t ∧ 0 ≤ (m : ℝ) / t3k l ∧ (m : ℝ) / t3k l ≤ 1 ∧
        (m : ℝ) / t3k l / Real.sin t ≤ (1 - δ) / (1 - δ / 2)

/-- The derivatives of `q` and `q'` where `sin t > 0` and the radicand is positive. -/
def crDerivs : Prop :=
  ∀ c t : ℝ, 0 < Real.sin t → (c / Real.sin t) ^ 2 < 1 →
    HasDerivAt (crQ c) (crQ1 c t) t ∧ HasDerivAt (crQ1 c) (crQ2 c t) t

/-- Explicit bounds depending only on a lower bound for `sin t` and on the ratio bound `ρ < 1`. -/
def crBounds : Prop :=
  ∀ s₀ ρ : ℝ, 0 < s₀ → 0 ≤ ρ → ρ < 1 → ∃ B > 0, ∀ c t : ℝ, 0 ≤ c → c ≤ 1 → s₀ ≤ Real.sin t → c / Real.sin t ≤ ρ →
    1 / B ≤ crQ c t ∧ crQ c t ≤ B ∧ |crQ1 c t| ≤ B ∧ |crQ2 c t| ≤ B ∧ |t3r t| ≤ B

/-- `q` is `C²` where `sin t > 0` and the radicand is positive. -/
def crSmooth : Prop :=
  ∀ c t : ℝ, 0 < Real.sin t → (c / Real.sin t) ^ 2 < 1 → ContDiffAt ℝ 2 (crQ c) t


end SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
