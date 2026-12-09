import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapLaw.T3Defs
import SphereLib.Internal.CapLaw.H3SL
open SphereLib.Internal.CapLaw.T3Defs

/-! leaf T3_t3_sinc_log of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.T3_t3_sinc_log

theorem main : t3squareFormula → ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ →
    ∃ B > 0, ∀ L : ℕ, 1 ≤ L → ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc a₀ a₁,
      |t3mass (t3sinc (t3k L)) 0 a 0 b - t3c * Real.log (L : ℝ)| ≤ B
  := SphereLib.Internal.CapLaw.H3SL.main


end SphereLib.Internal.CapLaw.T3_t3_sinc_log
