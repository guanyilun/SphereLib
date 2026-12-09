import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapLaw.T3Defs
import SphereLib.Internal.CapLaw.H3ES
open SphereLib.Internal.CapLaw.T3Defs

/-! leaf T3_t3_equator_stirling of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.T3_t3_equator_stirling

theorem main : t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B
  := SphereLib.Internal.CapLaw.H3ES.main


end SphereLib.Internal.CapLaw.T3_t3_equator_stirling
