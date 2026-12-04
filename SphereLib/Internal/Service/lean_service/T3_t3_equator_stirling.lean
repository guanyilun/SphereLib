import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3ES
open SphereLib.Internal.Service.lean_service.T3Defs

/-! leaf T3_t3_equator_stirling of blueprint T3 -/

namespace SphereLib.Internal.Service.lean_service.T3_t3_equator_stirling

theorem main : t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B
  := SphereLib.Internal.Service.lean_service.H3ES.main


end SphereLib.Internal.Service.lean_service.T3_t3_equator_stirling
