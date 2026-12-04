import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3CR
open SphereLib.Internal.Service.lean_service.T3Defs

/-! leaf T3_t3_collar_regularity of blueprint T3 -/

namespace SphereLib.Internal.Service.lean_service.T3_t3_collar_regularity

theorem main : ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B
  := SphereLib.Internal.Service.lean_service.H3CR.main


end SphereLib.Internal.Service.lean_service.T3_t3_collar_regularity
