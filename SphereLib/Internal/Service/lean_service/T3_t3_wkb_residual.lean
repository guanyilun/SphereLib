import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3WR
open SphereLib.Internal.Service.lean_service.T3Defs

/-! leaf T3_t3_wkb_residual of blueprint T3 -/

namespace SphereLib.Internal.Service.lean_service.T3_t3_wkb_residual

theorem main : ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B
  := SphereLib.Internal.Service.lean_service.H3WR.main


end SphereLib.Internal.Service.lean_service.T3_t3_wkb_residual
