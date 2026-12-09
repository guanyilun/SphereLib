import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapLaw.T3Defs
import SphereLib.Internal.CapLaw.H3WR
open SphereLib.Internal.CapLaw.T3Defs

/-! leaf T3_t3_wkb_residual of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.T3_t3_wkb_residual

theorem main : ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B
  := SphereLib.Internal.CapLaw.H3WR.main


end SphereLib.Internal.CapLaw.T3_t3_wkb_residual
