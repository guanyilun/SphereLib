import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! leaf T3_t3_collar_regularity of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.BulkVarianceLaw.CollarRegularityBound

theorem main : ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B
  := SphereLib.Internal.CapLaw.BulkRegularityRatioBound.main


end SphereLib.Internal.CapLaw.BulkVarianceLaw.CollarRegularityBound
