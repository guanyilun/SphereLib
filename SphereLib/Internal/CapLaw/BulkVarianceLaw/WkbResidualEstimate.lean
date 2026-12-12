import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.WkbResidualBound
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! leaf T3_t3_wkb_residual of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.BulkVarianceLaw.WkbResidualEstimate

theorem main : ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B
  := SphereLib.Internal.CapLaw.WkbResidualBound.main


end SphereLib.Internal.CapLaw.BulkVarianceLaw.WkbResidualEstimate
