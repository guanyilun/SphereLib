import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.WignerLegendreRecurrence
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! leaf T3_t3_three_term of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.BulkVarianceLaw.AssociatedLegendreThreeTermRecurrence

theorem main : t3ortho → t3rec
  := SphereLib.Internal.CapLaw.WignerLegendreRecurrence.main


end SphereLib.Internal.CapLaw.BulkVarianceLaw.AssociatedLegendreThreeTermRecurrence
