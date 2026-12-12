import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.EquatorInitialEstimate
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! leaf T3_t3_equator_stirling of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.BulkVarianceLaw.EquatorialInitialAsymptotic

theorem main : t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B
  := SphereLib.Internal.CapLaw.EquatorInitialEstimate.main


end SphereLib.Internal.CapLaw.BulkVarianceLaw.EquatorialInitialAsymptotic
