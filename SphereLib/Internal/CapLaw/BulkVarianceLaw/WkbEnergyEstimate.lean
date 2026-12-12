import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.WkbEnergyBound
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! leaf T3_t3_wkb_energy of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.BulkVarianceLaw.WkbEnergyEstimate

theorem main : t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B
  := SphereLib.Internal.CapLaw.WkbEnergyBound.main


end SphereLib.Internal.CapLaw.BulkVarianceLaw.WkbEnergyEstimate
