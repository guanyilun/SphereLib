import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapLaw.T3Defs
import SphereLib.Internal.CapLaw.H3WE
open SphereLib.Internal.CapLaw.T3Defs

/-! leaf T3_t3_wkb_energy of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.T3_t3_wkb_energy

theorem main : t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B
  := SphereLib.Internal.CapLaw.H3WE.main


end SphereLib.Internal.CapLaw.T3_t3_wkb_energy
