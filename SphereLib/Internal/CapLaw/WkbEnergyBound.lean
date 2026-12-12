import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.WkbEnergyBound.Defs
import SphereLib.Internal.CapLaw.WkbEnergyBound.WkbDomainControl
import SphereLib.Internal.CapLaw.WkbEnergyBound.EnergyDerivativeIdentity
import SphereLib.Internal.CapLaw.WkbEnergyBound.EnergyGronwallBound
import SphereLib.Internal.CapLaw.WkbEnergyBound.WkbInitialCondition
import SphereLib.Internal.CapLaw.WkbEnergyBound.WkbEnergyConclusion
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.WkbEnergyBound.Defs

/-! node H3WE assembled -/

namespace SphereLib.Internal.CapLaw.WkbEnergyBound

theorem we_domain : weDomain := SphereLib.Internal.CapLaw.WkbEnergyBound.WkbDomainControl.main

theorem we_energy_deriv : weEnergyDeriv := SphereLib.Internal.CapLaw.WkbEnergyBound.EnergyDerivativeIdentity.main

theorem we_gronwall : weGronwall := SphereLib.Internal.CapLaw.WkbEnergyBound.EnergyGronwallBound.main

theorem we_initial : weInitial := SphereLib.Internal.CapLaw.WkbEnergyBound.WkbInitialCondition.main

theorem we_assemble : weDomain → weEnergyDeriv → weGronwall → weInitial →
    t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B := SphereLib.Internal.CapLaw.WkbEnergyBound.WkbEnergyConclusion.main

theorem main :
    t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B :=
  we_assemble we_domain we_energy_deriv we_gronwall we_initial


end SphereLib.Internal.CapLaw.WkbEnergyBound
