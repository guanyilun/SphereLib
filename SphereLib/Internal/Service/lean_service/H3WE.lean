import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3WEDefs
import SphereLib.Internal.Service.lean_service.H3WE_we_domain
import SphereLib.Internal.Service.lean_service.H3WE_we_energy_deriv
import SphereLib.Internal.Service.lean_service.H3WE_we_gronwall
import SphereLib.Internal.Service.lean_service.H3WE_we_initial
import SphereLib.Internal.Service.lean_service.H3WE_we_assemble
open SphereLib.Internal.Service.lean_service.T3Defs
open SphereLib.Internal.Service.lean_service.H3WEDefs

/-! node H3WE assembled -/

namespace SphereLib.Internal.Service.lean_service.H3WE

theorem we_domain : weDomain := SphereLib.Internal.Service.lean_service.H3WE_we_domain.main

theorem we_energy_deriv : weEnergyDeriv := SphereLib.Internal.Service.lean_service.H3WE_we_energy_deriv.main

theorem we_gronwall : weGronwall := SphereLib.Internal.Service.lean_service.H3WE_we_gronwall.main

theorem we_initial : weInitial := SphereLib.Internal.Service.lean_service.H3WE_we_initial.main

theorem we_assemble : weDomain → weEnergyDeriv → weGronwall → weInitial →
    t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B := SphereLib.Internal.Service.lean_service.H3WE_we_assemble.main

theorem main :
    t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B :=
  we_assemble we_domain we_energy_deriv we_gronwall we_initial


end SphereLib.Internal.Service.lean_service.H3WE
