import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3CRDefs
import SphereLib.Internal.Service.lean_service.H3CR_cr_ratio
import SphereLib.Internal.Service.lean_service.H3CR_cr_derivs
import SphereLib.Internal.Service.lean_service.H3CR_cr_bounds
import SphereLib.Internal.Service.lean_service.H3CR_cr_smooth
import SphereLib.Internal.Service.lean_service.H3CR_cr_assemble
open SphereLib.Internal.Service.lean_service.T3Defs
open SphereLib.Internal.Service.lean_service.H3CRDefs

/-! node H3CR assembled -/

namespace SphereLib.Internal.Service.lean_service.H3CR

theorem cr_ratio : crRatio := SphereLib.Internal.Service.lean_service.H3CR_cr_ratio.main

theorem cr_derivs : crDerivs := SphereLib.Internal.Service.lean_service.H3CR_cr_derivs.main

theorem cr_bounds : crBounds := SphereLib.Internal.Service.lean_service.H3CR_cr_bounds.main

theorem cr_smooth : crSmooth := SphereLib.Internal.Service.lean_service.H3CR_cr_smooth.main

theorem cr_assemble : crRatio → crDerivs → crBounds → crSmooth →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B := SphereLib.Internal.Service.lean_service.H3CR_cr_assemble.main

theorem main :
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B :=
  cr_assemble cr_ratio cr_derivs cr_bounds cr_smooth


end SphereLib.Internal.Service.lean_service.H3CR
