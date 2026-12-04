import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3CRDefs
import SphereLib.Internal.Service.lean_service.H3APDefs
import SphereLib.Internal.Service.lean_service.H3AP_ap_ratio
import SphereLib.Internal.Service.lean_service.H3AP_ap_coeff
import SphereLib.Internal.Service.lean_service.H3AP_ap_q_gap
import SphereLib.Internal.Service.lean_service.H3AP_ap_pointwise
import SphereLib.Internal.Service.lean_service.H3AP_ap_primitive
import SphereLib.Internal.Service.lean_service.H3AP_ap_assemble
open SphereLib.Internal.Service.lean_service.T3Defs
open SphereLib.Internal.Service.lean_service.H3CRDefs
open SphereLib.Internal.Service.lean_service.H3APDefs

/-! node H3AP assembled -/

namespace SphereLib.Internal.Service.lean_service.H3AP

theorem ap_ratio : crRatio := SphereLib.Internal.Service.lean_service.H3AP_ap_ratio.main

theorem ap_coeff : apCoeff := SphereLib.Internal.Service.lean_service.H3AP_ap_coeff.main

theorem ap_q_gap : apQGap := SphereLib.Internal.Service.lean_service.H3AP_ap_q_gap.main

theorem ap_pointwise : apPointwise := SphereLib.Internal.Service.lean_service.H3AP_ap_pointwise.main

theorem ap_primitive : apPrimitive := SphereLib.Internal.Service.lean_service.H3AP_ap_primitive.main

theorem ap_assemble : crRatio → apCoeff → apQGap → apPointwise → apPrimitive →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B := SphereLib.Internal.Service.lean_service.H3AP_ap_assemble.main

theorem main :
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B :=
  ap_assemble ap_ratio ap_coeff ap_q_gap ap_pointwise ap_primitive


end SphereLib.Internal.Service.lean_service.H3AP
