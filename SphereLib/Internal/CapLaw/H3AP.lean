import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapLaw.T3Defs
import SphereLib.Internal.CapLaw.H3CRDefs
import SphereLib.Internal.CapLaw.H3APDefs
import SphereLib.Internal.CapLaw.H3AP_ap_ratio
import SphereLib.Internal.CapLaw.H3AP_ap_coeff
import SphereLib.Internal.CapLaw.H3AP_ap_q_gap
import SphereLib.Internal.CapLaw.H3AP_ap_pointwise
import SphereLib.Internal.CapLaw.H3AP_ap_primitive
import SphereLib.Internal.CapLaw.H3AP_ap_assemble
open SphereLib.Internal.CapLaw.T3Defs
open SphereLib.Internal.CapLaw.H3CRDefs
open SphereLib.Internal.CapLaw.H3APDefs

/-! node H3AP assembled -/

namespace SphereLib.Internal.CapLaw.H3AP

theorem ap_ratio : crRatio := SphereLib.Internal.CapLaw.H3AP_ap_ratio.main

theorem ap_coeff : apCoeff := SphereLib.Internal.CapLaw.H3AP_ap_coeff.main

theorem ap_q_gap : apQGap := SphereLib.Internal.CapLaw.H3AP_ap_q_gap.main

theorem ap_pointwise : apPointwise := SphereLib.Internal.CapLaw.H3AP_ap_pointwise.main

theorem ap_primitive : apPrimitive := SphereLib.Internal.CapLaw.H3AP_ap_primitive.main

theorem ap_assemble : crRatio → apCoeff → apQGap → apPointwise → apPrimitive →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B := SphereLib.Internal.CapLaw.H3AP_ap_assemble.main

theorem main :
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B :=
  ap_assemble ap_ratio ap_coeff ap_q_gap ap_pointwise ap_primitive


end SphereLib.Internal.CapLaw.H3AP
