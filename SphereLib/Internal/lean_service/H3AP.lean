import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Internal.lean_service.T3Defs
import SphereLib.Internal.lean_service.H3CRDefs
import SphereLib.Internal.lean_service.H3APDefs
import SphereLib.Internal.lean_service.H3AP_ap_ratio
import SphereLib.Internal.lean_service.H3AP_ap_coeff
import SphereLib.Internal.lean_service.H3AP_ap_q_gap
import SphereLib.Internal.lean_service.H3AP_ap_pointwise
import SphereLib.Internal.lean_service.H3AP_ap_primitive
import SphereLib.Internal.lean_service.H3AP_ap_assemble

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3CRDefs
open SphereLib.Internal.lean_service.H3APDefs

/-! node H3AP assembled -/

namespace SphereLib.Internal.lean_service.H3AP

theorem ap_ratio : crRatio := SphereLib.Internal.lean_service.H3AP_ap_ratio.main

theorem ap_coeff : apCoeff := SphereLib.Internal.lean_service.H3AP_ap_coeff.main

theorem ap_q_gap : apQGap := SphereLib.Internal.lean_service.H3AP_ap_q_gap.main

theorem ap_pointwise : apPointwise := SphereLib.Internal.lean_service.H3AP_ap_pointwise.main

theorem ap_primitive : apPrimitive := SphereLib.Internal.lean_service.H3AP_ap_primitive.main

theorem ap_assemble : crRatio → apCoeff → apQGap → apPointwise → apPrimitive →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B := SphereLib.Internal.lean_service.H3AP_ap_assemble.main

theorem main :
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B :=
  ap_assemble ap_ratio ap_coeff ap_q_gap ap_pointwise ap_primitive


end SphereLib.Internal.lean_service.H3AP
