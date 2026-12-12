import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
import SphereLib.Internal.CapLaw.BulkPhaseGapBound.Defs
import SphereLib.Internal.CapLaw.BulkPhaseGapBound.RegularityRatioIdentity
import SphereLib.Internal.CapLaw.BulkPhaseGapBound.PhaseCoefficientBound
import SphereLib.Internal.CapLaw.BulkPhaseGapBound.ModelRatioGap
import SphereLib.Internal.CapLaw.BulkPhaseGapBound.PointwisePhaseGap
import SphereLib.Internal.CapLaw.BulkPhaseGapBound.IntegratedPhaseGap
import SphereLib.Internal.CapLaw.BulkPhaseGapBound.BulkGapConclusion
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
open SphereLib.Internal.CapLaw.BulkPhaseGapBound.Defs

/-! node H3AP assembled -/

namespace SphereLib.Internal.CapLaw.BulkPhaseGapBound

theorem ap_ratio : crRatio := SphereLib.Internal.CapLaw.BulkPhaseGapBound.RegularityRatioIdentity.main

theorem ap_coeff : apCoeff := SphereLib.Internal.CapLaw.BulkPhaseGapBound.PhaseCoefficientBound.main

theorem ap_q_gap : apQGap := SphereLib.Internal.CapLaw.BulkPhaseGapBound.ModelRatioGap.main

theorem ap_pointwise : apPointwise := SphereLib.Internal.CapLaw.BulkPhaseGapBound.PointwisePhaseGap.main

theorem ap_primitive : apPrimitive := SphereLib.Internal.CapLaw.BulkPhaseGapBound.IntegratedPhaseGap.main

theorem ap_assemble : crRatio → apCoeff → apQGap → apPointwise → apPrimitive →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B := SphereLib.Internal.CapLaw.BulkPhaseGapBound.BulkGapConclusion.main

theorem main :
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B :=
  ap_assemble ap_ratio ap_coeff ap_q_gap ap_pointwise ap_primitive


end SphereLib.Internal.CapLaw.BulkPhaseGapBound
