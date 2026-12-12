import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
import SphereLib.Internal.CapLaw.WkbShellBound.Defs
import SphereLib.Internal.CapLaw.WkbShellBound.RegularityRatioIdentity
import SphereLib.Internal.CapLaw.WkbShellBound.WkbDenominatorLowerBound
import SphereLib.Internal.CapLaw.WkbShellBound.WkbNumeratorFormula
import SphereLib.Internal.CapLaw.WkbShellBound.AdjacentModeEstimate
import SphereLib.Internal.CapLaw.WkbShellBound.TrigonometricModeIdentity
import SphereLib.Internal.CapLaw.WkbShellBound.PhaseGapLipschitzBound
import SphereLib.Internal.CapLaw.WkbShellBound.SineOfGapBound
import SphereLib.Internal.CapLaw.WkbShellBound.WkbNumeratorBound
import SphereLib.Internal.CapLaw.WkbShellBound.WkbModelComparison
import SphereLib.Internal.CapLaw.WkbShellBound.WkbShellConclusion
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
open SphereLib.Internal.CapLaw.WkbShellBound.Defs

/-! node H3KS assembled -/

namespace SphereLib.Internal.CapLaw.WkbShellBound

theorem ks_ratio : crRatio := SphereLib.Internal.CapLaw.WkbShellBound.RegularityRatioIdentity.main

theorem ks_denominator : ksDenominator := SphereLib.Internal.CapLaw.WkbShellBound.WkbDenominatorLowerBound.main

theorem ks_wkb_numerator : ksWkbNumerator := SphereLib.Internal.CapLaw.WkbShellBound.WkbNumeratorFormula.main

theorem ks_adjacent : ksAdjacent := SphereLib.Internal.CapLaw.WkbShellBound.AdjacentModeEstimate.main

theorem ks_trig : ksTrig := SphereLib.Internal.CapLaw.WkbShellBound.TrigonometricModeIdentity.main

theorem ks_gap_lipschitz : ksGapLipschitz := SphereLib.Internal.CapLaw.WkbShellBound.PhaseGapLipschitzBound.main

theorem ks_sin_gap : ksSinGap := SphereLib.Internal.CapLaw.WkbShellBound.SineOfGapBound.main

theorem ks_numerator : crRatio → ksWkbNumerator → ksAdjacent → ksTrig → ksGapLipschitz → ksSinGap →
    ksNumBound := SphereLib.Internal.CapLaw.WkbShellBound.WkbNumeratorBound.main

theorem ks_model_compare : ksModelCompare := SphereLib.Internal.CapLaw.WkbShellBound.WkbModelComparison.main

theorem ks_assemble : crRatio → ksDenominator → ksNumBound → ksModelCompare →
    t3cd → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3wkb Θ δ d B) →
    (∃ B > 0, t3gapBulk Θ δ d B) → ∃ B > 0, t3shell Θ δ d B := SphereLib.Internal.CapLaw.WkbShellBound.WkbShellConclusion.main

theorem main :
    t3cd → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3wkb Θ δ d B) →
    (∃ B > 0, t3gapBulk Θ δ d B) → ∃ B > 0, t3shell Θ δ d B :=
  ks_assemble ks_ratio ks_denominator
    (ks_numerator ks_ratio ks_wkb_numerator ks_adjacent ks_trig ks_gap_lipschitz ks_sin_gap)
    ks_model_compare


end SphereLib.Internal.CapLaw.WkbShellBound
