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
import SphereLib.Internal.lean_service.H3KSDefs
import SphereLib.Internal.lean_service.H3KS_ks_ratio
import SphereLib.Internal.lean_service.H3KS_ks_denominator
import SphereLib.Internal.lean_service.H3KS_ks_wkb_numerator
import SphereLib.Internal.lean_service.H3KS_ks_adjacent
import SphereLib.Internal.lean_service.H3KS_ks_trig
import SphereLib.Internal.lean_service.H3KS_ks_gap_lipschitz
import SphereLib.Internal.lean_service.H3KS_ks_sin_gap
import SphereLib.Internal.lean_service.H3KS_ks_numerator
import SphereLib.Internal.lean_service.H3KS_ks_model_compare
import SphereLib.Internal.lean_service.H3KS_ks_assemble

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3CRDefs
open SphereLib.Internal.lean_service.H3KSDefs

/-! node H3KS assembled -/

namespace SphereLib.Internal.lean_service.H3KS

theorem ks_ratio : crRatio := SphereLib.Internal.lean_service.H3KS_ks_ratio.main

theorem ks_denominator : ksDenominator := SphereLib.Internal.lean_service.H3KS_ks_denominator.main

theorem ks_wkb_numerator : ksWkbNumerator := SphereLib.Internal.lean_service.H3KS_ks_wkb_numerator.main

theorem ks_adjacent : ksAdjacent := SphereLib.Internal.lean_service.H3KS_ks_adjacent.main

theorem ks_trig : ksTrig := SphereLib.Internal.lean_service.H3KS_ks_trig.main

theorem ks_gap_lipschitz : ksGapLipschitz := SphereLib.Internal.lean_service.H3KS_ks_gap_lipschitz.main

theorem ks_sin_gap : ksSinGap := SphereLib.Internal.lean_service.H3KS_ks_sin_gap.main

theorem ks_numerator : crRatio → ksWkbNumerator → ksAdjacent → ksTrig → ksGapLipschitz → ksSinGap →
    ksNumBound := SphereLib.Internal.lean_service.H3KS_ks_numerator.main

theorem ks_model_compare : ksModelCompare := SphereLib.Internal.lean_service.H3KS_ks_model_compare.main

theorem ks_assemble : crRatio → ksDenominator → ksNumBound → ksModelCompare →
    t3cd → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3wkb Θ δ d B) →
    (∃ B > 0, t3gapBulk Θ δ d B) → ∃ B > 0, t3shell Θ δ d B := SphereLib.Internal.lean_service.H3KS_ks_assemble.main

theorem main :
    t3cd → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3wkb Θ δ d B) →
    (∃ B > 0, t3gapBulk Θ δ d B) → ∃ B > 0, t3shell Θ δ d B :=
  ks_assemble ks_ratio ks_denominator
    (ks_numerator ks_ratio ks_wkb_numerator ks_adjacent ks_trig ks_gap_lipschitz ks_sin_gap)
    ks_model_compare


end SphereLib.Internal.lean_service.H3KS
