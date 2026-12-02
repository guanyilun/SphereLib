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
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Ratio
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Denominator
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.WkbNumerator
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Adjacent
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Trig
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.GapLipschitz
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.SinGap
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Numerator
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.ModelCompare
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! `BulkVariance.KernelShell`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelShell

theorem ks_ratio : crRatio := SphereLib.Slepian.Internal.BulkVariance.KernelShell.Ratio.main

theorem ks_denominator : ksDenominator := SphereLib.Slepian.Internal.BulkVariance.KernelShell.Denominator.main

theorem ks_wkb_numerator : ksWkbNumerator := SphereLib.Slepian.Internal.BulkVariance.KernelShell.WkbNumerator.main

theorem ks_adjacent : ksAdjacent := SphereLib.Slepian.Internal.BulkVariance.KernelShell.Adjacent.main

theorem ks_trig : ksTrig := SphereLib.Slepian.Internal.BulkVariance.KernelShell.Trig.main

theorem ks_gap_lipschitz : ksGapLipschitz := SphereLib.Slepian.Internal.BulkVariance.KernelShell.GapLipschitz.main

theorem ks_sin_gap : ksSinGap := SphereLib.Slepian.Internal.BulkVariance.KernelShell.SinGap.main

theorem ks_numerator : crRatio → ksWkbNumerator → ksAdjacent → ksTrig → ksGapLipschitz → ksSinGap →
    ksNumBound := SphereLib.Slepian.Internal.BulkVariance.KernelShell.Numerator.main

theorem ks_model_compare : ksModelCompare := SphereLib.Slepian.Internal.BulkVariance.KernelShell.ModelCompare.main

theorem ks_assemble : crRatio → ksDenominator → ksNumBound → ksModelCompare →
    t3cd → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3wkb Θ δ d B) →
    (∃ B > 0, t3gapBulk Θ δ d B) → ∃ B > 0, t3shell Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.KernelShell.Assemble.main

theorem main :
    t3cd → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3wkb Θ δ d B) →
    (∃ B > 0, t3gapBulk Θ δ d B) → ∃ B > 0, t3shell Θ δ d B :=
  ks_assemble ks_ratio ks_denominator
    (ks_numerator ks_ratio ks_wkb_numerator ks_adjacent ks_trig ks_gap_lipschitz ks_sin_gap)
    ks_model_compare


end SphereLib.Slepian.Internal.BulkVariance.KernelShell
