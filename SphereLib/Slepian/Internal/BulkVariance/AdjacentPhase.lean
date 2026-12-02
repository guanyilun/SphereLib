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
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Ratio
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Coeff
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.QGap
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Pointwise
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Primitive
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs

/-! `BulkVariance.AdjacentPhase`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase

theorem ap_ratio : crRatio := SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Ratio.main

theorem ap_coeff : apCoeff := SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Coeff.main

theorem ap_q_gap : apQGap := SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.QGap.main

theorem ap_pointwise : apPointwise := SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Pointwise.main

theorem ap_primitive : apPrimitive := SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Primitive.main

theorem ap_assemble : crRatio → apCoeff → apQGap → apPointwise → apPrimitive →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Assemble.main

theorem main :
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B :=
  ap_assemble ap_ratio ap_coeff ap_q_gap ap_pointwise ap_primitive


end SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase
