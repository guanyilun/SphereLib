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
import SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs
import SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Phase
import SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Identity
import SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Amp
import SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs

/-! `BulkVariance.WkbResidual`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbResidual

theorem wr_phase : wrPhase := SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Phase.main

theorem wr_identity : wrIdentity := SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Identity.main

theorem wr_amp : wrAmp := SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Amp.main

theorem wr_assemble : wrPhase → wrIdentity → wrAmp →
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Assemble.main

theorem main :
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B :=
  wr_assemble wr_phase wr_identity wr_amp


end SphereLib.Slepian.Internal.BulkVariance.WkbResidual
