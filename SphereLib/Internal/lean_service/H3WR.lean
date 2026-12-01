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
import SphereLib.Internal.lean_service.H3WRDefs
import SphereLib.Internal.lean_service.H3WR_wr_phase
import SphereLib.Internal.lean_service.H3WR_wr_identity
import SphereLib.Internal.lean_service.H3WR_wr_amp
import SphereLib.Internal.lean_service.H3WR_wr_assemble

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3WRDefs

/-! node H3WR assembled -/

namespace SphereLib.Internal.lean_service.H3WR

theorem wr_phase : wrPhase := SphereLib.Internal.lean_service.H3WR_wr_phase.main

theorem wr_identity : wrIdentity := SphereLib.Internal.lean_service.H3WR_wr_identity.main

theorem wr_amp : wrAmp := SphereLib.Internal.lean_service.H3WR_wr_amp.main

theorem wr_assemble : wrPhase → wrIdentity → wrAmp →
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B := SphereLib.Internal.lean_service.H3WR_wr_assemble.main

theorem main :
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B :=
  wr_assemble wr_phase wr_identity wr_amp


end SphereLib.Internal.lean_service.H3WR
