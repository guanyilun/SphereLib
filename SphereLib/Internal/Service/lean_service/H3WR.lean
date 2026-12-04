import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3WRDefs
import SphereLib.Internal.Service.lean_service.H3WR_wr_phase
import SphereLib.Internal.Service.lean_service.H3WR_wr_identity
import SphereLib.Internal.Service.lean_service.H3WR_wr_amp
import SphereLib.Internal.Service.lean_service.H3WR_wr_assemble
open SphereLib.Internal.Service.lean_service.T3Defs
open SphereLib.Internal.Service.lean_service.H3WRDefs

/-! node H3WR assembled -/

namespace SphereLib.Internal.Service.lean_service.H3WR

theorem wr_phase : wrPhase := SphereLib.Internal.Service.lean_service.H3WR_wr_phase.main

theorem wr_identity : wrIdentity := SphereLib.Internal.Service.lean_service.H3WR_wr_identity.main

theorem wr_amp : wrAmp := SphereLib.Internal.Service.lean_service.H3WR_wr_amp.main

theorem wr_assemble : wrPhase → wrIdentity → wrAmp →
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B := SphereLib.Internal.Service.lean_service.H3WR_wr_assemble.main

theorem main :
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B :=
  wr_assemble wr_phase wr_identity wr_amp


end SphereLib.Internal.Service.lean_service.H3WR
