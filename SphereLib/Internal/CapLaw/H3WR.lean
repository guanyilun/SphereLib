import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapLaw.T3Defs
import SphereLib.Internal.CapLaw.H3WRDefs
import SphereLib.Internal.CapLaw.H3WR_wr_phase
import SphereLib.Internal.CapLaw.H3WR_wr_identity
import SphereLib.Internal.CapLaw.H3WR_wr_amp
import SphereLib.Internal.CapLaw.H3WR_wr_assemble
open SphereLib.Internal.CapLaw.T3Defs
open SphereLib.Internal.CapLaw.H3WRDefs

/-! node H3WR assembled -/

namespace SphereLib.Internal.CapLaw.H3WR

theorem wr_phase : wrPhase := SphereLib.Internal.CapLaw.H3WR_wr_phase.main

theorem wr_identity : wrIdentity := SphereLib.Internal.CapLaw.H3WR_wr_identity.main

theorem wr_amp : wrAmp := SphereLib.Internal.CapLaw.H3WR_wr_amp.main

theorem wr_assemble : wrPhase → wrIdentity → wrAmp →
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B := SphereLib.Internal.CapLaw.H3WR_wr_assemble.main

theorem main :
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B :=
  wr_assemble wr_phase wr_identity wr_amp


end SphereLib.Internal.CapLaw.H3WR
