import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.WkbResidualBound.Defs
import SphereLib.Internal.CapLaw.WkbResidualBound.WkbPhaseIdentity
import SphereLib.Internal.CapLaw.WkbResidualBound.WkbResidualDerivativeIdentity
import SphereLib.Internal.CapLaw.WkbResidualBound.WkbAmplitudeDerivativeBound
import SphereLib.Internal.CapLaw.WkbResidualBound.WkbResidualConclusion
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.WkbResidualBound.Defs

/-! node H3WR assembled -/

namespace SphereLib.Internal.CapLaw.WkbResidualBound

theorem wr_phase : wrPhase := SphereLib.Internal.CapLaw.WkbResidualBound.WkbPhaseIdentity.main

theorem wr_identity : wrIdentity := SphereLib.Internal.CapLaw.WkbResidualBound.WkbResidualDerivativeIdentity.main

theorem wr_amp : wrAmp := SphereLib.Internal.CapLaw.WkbResidualBound.WkbAmplitudeDerivativeBound.main

theorem wr_assemble : wrPhase → wrIdentity → wrAmp →
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B := SphereLib.Internal.CapLaw.WkbResidualBound.WkbResidualConclusion.main

theorem main :
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B :=
  wr_assemble wr_phase wr_identity wr_amp


end SphereLib.Internal.CapLaw.WkbResidualBound
