import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.SYMLAW_whole

/-! node SYMLAW assembled -/

namespace SphereLib.Internal.Service.lean_service.SYMLAW

theorem whole : ∀ Θ : ℝ, SphereLib.Slepian.CapComparison Θ → SphereLib.Slepian.ModelLaw → SphereLib.Slepian.BulkSymMomentLaw Θ := SphereLib.Internal.Service.lean_service.SYMLAW_whole.main

theorem main : ∀ Θ : ℝ, SphereLib.Slepian.CapComparison Θ → SphereLib.Slepian.ModelLaw → SphereLib.Slepian.BulkSymMomentLaw Θ := whole


end SphereLib.Internal.Service.lean_service.SYMLAW
