import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapLaw.SYMLAW_whole

/-! node SYMLAW assembled -/

namespace SphereLib.Internal.CapLaw.SYMLAW

theorem whole : ∀ Θ : ℝ, SphereLib.Slepian.CapComparison Θ → SphereLib.Slepian.ModelLaw → SphereLib.Slepian.BulkSymMomentLaw Θ := SphereLib.Internal.CapLaw.SYMLAW_whole.main

theorem main : ∀ Θ : ℝ, SphereLib.Slepian.CapComparison Θ → SphereLib.Slepian.ModelLaw → SphereLib.Slepian.BulkSymMomentLaw Θ := whole


end SphereLib.Internal.CapLaw.SYMLAW
