import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.SYMCOUNT_whole

/-! node SYMCOUNT assembled -/

namespace SphereLib.Internal.Service.lean_service.SYMCOUNT

theorem whole : ∀ Θ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkSymMomentLaw Θ → SphereLib.Slepian.BulkCountLaw Θ ε := SphereLib.Internal.Service.lean_service.SYMCOUNT_whole.main

theorem main : ∀ Θ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkSymMomentLaw Θ → SphereLib.Slepian.BulkCountLaw Θ ε := whole


end SphereLib.Internal.Service.lean_service.SYMCOUNT
