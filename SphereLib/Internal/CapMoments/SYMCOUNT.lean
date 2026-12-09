import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapMoments.SYMCOUNT_whole

/-! node SYMCOUNT assembled -/

namespace SphereLib.Internal.CapMoments.SYMCOUNT

theorem whole : ∀ Θ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkSymMomentLaw Θ → SphereLib.Slepian.BulkCountLaw Θ ε := SphereLib.Internal.CapMoments.SYMCOUNT_whole.main

theorem main : ∀ Θ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkSymMomentLaw Θ → SphereLib.Slepian.BulkCountLaw Θ ε := whole


end SphereLib.Internal.CapMoments.SYMCOUNT
