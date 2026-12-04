import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.Service.lean_service.RBLOCK
import SphereLib.Internal.Service.lean_service.SYMLAW
import SphereLib.Internal.Service.lean_service.SYMCOUNT
import SphereLib.Internal.Service.lean_service.CAPCMP
import SphereLib.Internal.Service.lean_service.MODELLAW
import SphereLib.Internal.Service.lean_service.ZREFL_whole

/-! node ZREFL assembled -/

namespace SphereLib.Internal.Service.lean_service.ZREFL

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.BulkSymMomentLaw Θ ∧ SphereLib.Slepian.BulkVarianceLaw Θ ∧
    SphereLib.Slepian.TotalVarianceLaw Θ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkCountLaw Θ ε := SphereLib.Internal.Service.lean_service.ZREFL_whole.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.BulkSymMomentLaw Θ ∧ SphereLib.Slepian.BulkVarianceLaw Θ ∧
    SphereLib.Slepian.TotalVarianceLaw Θ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkCountLaw Θ ε := whole


end SphereLib.Internal.Service.lean_service.ZREFL
