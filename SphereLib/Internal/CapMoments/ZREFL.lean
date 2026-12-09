import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.CapMoments.RBLOCK
import SphereLib.Internal.CapLaw.SYMLAW
import SphereLib.Internal.CapMoments.SYMCOUNT
import SphereLib.Internal.CapLaw.CAPCMP
import SphereLib.Internal.CapLaw.MODELLAW
import SphereLib.Internal.CapMoments.ZREFL_whole

/-! node ZREFL assembled -/

namespace SphereLib.Internal.CapMoments.ZREFL

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.BulkSymMomentLaw Θ ∧ SphereLib.Slepian.BulkVarianceLaw Θ ∧
    SphereLib.Slepian.TotalVarianceLaw Θ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkCountLaw Θ ε := SphereLib.Internal.CapMoments.ZREFL_whole.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.BulkSymMomentLaw Θ ∧ SphereLib.Slepian.BulkVarianceLaw Θ ∧
    SphereLib.Slepian.TotalVarianceLaw Θ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkCountLaw Θ ε := whole


end SphereLib.Internal.CapMoments.ZREFL
