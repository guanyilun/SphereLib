import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.CapMoments.ReflectedCapBlockCount
import SphereLib.Internal.CapLaw.CapSymmetricMomentLaw
import SphereLib.Internal.CapMoments.SymmetricEigenvalueCountLaw
import SphereLib.Internal.CapLaw.CapComparison
import SphereLib.Internal.CapLaw.ModelMomentLaw
import SphereLib.Internal.CapMoments.ReflectedCapMomentLaws.ReflectedCapMomentConclusion

/-! node ZREFL assembled -/

namespace SphereLib.Internal.CapMoments.ReflectedCapMomentLaws

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.BulkSymMomentLaw Θ ∧ SphereLib.Slepian.BulkVarianceLaw Θ ∧
    SphereLib.Slepian.TotalVarianceLaw Θ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkCountLaw Θ ε := SphereLib.Internal.CapMoments.ReflectedCapMomentLaws.ReflectedCapMomentConclusion.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.BulkSymMomentLaw Θ ∧ SphereLib.Slepian.BulkVarianceLaw Θ ∧
    SphereLib.Slepian.TotalVarianceLaw Θ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkCountLaw Θ ε := whole


end SphereLib.Internal.CapMoments.ReflectedCapMomentLaws
