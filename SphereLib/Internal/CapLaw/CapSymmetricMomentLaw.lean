import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.CapSymmetricMomentLaw.CapSymmetricMomentConclusion

/-! node SYMLAW assembled -/

namespace SphereLib.Internal.CapLaw.CapSymmetricMomentLaw

theorem whole : ∀ Θ : ℝ, SphereLib.Slepian.CapComparison Θ → SphereLib.Slepian.ModelLaw → SphereLib.Slepian.BulkSymMomentLaw Θ := SphereLib.Internal.CapLaw.CapSymmetricMomentLaw.CapSymmetricMomentConclusion.main

theorem main : ∀ Θ : ℝ, SphereLib.Slepian.CapComparison Θ → SphereLib.Slepian.ModelLaw → SphereLib.Slepian.BulkSymMomentLaw Θ := whole


end SphereLib.Internal.CapLaw.CapSymmetricMomentLaw
