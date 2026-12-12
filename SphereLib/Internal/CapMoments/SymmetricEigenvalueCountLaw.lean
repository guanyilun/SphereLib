import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.SymmetricEigenvalueCountLaw.SymmetricCountConclusion

/-! node SYMCOUNT assembled -/

namespace SphereLib.Internal.CapMoments.SymmetricEigenvalueCountLaw

theorem whole : ∀ Θ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkSymMomentLaw Θ → SphereLib.Slepian.BulkCountLaw Θ ε := SphereLib.Internal.CapMoments.SymmetricEigenvalueCountLaw.SymmetricCountConclusion.main

theorem main : ∀ Θ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkSymMomentLaw Θ → SphereLib.Slepian.BulkCountLaw Θ ε := whole


end SphereLib.Internal.CapMoments.SymmetricEigenvalueCountLaw
