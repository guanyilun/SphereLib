import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.CapLaw.T3Defs
import SphereLib.Internal.CapLaw.CAPCMP_whole

/-! node CAPCMP assembled -/

namespace SphereLib.Internal.CapLaw.CAPCMP

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.CapComparison Θ := SphereLib.Internal.CapLaw.CAPCMP_whole.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.CapComparison Θ := whole


end SphereLib.Internal.CapLaw.CAPCMP
