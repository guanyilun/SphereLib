import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.CAPCMP_whole

/-! node CAPCMP assembled -/

namespace SphereLib.Internal.Service.lean_service.CAPCMP

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.CapComparison Θ := SphereLib.Internal.Service.lean_service.CAPCMP_whole.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.CapComparison Θ := whole


end SphereLib.Internal.Service.lean_service.CAPCMP
