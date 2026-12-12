import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.CapComparison.CyclicKernelComparison

/-! node CAPCMP assembled -/

namespace SphereLib.Internal.CapLaw.CapComparison

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.CapComparison Θ := SphereLib.Internal.CapLaw.CapComparison.CyclicKernelComparison.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.CapComparison Θ := whole


end SphereLib.Internal.CapLaw.CapComparison
