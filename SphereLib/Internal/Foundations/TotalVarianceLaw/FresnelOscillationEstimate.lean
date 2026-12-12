import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.FresnelOscillationBound
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs

/-! leaf T2_t2_fresnel of blueprint T2 -/

namespace SphereLib.Internal.Foundations.TotalVarianceLaw.FresnelOscillationEstimate

theorem main : ∀ T : ℝ, 1 ≤ T →
      |t2Osc (fun _ => 1) T - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T :=
  SphereLib.Internal.CapLaw.FresnelOscillationBound.main


end SphereLib.Internal.Foundations.TotalVarianceLaw.FresnelOscillationEstimate
