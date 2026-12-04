import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T2Defs
import SphereLib.Internal.Service.lean_service.H2F
open SphereLib.Internal.Service.lean_service.T2Defs

/-! leaf T2_t2_fresnel of blueprint T2 -/

namespace SphereLib.Internal.Service.lean_service.T2_t2_fresnel

theorem main : ∀ T : ℝ, 1 ≤ T →
      |t2Osc (fun _ => 1) T - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T :=
  SphereLib.Internal.Service.lean_service.H2F.main


end SphereLib.Internal.Service.lean_service.T2_t2_fresnel
