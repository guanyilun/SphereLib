import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Service.lean_service.ECGSMOOTH_whole

/-! node ECGSMOOTH assembled -/

namespace SphereLib.Internal.Service.lean_service.ECGSMOOTH

theorem whole : ContDiffOn ℝ 2 (fun t : ℝ => if t = 0 then 0 else 1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t)) (Set.Ioo (-1) 1) := SphereLib.Internal.Service.lean_service.ECGSMOOTH_whole.main

theorem main : ContDiffOn ℝ 2 (fun t : ℝ => if t = 0 then 0 else 1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t)) (Set.Ioo (-1) 1) := whole


end SphereLib.Internal.Service.lean_service.ECGSMOOTH
