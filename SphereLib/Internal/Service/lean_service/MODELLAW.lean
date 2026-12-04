import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.Service.lean_service.MODELLAW_whole

/-! node MODELLAW assembled -/

namespace SphereLib.Internal.Service.lean_service.MODELLAW

theorem whole : SphereLib.Slepian.ModelLaw := SphereLib.Internal.Service.lean_service.MODELLAW_whole.main

theorem main : SphereLib.Slepian.ModelLaw := whole


end SphereLib.Internal.Service.lean_service.MODELLAW
