import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.CapLaw.MODELLAW_whole

/-! node MODELLAW assembled -/

namespace SphereLib.Internal.CapLaw.MODELLAW

theorem whole : SphereLib.Slepian.ModelLaw := SphereLib.Internal.CapLaw.MODELLAW_whole.main

theorem main : SphereLib.Slepian.ModelLaw := whole


end SphereLib.Internal.CapLaw.MODELLAW
