import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Service.lean_service.SHELLDISJ_whole
open Matrix

/-! node SHELLDISJ assembled -/

namespace SphereLib.Internal.Service.lean_service.SHELLDISJ

theorem whole : ∀ (L j k l : ℕ), j + 2 ≤ k → SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l = 0 := SphereLib.Internal.Service.lean_service.SHELLDISJ_whole.main

theorem main : ∀ (L j k l : ℕ), j + 2 ≤ k → SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l = 0 := whole


end SphereLib.Internal.Service.lean_service.SHELLDISJ
