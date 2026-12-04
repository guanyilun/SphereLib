import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.RBLOCK_whole

/-! node RBLOCK assembled -/

namespace SphereLib.Internal.Service.lean_service.RBLOCK

theorem whole : ∀ (Θ : ℝ) (L m : ℕ) (ε : ℝ),
  SphereLib.Slepian.blockPlunge (Real.pi - Θ) L m ε = SphereLib.Slepian.blockPlunge Θ L m ε := SphereLib.Internal.Service.lean_service.RBLOCK_whole.main

theorem main : ∀ (Θ : ℝ) (L m : ℕ) (ε : ℝ),
  SphereLib.Slepian.blockPlunge (Real.pi - Θ) L m ε = SphereLib.Slepian.blockPlunge Θ L m ε := whole


end SphereLib.Internal.Service.lean_service.RBLOCK
