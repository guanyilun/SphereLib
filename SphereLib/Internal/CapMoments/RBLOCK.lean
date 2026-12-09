import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapMoments.RBLOCK_whole

/-! node RBLOCK assembled -/

namespace SphereLib.Internal.CapMoments.RBLOCK

theorem whole : ∀ (Θ : ℝ) (L m : ℕ) (ε : ℝ),
  SphereLib.Slepian.blockPlunge (Real.pi - Θ) L m ε = SphereLib.Slepian.blockPlunge Θ L m ε := SphereLib.Internal.CapMoments.RBLOCK_whole.main

theorem main : ∀ (Θ : ℝ) (L m : ℕ) (ε : ℝ),
  SphereLib.Slepian.blockPlunge (Real.pi - Θ) L m ε = SphereLib.Slepian.blockPlunge Θ L m ε := whole


end SphereLib.Internal.CapMoments.RBLOCK
