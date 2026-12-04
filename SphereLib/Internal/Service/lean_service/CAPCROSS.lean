import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.CAPCROSS_whole
open Matrix

/-! node CAPCROSS assembled -/

namespace SphereLib.Internal.Service.lean_service.CAPCROSS

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.crossingBound {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} (2 * Real.pi * Real.sin Θ) := SphereLib.Internal.Service.lean_service.CAPCROSS_whole.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.crossingBound {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} (2 * Real.pi * Real.sin Θ) := whole


end SphereLib.Internal.Service.lean_service.CAPCROSS
