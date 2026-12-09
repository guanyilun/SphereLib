import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.CAPCROSS_whole
open Matrix

/-! node CAPCROSS assembled -/

namespace SphereLib.Internal.Crossing.CAPCROSS

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.crossingBound {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} (2 * Real.pi * Real.sin Θ) := SphereLib.Internal.Crossing.CAPCROSS_whole.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.crossingBound {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} (2 * Real.pi * Real.sin Θ) := whole


end SphereLib.Internal.Crossing.CAPCROSS
