import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.CapCrossingBound.CapCrossingEstimate
open Matrix

/-! node CAPCROSS assembled -/

namespace SphereLib.Internal.Crossing.CapCrossingBound

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.crossingBound {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} (2 * Real.pi * Real.sin Θ) := SphereLib.Internal.Crossing.CapCrossingBound.CapCrossingEstimate.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.crossingBound {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} (2 * Real.pi * Real.sin Θ) := whole


end SphereLib.Internal.Crossing.CapCrossingBound
