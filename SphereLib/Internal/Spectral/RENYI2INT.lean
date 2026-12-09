import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.Spectral.RENYI2INT_whole

/-! node RENYI2INT assembled -/

namespace SphereLib.Internal.Spectral.RENYI2INT

theorem whole : ∫ t in (0 : ℝ)..1, -Real.log (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) = Real.pi ^ 2 / 4 := by first | exact SphereLib.Internal.Spectral.RENYI2INT_whole.main | (apply SphereLib.Internal.Spectral.RENYI2INT_whole.main <;> assumption)

theorem main : ∫ t in (0 : ℝ)..1, -Real.log (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) = Real.pi ^ 2 / 4 := whole


end SphereLib.Internal.Spectral.RENYI2INT
