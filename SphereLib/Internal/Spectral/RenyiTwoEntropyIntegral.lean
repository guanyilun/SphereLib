import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Spectral.RenyiTwoEntropyIntegral.RenyiTwoIntegralEvaluation

/-! node RENYI2INT assembled -/

namespace SphereLib.Internal.Spectral.RenyiTwoEntropyIntegral

theorem whole : ∫ t in (0 : ℝ)..1, -Real.log (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) = Real.pi ^ 2 / 4 := by first | exact SphereLib.Internal.Spectral.RenyiTwoEntropyIntegral.RenyiTwoIntegralEvaluation.main | (apply SphereLib.Internal.Spectral.RenyiTwoEntropyIntegral.RenyiTwoIntegralEvaluation.main <;> assumption)

theorem main : ∫ t in (0 : ℝ)..1, -Real.log (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) = Real.pi ^ 2 / 4 := whole


end SphereLib.Internal.Spectral.RenyiTwoEntropyIntegral
