import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapLaw.P100_whole

/-! node P100 assembled -/

namespace SphereLib.Internal.CapLaw.P100

theorem whole : ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → ℝ) (i j : Fin n),
  (∏ k : Fin n, 1 / (2 * Real.pi * Real.cosh ((x k - x (finRotate n k)) / 2))) ≤
    (1 / Real.pi) ^ n * Real.exp (-|x i - x j|) := SphereLib.Internal.CapLaw.P100_whole.main

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → ℝ) (i j : Fin n),
  (∏ k : Fin n, 1 / (2 * Real.pi * Real.cosh ((x k - x (finRotate n k)) / 2))) ≤
    (1 / Real.pi) ^ n * Real.exp (-|x i - x j|) := whole


end SphereLib.Internal.CapLaw.P100
