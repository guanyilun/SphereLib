import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.EdgeKernelLogLaw.EdgeKernelLogarithmicAsymptotic

/-! node EDGEO1 assembled -/

namespace SphereLib.Internal.Interval.EdgeKernelLogLaw

theorem whole : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 1 ≤ n → ∃ Q : ℝ, ∀ R₁ R₂ : ℕ,
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  |((H * H.transpose) ^ n).trace -
      SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤ Q := SphereLib.Internal.Interval.EdgeKernelLogLaw.EdgeKernelLogarithmicAsymptotic.main

theorem main : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 1 ≤ n → ∃ Q : ℝ, ∀ R₁ R₂ : ℕ,
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  |((H * H.transpose) ^ n).trace -
      SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤ Q := whole


end SphereLib.Internal.Interval.EdgeKernelLogLaw
