import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.EdgeKernelComparison.EdgeKernelAsymptoticComparison
import SphereLib.Internal.Interval.EdgeKernelLogLaw

/-! node EDGECMP assembled -/

namespace SphereLib.Internal.Interval.EdgeKernelComparison

theorem edgecmp_of_o1 :
    (∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 1 ≤ n → ∃ Q : ℝ, ∀ R₁ R₂ : ℕ,
      let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
      let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
      |((H * H.transpose) ^ n).trace -
          SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤ Q) →
      (∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 1 ≤ n → ∀ A : ℝ, 1 ≤ A → ∀ η > 0, ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ R₁ R₂ : ℕ, R / A ≤ R₁ → (R₁ : ℝ) ≤ A * R → R / A ≤ R₂ → (R₂ : ℝ) ≤ A * R →
      let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
      let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
      |((H * H.transpose) ^ n).trace -
          SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤ η * Real.log R) := SphereLib.Internal.Interval.EdgeKernelComparison.EdgeKernelAsymptoticComparison.main

theorem main :
    ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 1 ≤ n → ∀ A : ℝ, 1 ≤ A → ∀ η > 0, ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ R₁ R₂ : ℕ, R / A ≤ R₁ → (R₁ : ℝ) ≤ A * R → R / A ≤ R₂ → (R₂ : ℝ) ≤ A * R →
      let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
      let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
      |((H * H.transpose) ^ n).trace -
          SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤ η * Real.log R :=
  edgecmp_of_o1 SphereLib.Internal.Interval.EdgeKernelLogLaw.main


end SphereLib.Internal.Interval.EdgeKernelComparison
