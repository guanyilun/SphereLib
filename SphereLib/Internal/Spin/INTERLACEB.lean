import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Slepian.SpinBlocks
import SphereLib.Spectral.ThresholdShift
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Internal.Spin.INTERLACEB_whole

/-! node INTERLACEB assembled -/

namespace SphereLib.Internal.Spin.INTERLACEB

theorem whole : ∀ (s L : ℕ) (m : ℤ), 1 ≤ s →
  let N : ℕ → ℝ → ℝ → ℤ := fun k Θ x =>
    ((Finset.univ.filter (fun i => x < (SphereLib.Slepian.spinBlock_isHermitian k Θ L m).eigenvalues i)).card : ℤ)
  (∃ Θ₀ : ℝ, 0 < Θ₀ ∧ Θ₀ < Real.pi ∧ ∀ x : ℝ, |N s Θ₀ x - N (s - 1) Θ₀ x| ≤ 1) →
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ x : ℝ, |N s Θ x - N (s - 1) Θ x| ≤ 1 := by first | exact SphereLib.Internal.Spin.INTERLACEB_whole.main | (apply SphereLib.Internal.Spin.INTERLACEB_whole.main <;> assumption)

theorem main : ∀ (s L : ℕ) (m : ℤ), 1 ≤ s →
  let N : ℕ → ℝ → ℝ → ℤ := fun k Θ x =>
    ((Finset.univ.filter (fun i => x < (SphereLib.Slepian.spinBlock_isHermitian k Θ L m).eigenvalues i)).card : ℤ)
  (∃ Θ₀ : ℝ, 0 < Θ₀ ∧ Θ₀ < Real.pi ∧ ∀ x : ℝ, |N s Θ₀ x - N (s - 1) Θ₀ x| ≤ 1) →
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ x : ℝ, |N s Θ x - N (s - 1) Θ x| ≤ 1 := whole


end SphereLib.Internal.Spin.INTERLACEB
