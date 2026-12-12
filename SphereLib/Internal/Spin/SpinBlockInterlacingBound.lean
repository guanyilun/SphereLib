import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Spectral.ThresholdShift
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Internal.Spin.SpinBlockInterlacingBound.SpinBlockInterlacingEstimate

/-! node INTERLACEB assembled -/

namespace SphereLib.Internal.Spin.SpinBlockInterlacingBound

theorem whole : ∀ (s L : ℕ) (m : ℤ), 1 ≤ s →
  let N : ℕ → ℝ → ℝ → ℤ := fun k Θ x =>
    ((Finset.univ.filter (fun i => x < (SphereLib.Slepian.spinBlock_isHermitian k Θ L m).eigenvalues i)).card : ℤ)
  (∃ Θ₀ : ℝ, 0 < Θ₀ ∧ Θ₀ < Real.pi ∧ ∀ x : ℝ, |N s Θ₀ x - N (s - 1) Θ₀ x| ≤ 1) →
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ x : ℝ, |N s Θ x - N (s - 1) Θ x| ≤ 1 := by first | exact SphereLib.Internal.Spin.SpinBlockInterlacingBound.SpinBlockInterlacingEstimate.main | (apply SphereLib.Internal.Spin.SpinBlockInterlacingBound.SpinBlockInterlacingEstimate.main <;> assumption)

theorem main : ∀ (s L : ℕ) (m : ℤ), 1 ≤ s →
  let N : ℕ → ℝ → ℝ → ℤ := fun k Θ x =>
    ((Finset.univ.filter (fun i => x < (SphereLib.Slepian.spinBlock_isHermitian k Θ L m).eigenvalues i)).card : ℤ)
  (∃ Θ₀ : ℝ, 0 < Θ₀ ∧ Θ₀ < Real.pi ∧ ∀ x : ℝ, |N s Θ₀ x - N (s - 1) Θ₀ x| ≤ 1) →
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ x : ℝ, |N s Θ x - N (s - 1) Θ x| ≤ 1 := whole


end SphereLib.Internal.Spin.SpinBlockInterlacingBound
