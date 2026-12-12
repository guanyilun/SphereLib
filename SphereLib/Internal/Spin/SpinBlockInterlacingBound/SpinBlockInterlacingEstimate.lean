import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Spectral.ThresholdShift
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Internal.Spin.SpinPlungeCountInterlacing

/-! leaf INTERLACEB_whole of blueprint INTERLACEB -/

namespace SphereLib.Internal.Spin.SpinBlockInterlacingBound.SpinBlockInterlacingEstimate

theorem main : ∀ (s L : ℕ) (m : ℤ), 1 ≤ s →
  let N : ℕ → ℝ → ℝ → ℤ := fun k Θ x =>
    ((Finset.univ.filter (fun i => x < (SphereLib.Slepian.spinBlock_isHermitian k Θ L m).eigenvalues i)).card : ℤ)
  (∃ Θ₀ : ℝ, 0 < Θ₀ ∧ Θ₀ < Real.pi ∧ ∀ x : ℝ, |N s Θ₀ x - N (s - 1) Θ₀ x| ≤ 1) →
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ x : ℝ, |N s Θ x - N (s - 1) Θ x| ≤ 1 := by
  intro s L m hs N hex Θ hΘ0 hΘπ x
  show |(SphereLib.Internal.Spin.SpinPlungeCountInterlacing.ncount s Θ L m x : ℤ) -
      (SphereLib.Internal.Spin.SpinPlungeCountInterlacing.ncount (s - 1) Θ L m x : ℤ)| ≤ 1
  exact SphereLib.Internal.Spin.SpinPlungeCountInterlacing.spin_interlace s Θ L m x hs hΘ0 hΘπ


end SphereLib.Internal.Spin.SpinBlockInterlacingBound.SpinBlockInterlacingEstimate
