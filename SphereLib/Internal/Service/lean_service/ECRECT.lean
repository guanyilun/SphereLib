import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Service.lean_service.ECRECT_whole

/-! node ECRECT assembled -/

namespace SphereLib.Internal.Service.lean_service.ECRECT

theorem whole : ∀ (g : ℝ → ℝ), ContDiffOn ℝ 2 g (Set.Ioo (-1) 1) → ∀ (W : ℝ), 0 < W → W < 1 / 2 → ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
  ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
    g (σ * (x - y)) = g (σ * (-W - y)) + g (σ * (x + W)) - g 0 +
      ∫ s in (-W)..x, ∫ t in (-W)..y, -(deriv (deriv g)) (σ * (s - t)) := SphereLib.Internal.Service.lean_service.ECRECT_whole.main

theorem main : ∀ (g : ℝ → ℝ), ContDiffOn ℝ 2 g (Set.Ioo (-1) 1) → ∀ (W : ℝ), 0 < W → W < 1 / 2 → ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
  ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
    g (σ * (x - y)) = g (σ * (-W - y)) + g (σ * (x + W)) - g 0 +
      ∫ s in (-W)..x, ∫ t in (-W)..y, -(deriv (deriv g)) (σ * (s - t)) := whole


end SphereLib.Internal.Service.lean_service.ECRECT
