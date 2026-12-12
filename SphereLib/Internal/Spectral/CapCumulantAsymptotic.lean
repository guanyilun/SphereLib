import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapBlocks
import SphereLib.Internal.Spectral.CapCumulantAsymptotic.CapFourthCumulantLaw

/-! node CUMUL4 assembled -/

namespace SphereLib.Internal.Spectral.CapCumulantAsymptotic

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
  let σ : ℕ → ℕ → (ℕ → ℝ) := fun L m i =>
    if h : i < L + 1 - m then
      (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩ *
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩)
    else 0
  let κ₄ : ℕ → ℕ → ℝ := fun L m => ∑ i ∈ Finset.range (L + 1 - m), (σ L m i - 6 * σ L m i ^ 2)
  Filter.Tendsto (fun L : ℕ => (κ₄ L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, κ₄ L m) / (L * Real.log L)) Filter.atTop (nhds 0) := SphereLib.Internal.Spectral.CapCumulantAsymptotic.CapFourthCumulantLaw.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
  let σ : ℕ → ℕ → (ℕ → ℝ) := fun L m i =>
    if h : i < L + 1 - m then
      (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩ *
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩)
    else 0
  let κ₄ : ℕ → ℕ → ℝ := fun L m => ∑ i ∈ Finset.range (L + 1 - m), (σ L m i - 6 * σ L m i ^ 2)
  Filter.Tendsto (fun L : ℕ => (κ₄ L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, κ₄ L m) / (L * Real.log L)) Filter.atTop (nhds 0) := whole


end SphereLib.Internal.Spectral.CapCumulantAsymptotic
