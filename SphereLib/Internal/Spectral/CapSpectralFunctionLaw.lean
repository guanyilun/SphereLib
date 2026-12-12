import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.Spectral.CapBlockSpectralLaw
import SphereLib.Internal.CapLaw.CapSymmetricMomentLaw
import SphereLib.Internal.CapLaw.CapComparison
import SphereLib.Internal.CapLaw.ModelMomentLaw
import SphereLib.Internal.Spectral.CapSpectralFunctionLaw.CapSpectralFunctionConclusion

/-! node SPECLAW assembled -/

namespace SphereLib.Internal.Spectral.CapSpectralFunctionLaw

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
  ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 4)) →
    let σ : ℕ → ℕ → (ℕ → ℝ) := fun L m i =>
      if h : i < L + 1 - m then
        (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩ *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩)
      else 0
    let blockSum : ℕ → ℕ → ℝ := fun L m => ∑ i ∈ Finset.range (L + 1 - m), σ L m i * g (σ L m i)
    Filter.Tendsto (fun L : ℕ => (blockSum L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockSum L m) / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2 * ∫ t in (0 : ℝ)..1, g (t * (1 - t)))) := SphereLib.Internal.Spectral.CapSpectralFunctionLaw.CapSpectralFunctionConclusion.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
  ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 4)) →
    let σ : ℕ → ℕ → (ℕ → ℝ) := fun L m i =>
      if h : i < L + 1 - m then
        (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩ *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩)
      else 0
    let blockSum : ℕ → ℕ → ℝ := fun L m => ∑ i ∈ Finset.range (L + 1 - m), σ L m i * g (σ L m i)
    Filter.Tendsto (fun L : ℕ => (blockSum L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockSum L m) / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2 * ∫ t in (0 : ℝ)..1, g (t * (1 - t)))) := whole


end SphereLib.Internal.Spectral.CapSpectralFunctionLaw
