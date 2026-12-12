import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Spectral.CapBlockSpectralLaw.CapBlockContinuousTestLaw

/-! node SPECBLOCK assembled -/

namespace SphereLib.Internal.Spectral.CapBlockSpectralLaw

theorem whole : ∀ Θ : ℝ, SphereLib.Slepian.BulkSymMomentLaw Θ →
  ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 4)) →
  ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
    |(∑ i, ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) *
          g ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i))) / Real.log L -
      1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, g (t * (1 - t))| ≤ η := SphereLib.Internal.Spectral.CapBlockSpectralLaw.CapBlockContinuousTestLaw.main

theorem main : ∀ Θ : ℝ, SphereLib.Slepian.BulkSymMomentLaw Θ →
  ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 4)) →
  ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
    |(∑ i, ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) *
          g ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i))) / Real.log L -
      1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, g (t * (1 - t))| ≤ η := whole


end SphereLib.Internal.Spectral.CapBlockSpectralLaw
