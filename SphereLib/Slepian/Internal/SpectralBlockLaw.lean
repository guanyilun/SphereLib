import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.Internal.SpectralBlockLaw.Proof

/-! `SpectralBlockLaw`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.SpectralBlockLaw

theorem whole : ∀ Θ : ℝ, SphereLib.Slepian.BulkSymMomentLaw Θ →
  ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 4)) →
  ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
    |(∑ i, ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) *
          g ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i))) / Real.log L -
      1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, g (t * (1 - t))| ≤ η := SphereLib.Slepian.Internal.SpectralBlockLaw.Proof.main

theorem main : ∀ Θ : ℝ, SphereLib.Slepian.BulkSymMomentLaw Θ →
  ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 4)) →
  ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
    |(∑ i, ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) *
          g ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i))) / Real.log L -
      1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, g (t * (1 - t))| ≤ η := whole


end SphereLib.Slepian.Internal.SpectralBlockLaw
