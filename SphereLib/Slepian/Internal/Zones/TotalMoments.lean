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
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks
import SphereLib.Slepian.Internal.Zones.TotalMoments.Proof

/-! Machine-found proof (Lean service goal ZTOTMOM); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.Zones.TotalMoments

theorem whole : ∀ Θ₁ Θ₂ : ℝ, 0 < Θ₁ → Θ₁ < Θ₂ → Θ₂ < Real.pi → ∀ n : ℕ, 1 ≤ n →
  let zm : ℕ → ℕ → ℝ := fun L m =>
    ∑ i, ((SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i *
      (1 - (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i)) ^ n
  Filter.Tendsto (fun L : ℕ => (zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m) / (L * Real.log L))
    Filter.atTop (nhds (2 * (Real.sin Θ₁ + Real.sin Θ₂) * SphereLib.Slepian.symMomentConstant n)) := SphereLib.Slepian.Internal.Zones.TotalMoments.Proof.main

theorem main : ∀ Θ₁ Θ₂ : ℝ, 0 < Θ₁ → Θ₁ < Θ₂ → Θ₂ < Real.pi → ∀ n : ℕ, 1 ≤ n →
  let zm : ℕ → ℕ → ℝ := fun L m =>
    ∑ i, ((SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i *
      (1 - (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i)) ^ n
  Filter.Tendsto (fun L : ℕ => (zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m) / (L * Real.log L))
    Filter.atTop (nhds (2 * (Real.sin Θ₁ + Real.sin Θ₂) * SphereLib.Slepian.symMomentConstant n)) := whole


end SphereLib.Slepian.Internal.Zones.TotalMoments
