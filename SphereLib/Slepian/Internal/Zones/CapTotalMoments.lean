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
import SphereLib.Slepian.Internal.Zones.CapTotalMoments.Proof

/-! Machine-found proof (Lean service goal CAPTOTMOM); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.Zones.CapTotalMoments

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ n : ℕ, 1 ≤ n →
  Filter.Tendsto
    (fun L : ℕ => (SphereLib.Slepian.symMoment Θ L 0 n +
        2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) / (L * Real.log L))
    Filter.atTop (nhds (2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n)) := SphereLib.Slepian.Internal.Zones.CapTotalMoments.Proof.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ n : ℕ, 1 ≤ n →
  Filter.Tendsto
    (fun L : ℕ => (SphereLib.Slepian.symMoment Θ L 0 n +
        2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) / (L * Real.log L))
    Filter.atTop (nhds (2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n)) := whole


end SphereLib.Slepian.Internal.Zones.CapTotalMoments
