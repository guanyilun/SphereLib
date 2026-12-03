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
import SphereLib.Slepian.Internal.Reflection.Proof
import SphereLib.Slepian.Internal.BulkMomentLaw
import SphereLib.Slepian.Internal.BulkCountLaw
import SphereLib.Slepian.Internal.CapComparison
import SphereLib.Slepian.Internal.SincModelMoments
import SphereLib.Slepian.Internal.Zones.Reflection.Proof

/-! Machine-found proof (Lean service goal ZREFL); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.Zones.Reflection

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.BulkSymMomentLaw Θ ∧ SphereLib.Slepian.BulkVarianceLaw Θ ∧
    SphereLib.Slepian.TotalVarianceLaw Θ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkCountLaw Θ ε := SphereLib.Slepian.Internal.Zones.Reflection.Proof.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.BulkSymMomentLaw Θ ∧ SphereLib.Slepian.BulkVarianceLaw Θ ∧
    SphereLib.Slepian.TotalVarianceLaw Θ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkCountLaw Θ ε := whole


end SphereLib.Slepian.Internal.Zones.Reflection
