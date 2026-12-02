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
import SphereLib.Slepian.Internal.BulkMomentLaw.Proof

/-! `BulkMomentLaw`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkMomentLaw

theorem whole : ∀ Θ : ℝ, SphereLib.Slepian.CapComparison Θ → SphereLib.Slepian.ModelLaw → SphereLib.Slepian.BulkSymMomentLaw Θ := SphereLib.Slepian.Internal.BulkMomentLaw.Proof.main

theorem main : ∀ Θ : ℝ, SphereLib.Slepian.CapComparison Θ → SphereLib.Slepian.ModelLaw → SphereLib.Slepian.BulkSymMomentLaw Θ := whole


end SphereLib.Slepian.Internal.BulkMomentLaw
