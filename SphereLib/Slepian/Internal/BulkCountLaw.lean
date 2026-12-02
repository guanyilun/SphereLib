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
import SphereLib.Slepian.Internal.BulkCountLaw.Proof

/-! `BulkCountLaw`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkCountLaw

theorem whole : ∀ Θ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkSymMomentLaw Θ → SphereLib.Slepian.BulkCountLaw Θ ε := SphereLib.Slepian.Internal.BulkCountLaw.Proof.main

theorem main : ∀ Θ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkSymMomentLaw Θ → SphereLib.Slepian.BulkCountLaw Θ ε := whole


end SphereLib.Slepian.Internal.BulkCountLaw
