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
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.CapComparison.Proof

/-! `CapComparison`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.CapComparison

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.CapComparison Θ := SphereLib.Slepian.Internal.CapComparison.Proof.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.CapComparison Θ := whole


end SphereLib.Slepian.Internal.CapComparison
