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
import SphereLib.Slepian.Internal.Zones.Coupling.Proof

/-! Machine-found proof (Lean service goal ZFAR); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.Zones.Coupling

theorem whole : ∀ Θ₁ Θ₂ : ℝ, 0 < Θ₁ → Θ₁ < Θ₂ → Θ₂ < Real.pi → ∀ L m : ℕ,
  (SphereLib.Slepian.capBlock Θ₁ L m * (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re ≤
    1 / (Real.cos Θ₁ - Real.cos Θ₂) ^ 2 := SphereLib.Slepian.Internal.Zones.Coupling.Proof.main

theorem main : ∀ Θ₁ Θ₂ : ℝ, 0 < Θ₁ → Θ₁ < Θ₂ → Θ₂ < Real.pi → ∀ L m : ℕ,
  (SphereLib.Slepian.capBlock Θ₁ L m * (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re ≤
    1 / (Real.cos Θ₁ - Real.cos Θ₂) ^ 2 := whole


end SphereLib.Slepian.Internal.Zones.Coupling
