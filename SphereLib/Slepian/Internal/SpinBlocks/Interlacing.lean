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
import SphereLib.Slepian.ZonePlungeLaw
import SphereLib.Slepian.Internal.SpinBlocks.Interlacing.Proof

/-! Machine-found proof (Lean service goal SPININTER); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.SpinBlocks.Interlacing

theorem whole : ∀ (k : ℕ) (Θ ε : ℝ) (L : ℕ) (m : ℤ), 1 ≤ k → 0 < Θ → Θ < Real.pi → 0 < ε → ε < 1 / 2 →
  |((SphereLib.Slepian.spinBlockPlunge k Θ L m ε : ℕ) : ℤ) -
    ((SphereLib.Slepian.spinBlockPlunge (k - 1) Θ L m ε : ℕ) : ℤ)| ≤ 2 := SphereLib.Slepian.Internal.SpinBlocks.Interlacing.Proof.main

theorem main : ∀ (k : ℕ) (Θ ε : ℝ) (L : ℕ) (m : ℤ), 1 ≤ k → 0 < Θ → Θ < Real.pi → 0 < ε → ε < 1 / 2 →
  |((SphereLib.Slepian.spinBlockPlunge k Θ L m ε : ℕ) : ℤ) -
    ((SphereLib.Slepian.spinBlockPlunge (k - 1) Θ L m ε : ℕ) : ℤ)| ≤ 2 := whole


end SphereLib.Slepian.Internal.SpinBlocks.Interlacing
