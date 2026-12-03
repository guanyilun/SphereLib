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
import SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw.Proof

/-! Machine-found proof (Lean service goal SPINLAWC); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw

theorem whole : ∀ (s : ℕ) (Θ ε : ℝ), 0 < Θ → Θ < Real.pi → 0 < ε → ε < 1 / 2 →
  (∀ k : ℕ, 1 ≤ k → k ≤ s → ∀ (L : ℕ) (m : ℤ),
    |((SphereLib.Slepian.spinBlockPlunge k Θ L m ε : ℕ) : ℤ) -
      ((SphereLib.Slepian.spinBlockPlunge (k - 1) Θ L m ε : ℕ) : ℤ)| ≤ 2) →
  Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.spinPlungeCount s Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
    (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) := SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw.Proof.main

theorem main : ∀ (s : ℕ) (Θ ε : ℝ), 0 < Θ → Θ < Real.pi → 0 < ε → ε < 1 / 2 →
  (∀ k : ℕ, 1 ≤ k → k ≤ s → ∀ (L : ℕ) (m : ℤ),
    |((SphereLib.Slepian.spinBlockPlunge k Θ L m ε : ℕ) : ℤ) -
      ((SphereLib.Slepian.spinBlockPlunge (k - 1) Θ L m ε : ℕ) : ℤ)| ≤ 2) →
  Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.spinPlungeCount s Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
    (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) := whole


end SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw
