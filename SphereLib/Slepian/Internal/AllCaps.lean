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
import SphereLib.Slepian.Internal.AllCaps.Proof

/-! `AllCaps`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.AllCaps

theorem whole : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  (∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε)))) →
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
    Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) := SphereLib.Slepian.Internal.AllCaps.Proof.main

theorem main : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  (∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε)))) →
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
    Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) := whole


end SphereLib.Slepian.Internal.AllCaps
