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
import SphereLib.Analysis.Internal.FamilyMomentsToCount.Proof

/-! Machine-found proof (Lean service goal MOMCOUNT); see PROVENANCE.md. -/

namespace SphereLib.Analysis.Internal.FamilyMomentsToCount

theorem whole : ∀ (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (K : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ n : ℕ, 1 ≤ n → Filter.Tendsto
    (fun L : ℕ => (∑ i, (lam L 0 i * (1 - lam L 0 i)) ^ n +
        2 * ∑ m ∈ Finset.Icc 1 L, ∑ i, (lam L m i * (1 - lam L m i)) ^ n) / (L * Real.log L))
    Filter.atTop (nhds (K * SphereLib.Slepian.symMomentConstant n))) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    Filter.Tendsto
      (fun L : ℕ => (((Finset.univ.filter (fun i => ε < lam L 0 i ∧ lam L 0 i < 1 - ε)).card +
          2 * ∑ m ∈ Finset.Icc 1 L, (Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℕ) : ℝ) /
        (L * Real.log L))
      Filter.atTop (nhds (K / Real.pi ^ 2 * Real.log ((1 - ε) / ε))) := SphereLib.Analysis.Internal.FamilyMomentsToCount.Proof.main

theorem main : ∀ (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (K : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ n : ℕ, 1 ≤ n → Filter.Tendsto
    (fun L : ℕ => (∑ i, (lam L 0 i * (1 - lam L 0 i)) ^ n +
        2 * ∑ m ∈ Finset.Icc 1 L, ∑ i, (lam L m i * (1 - lam L m i)) ^ n) / (L * Real.log L))
    Filter.atTop (nhds (K * SphereLib.Slepian.symMomentConstant n))) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    Filter.Tendsto
      (fun L : ℕ => (((Finset.univ.filter (fun i => ε < lam L 0 i ∧ lam L 0 i < 1 - ε)).card +
          2 * ∑ m ∈ Finset.Icc 1 L, (Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℕ) : ℝ) /
        (L * Real.log L))
      Filter.atTop (nhds (K / Real.pi ^ 2 * Real.log ((1 - ε) / ε))) := whole


end SphereLib.Analysis.Internal.FamilyMomentsToCount
