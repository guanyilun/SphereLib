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
import SphereLib.Analysis.Internal.SymmetricMomentsToCount.Proof

/-! `SymmetricMomentsToCount`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.SymmetricMomentsToCount

theorem whole : ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ) (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
  (∀ j : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |(∑ i, (lam L m i * (1 - lam L m i)) ^ (j + 1)) / s L
      - c * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j| ≤ η) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |((Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L
      - 2 * c * Real.log ((1 - ε) / ε)| ≤ η := SphereLib.Analysis.Internal.SymmetricMomentsToCount.Proof.main

theorem main : ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ) (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
  (∀ j : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |(∑ i, (lam L m i * (1 - lam L m i)) ^ (j + 1)) / s L
      - c * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j| ≤ η) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |((Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L
      - 2 * c * Real.log ((1 - ε) / ε)| ≤ η := whole


end SphereLib.Analysis.Internal.SymmetricMomentsToCount
