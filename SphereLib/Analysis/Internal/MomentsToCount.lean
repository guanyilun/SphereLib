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
import SphereLib.Analysis.Internal.MomentsToCount.Proof

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! `MomentsToCount`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.MomentsToCount

theorem whole : ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ) (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
  (∀ k : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |(∑ i, lam L m i ^ (k + 1) * (1 - lam L m i)) / s L - c / (k + 1)| ≤ η) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |((Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L
      - 2 * c * Real.log ((1 - ε) / ε)| ≤ η := SphereLib.Analysis.Internal.MomentsToCount.Proof.main

theorem main : ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ) (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
  (∀ k : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |(∑ i, lam L m i ^ (k + 1) * (1 - lam L m i)) / s L - c / (k + 1)| ≤ η) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |((Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L
      - 2 * c * Real.log ((1 - ε) / ε)| ≤ η := whole


end SphereLib.Analysis.Internal.MomentsToCount
