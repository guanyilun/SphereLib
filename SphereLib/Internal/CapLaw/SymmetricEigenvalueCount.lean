import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.SymmetricEigenvalueCount.SymmetricMomentCountTransfer

/-! node MSYM assembled -/

namespace SphereLib.Internal.CapLaw.SymmetricEigenvalueCount

theorem whole : ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ) (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
  (∀ j : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |(∑ i, (lam L m i * (1 - lam L m i)) ^ (j + 1)) / s L
      - c * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j| ≤ η) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |((Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L
      - 2 * c * Real.log ((1 - ε) / ε)| ≤ η := SphereLib.Internal.CapLaw.SymmetricEigenvalueCount.SymmetricMomentCountTransfer.main

theorem main : ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ) (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
  (∀ j : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |(∑ i, (lam L m i * (1 - lam L m i)) ^ (j + 1)) / s L
      - c * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j| ≤ η) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |((Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L
      - 2 * c * Real.log ((1 - ε) / ε)| ≤ η := whole


end SphereLib.Internal.CapLaw.SymmetricEigenvalueCount
