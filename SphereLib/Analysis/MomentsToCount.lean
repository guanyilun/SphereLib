import Mathlib
import SphereLib.Analysis.Internal.MomentsToCount

/-!
# From weighted moments to a count

Finite families of points `λᵢ ∈ [0,1]`, indexed by `L` and a parameter `m`, carry the weights `λ(1-λ)/s_L`.  If their
moments `Σ λ^(k+1) (1-λ) / s_L` tend to `c/(k+1)` for every `k`, uniformly over the parameter, then the number of
points in `(ε, 1-ε)`, divided by `s_L`, tends to `2c log((1-ε)/ε)`, uniformly.  This is the method of moments on
`[0,1]` (Weierstrass, then a squeeze around the indicator).

The proof was found by the riemann project's formalization service (2026-12-01) and checked by Lean; it is kept as
found in `SphereLib.Internal`.
-/

namespace SphereLib.Analysis

/-- Moments to count: uniform convergence of the weighted moments gives the uniform count law on `(ε, 1-ε)`. -/
theorem count_of_moments : ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ) (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
  (∀ k : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |(∑ i, lam L m i ^ (k + 1) * (1 - lam L m i)) / s L - c / (k + 1)| ≤ η) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |((Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L
      - 2 * c * Real.log ((1 - ε) / ε)| ≤ η :=
  SphereLib.Analysis.Internal.MomentsToCount.main

end SphereLib.Analysis
