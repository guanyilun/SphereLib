import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.MomentsToCount
import SphereLib.Internal.Region.AdaptiveMomentCountLaw.MomentCountConvergenceTransfer
open Matrix

/-! node COUNTADAPT assembled -/

namespace SphereLib.Internal.Region.AdaptiveMomentCountLaw

theorem whole : ∀ (N : ℕ → ℕ) (lam : (L : ℕ) → Fin (N L) → ℝ) (C : ℝ),
  (∀ L i, 0 ≤ lam L i ∧ lam L i ≤ 1) →
  (∀ j : ℕ, Filter.Tendsto
    (fun L : ℕ => (∑ i, (lam L i * (1 - lam L i)) ^ (j + 1)) / (L * Real.log L)) Filter.atTop
    (nhds (C * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j))) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    Filter.Tendsto
      (fun L : ℕ => ((Finset.univ.filter (fun i => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ) / (L * Real.log L))
      Filter.atTop (nhds (2 * C * Real.log ((1 - ε) / ε))) := SphereLib.Internal.Region.AdaptiveMomentCountLaw.MomentCountConvergenceTransfer.main

theorem main : ∀ (N : ℕ → ℕ) (lam : (L : ℕ) → Fin (N L) → ℝ) (C : ℝ),
  (∀ L i, 0 ≤ lam L i ∧ lam L i ≤ 1) →
  (∀ j : ℕ, Filter.Tendsto
    (fun L : ℕ => (∑ i, (lam L i * (1 - lam L i)) ^ (j + 1)) / (L * Real.log L)) Filter.atTop
    (nhds (C * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j))) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    Filter.Tendsto
      (fun L : ℕ => ((Finset.univ.filter (fun i => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ) / (L * Real.log L))
      Filter.atTop (nhds (2 * C * Real.log ((1 - ε) / ε))) := whole


end SphereLib.Internal.Region.AdaptiveMomentCountLaw
