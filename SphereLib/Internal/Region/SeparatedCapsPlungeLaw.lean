import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw
open Matrix

/-! node SEPCAPSLAW assembled -/

namespace SphereLib.Internal.Region.SeparatedCapsPlungeLaw

theorem whole : ∀ (k : ℕ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ), 0 < k → (∀ i, c i ⬝ᵥ c i = 1) →
  (∀ i, 0 < Θ i ∧ Θ i < Real.pi) → (∀ i j, i ≠ j → Θ i + Θ j < Real.arccos (c i ⬝ᵥ c j)) →
  let Ω : Set (ℝ × ℝ) := {p | ∃ i, Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i}
  let P : ℝ := ∑ i, 2 * Real.pi * Real.sin (Θ i)
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by first | exact SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw.main | (apply SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw.main <;> assumption)

theorem main : ∀ (k : ℕ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ), 0 < k → (∀ i, c i ⬝ᵥ c i = 1) →
  (∀ i, 0 < Θ i ∧ Θ i < Real.pi) → (∀ i j, i ≠ j → Θ i + Θ j < Real.arccos (c i ⬝ᵥ c j)) →
  let Ω : Set (ℝ × ℝ) := {p | ∃ i, Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i}
  let P : ℝ := ∑ i, 2 * Real.pi * Real.sin (Θ i)
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := whole


end SphereLib.Internal.Region.SeparatedCapsPlungeLaw
