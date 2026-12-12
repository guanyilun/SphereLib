import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.CapWithHolesPlungeLaw.CapWithHolesCountLaw
open Matrix

/-! node CAPHOLESLAW assembled -/

namespace SphereLib.Internal.Region.CapWithHolesPlungeLaw

theorem whole : ∀ (k : ℕ) (c₀ : Fin 3 → ℝ) (Θ₀ : ℝ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ), c₀ ⬝ᵥ c₀ = 1 → (∀ i, c i ⬝ᵥ c i = 1) →
  0 < Θ₀ → Θ₀ < Real.pi → (∀ i, 0 < Θ i) → (∀ i, Real.arccos (c₀ ⬝ᵥ c i) + Θ i < Θ₀) →
  (∀ i j, i ≠ j → Θ i + Θ j < Real.arccos (c i ⬝ᵥ c j)) →
  let Ω : Set (ℝ × ℝ) := {p | Real.cos Θ₀ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c₀ ∧
    ∀ i, SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i < Real.cos (Θ i)}
  let P : ℝ := 2 * Real.pi * Real.sin Θ₀ + ∑ i, 2 * Real.pi * Real.sin (Θ i)
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by first | exact SphereLib.Internal.Region.CapWithHolesPlungeLaw.CapWithHolesCountLaw.main | (apply SphereLib.Internal.Region.CapWithHolesPlungeLaw.CapWithHolesCountLaw.main <;> assumption)

theorem main : ∀ (k : ℕ) (c₀ : Fin 3 → ℝ) (Θ₀ : ℝ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ), c₀ ⬝ᵥ c₀ = 1 → (∀ i, c i ⬝ᵥ c i = 1) →
  0 < Θ₀ → Θ₀ < Real.pi → (∀ i, 0 < Θ i) → (∀ i, Real.arccos (c₀ ⬝ᵥ c i) + Θ i < Θ₀) →
  (∀ i j, i ≠ j → Θ i + Θ j < Real.arccos (c i ⬝ᵥ c j)) →
  let Ω : Set (ℝ × ℝ) := {p | Real.cos Θ₀ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c₀ ∧
    ∀ i, SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i < Real.cos (Θ i)}
  let P : ℝ := 2 * Real.pi * Real.sin Θ₀ + ∑ i, 2 * Real.pi * Real.sin (Θ i)
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := whole


end SphereLib.Internal.Region.CapWithHolesPlungeLaw
