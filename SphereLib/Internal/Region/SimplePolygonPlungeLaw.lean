import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.SimplePolygonPlungeLaw.SimplePolygonCountLaw
open Matrix

/-! node POLYLAW2 assembled -/

namespace SphereLib.Internal.Region.SimplePolygonPlungeLaw

theorem whole : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), Function.Injective v → (∀ i, v i ⬝ᵥ v i = 1) →
  (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) →
  (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) →
  (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) →
  let Ω : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}
  let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by first | exact SphereLib.Internal.Region.SimplePolygonPlungeLaw.SimplePolygonCountLaw.main | (apply SphereLib.Internal.Region.SimplePolygonPlungeLaw.SimplePolygonCountLaw.main <;> assumption)

theorem main : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), Function.Injective v → (∀ i, v i ⬝ᵥ v i = 1) →
  (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) →
  (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) →
  (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) →
  let Ω : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}
  let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := whole


end SphereLib.Internal.Region.SimplePolygonPlungeLaw
