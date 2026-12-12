import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellCertificate
open Matrix

/-! node PGCELLS assembled -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition

theorem whole : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
  let nx : Fin (n + 3) → Fin (n + 3) := finRotate (n + 3)
  let cone : Fin (n + 3) → Set (Fin 3 → ℝ) := fun i => {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v i + t • v (nx i)}
  (∀ i, v i ⬝ᵥ v i = 1) → (∀ i, -1 < v i ⬝ᵥ v (nx i) ∧ v i ⬝ᵥ v (nx i) < 1) →
  (∀ i j, i ≠ j → j ≠ nx i → i ≠ nx j → cone i ∩ cone j = {0}) →
  (∀ i, cone i ∩ cone (nx i) = {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • v (nx i)}) →
  (∀ i, Matrix.det ![q, v i, v (nx i)] ≠ 0) →
  let crosses : (Fin 3 → ℝ) → Fin (n + 3) → Prop := fun x i =>
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) + b • v i + c • v (nx i)
  let Ω : Set (ℝ × ℝ) := {p | Odd (Nat.card {i // crosses (SphereLib.Slepian.toSphere p.1 p.2) i})}
  let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (nx i))
  ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition Ω P 0 τ C := by first | exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellCertificate.main | (apply SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellCertificate.main <;> assumption)

theorem main : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
  let nx : Fin (n + 3) → Fin (n + 3) := finRotate (n + 3)
  let cone : Fin (n + 3) → Set (Fin 3 → ℝ) := fun i => {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v i + t • v (nx i)}
  (∀ i, v i ⬝ᵥ v i = 1) → (∀ i, -1 < v i ⬝ᵥ v (nx i) ∧ v i ⬝ᵥ v (nx i) < 1) →
  (∀ i j, i ≠ j → j ≠ nx i → i ≠ nx j → cone i ∩ cone j = {0}) →
  (∀ i, cone i ∩ cone (nx i) = {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • v (nx i)}) →
  (∀ i, Matrix.det ![q, v i, v (nx i)] ≠ 0) →
  let crosses : (Fin 3 → ℝ) → Fin (n + 3) → Prop := fun x i =>
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) + b • v i + c • v (nx i)
  let Ω : Set (ℝ × ℝ) := {p | Odd (Nat.card {i // crosses (SphereLib.Slepian.toSphere p.1 p.2) i})}
  let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (nx i))
  ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition Ω P 0 τ C := whole


end SphereLib.Internal.Region.PolygonVertexCellCondition
