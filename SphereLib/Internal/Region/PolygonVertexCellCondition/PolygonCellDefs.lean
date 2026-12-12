import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
open Matrix

/-! definitions of blueprint PGCELLS_whole -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs

/-- A cell layout of `Ω` at every small scale with exact masks, whose short separated pairs all start near one of
`N = O(1/δ)` feet (the form `pg_split` turns into the pair budget). -/
def pnLayoutFeet (Ω : Set (ℝ × ℝ)) (P : ℝ) : Prop :=
  ∃ τ C : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ →
  ∃ (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ)) (U : Fin m → Matrix (Fin 3) (Fin 3) ℝ) (exc : Fin e → Set (ℝ × ℝ))
  (N : ℕ) (p : Fin N → ℝ × ℝ),
  (∀ i, MeasurableSet (cell i)) ∧ (∀ i, MeasurableSet (exc i)) ∧
  Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧ Pairwise (fun i j => Disjoint (exc i) (exc j)) ∧
  (∀ i j, Disjoint (cell i) (exc j)) ∧
  (∀ i, U i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
  |(m : ℝ) - P / δ| ≤ C ∧ (e : ℝ) ≤ C ∧ (∀ i, SphereLib.Slepian.regionArea (exc i) ≤ C * δ ^ 2) ∧
  (∀ i, SphereLib.Slepian.regionArea (symmDiff (Ω ∩ cell i) (SphereLib.Slepian.rotCell δ 1 (U i))) +
      SphereLib.Slepian.regionArea (symmDiff (Ωᶜ ∩ cell i) (SphereLib.Slepian.rotCell δ (-1) (U i))) ≤ 0) ∧
  (N : ℝ) ≤ C / δ ∧ (∀ k, 0 < (p k).1 ∧ (p k).1 < Real.pi) ∧
  (∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
    SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
    ¬ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)) →
    ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ')

/-- As `pnLayoutFeet`, with the pointwise pair clause only for points off finitely many planes through the origin
(normals `w j`).  The planes form a null set, so the cell condition still follows; the parity definition of a
polygon is wrong on some of them (the fan apex and the spokes through the vertices). -/
def pnLayoutFeetG (Ω : Set (ℝ × ℝ)) (P : ℝ) : Prop :=
  ∃ (M : ℕ) (w : Fin M → Fin 3 → ℝ) (τ C : ℝ), (∀ j, w j ≠ 0) ∧ 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ →
  ∃ (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ)) (U : Fin m → Matrix (Fin 3) (Fin 3) ℝ) (exc : Fin e → Set (ℝ × ℝ))
  (N : ℕ) (p : Fin N → ℝ × ℝ),
  (∀ i, MeasurableSet (cell i)) ∧ (∀ i, MeasurableSet (exc i)) ∧
  Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧ Pairwise (fun i j => Disjoint (exc i) (exc j)) ∧
  (∀ i j, Disjoint (cell i) (exc j)) ∧
  (∀ i, U i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
  |(m : ℝ) - P / δ| ≤ C ∧ (e : ℝ) ≤ C ∧ (∀ i, SphereLib.Slepian.regionArea (exc i) ≤ C * δ ^ 2) ∧
  (∀ i, SphereLib.Slepian.regionArea (symmDiff (Ω ∩ cell i) (SphereLib.Slepian.rotCell δ 1 (U i))) +
      SphereLib.Slepian.regionArea (symmDiff (Ωᶜ ∩ cell i) (SphereLib.Slepian.rotCell δ (-1) (U i))) ≤ 0) ∧
  (N : ℝ) ≤ C / δ ∧ (∀ k, 0 < (p k).1 ∧ (p k).1 < Real.pi) ∧
  (∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
    (∀ j, w j ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≠ 0) → (∀ j, w j ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' ≠ 0) →
    (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
    SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
    ¬ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)) →
    ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ')


end SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
