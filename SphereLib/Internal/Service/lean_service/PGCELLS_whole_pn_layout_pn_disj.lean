import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disjDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_same
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_exc
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_cross
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_glue
import SphereLib.Internal.Service.lean_service.POLYCELLS2Defs
open Matrix
open SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs
open SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs
open SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disjDefs

/-! node PGCELLS_whole_pn_layout_pn_disj assembled -/

namespace SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj

theorem pd_same :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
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
    pdSame n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_same.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_same.main <;> assumption)

theorem pd_cross :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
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
    pdCross n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_cross.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_cross.main <;> assumption)

theorem pd_exc :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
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
    pdExc n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_exc.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_exc.main <;> assumption)

theorem pd_glue :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pdSame n v → pdCross n v → pdExc n v → SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plDisj n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_glue.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_glue.main <;> assumption)

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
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
    SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plDisj n v := by
  intro n v q nx cone h1 h2 h3 h4 h5 crosses Ω P
  exact pd_glue n v (pd_same n v q h1 h2 h3 h4 h5) (pd_cross n v q h1 h2 h3 h4 h5) (pd_exc n v q h1 h2 h3 h4 h5)




end SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj
