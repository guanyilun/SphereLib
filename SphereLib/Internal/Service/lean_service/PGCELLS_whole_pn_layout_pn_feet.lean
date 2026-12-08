import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feetDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_frame
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_cross
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_sep
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_rest
import SphereLib.Internal.Service.lean_service.POLYCELLS2Defs
open Matrix
open SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs
open SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs
open SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feetDefs

/-! node PGCELLS_whole_pn_layout_pn_feet assembled -/

namespace SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet

theorem pf_frame :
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
    SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plFrame n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_frame.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_frame.main <;> assumption)

theorem pf_cross :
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
    pfCrossG n v q Ω := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_cross.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_cross.main <;> assumption)

theorem pf_sep :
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
    pfSep n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_sep.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_sep.main <;> assumption)

theorem pf_rest :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)), (∀ i, v i ⬝ᵥ v i = 1) →
    (∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1) →
    SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plFrame n v → pfCrossG n v q Ω → pfSep n v → pnFeetG n v q Ω := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_rest.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet_pf_rest.main <;> assumption)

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
    pnFeetG n v q Ω := by
  intro n v q nx cone h1 h2 h3 h4 h5 crosses Ω P
  exact pf_rest n v q Ω h1 h2 (pf_frame n v q h1 h2 h3 h4 h5)
    (pf_cross n v q h1 h2 h3 h4 h5) (pf_sep n v q h1 h2 h3 h4 h5)




end SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet
