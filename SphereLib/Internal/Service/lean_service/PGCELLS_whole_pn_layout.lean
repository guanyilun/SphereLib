import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_frame
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_count
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_pole
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_assemble
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_orient
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_rev
import SphereLib.Internal.Service.lean_service.POLYCELLS2Defs
open Matrix
open SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs
open SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs

/-! node PGCELLS_whole_pn_layout assembled -/

namespace SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout

theorem pn_frame :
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
    SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plFrame n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_frame.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_frame.main <;> assumption)

theorem pn_count :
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
    SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plCount n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_count.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_count.main <;> assumption)

theorem pn_pole :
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
    SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plPole n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_pole.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_pole.main <;> assumption)

theorem pn_disj :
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
    SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plDisj n v := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj.main <;> assumption)

theorem pn_orient :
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
    pnMask n v Ω ∨ pnMask n (pnRev n v) Ω := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_orient.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_orient.main <;> assumption)

theorem pn_feet :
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
    pnFeetG n v q Ω := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_feet.main <;> assumption)

theorem pn_rev :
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
    (let w := pnRev n v
     let cone' : Fin (n + 3) → Set (Fin 3 → ℝ) := fun i => {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • w i + t • w (nx i)}
     (∀ i, w i ⬝ᵥ w i = 1) ∧ (∀ i, -1 < w i ⬝ᵥ w (nx i) ∧ w i ⬝ᵥ w (nx i) < 1) ∧
     (∀ i j, i ≠ j → j ≠ nx i → i ≠ nx j → cone' i ∩ cone' j = {0}) ∧
     (∀ i, cone' i ∩ cone' (nx i) = {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • w (nx i)}) ∧
     (∀ i, Matrix.det ![q, w i, w (nx i)] ≠ 0) ∧
     {p : ℝ × ℝ | Odd (Nat.card {i // ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        SphereLib.Slepian.toSphere p.1 p.2 = a • (-q) + b • w i + c • w (nx i)})} = Ω ∧
     ∑ i, Real.arccos (w i ⬝ᵥ w (nx i)) = P) := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_rev.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_rev.main <;> assumption)

theorem pn_assemble :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)), (∀ i, v i ⬝ᵥ v i = 1) →
    (∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1) →
    (∀ i, Matrix.det ![q, v i, v (finRotate (n + 3) i)] ≠ 0) →
    SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plFrame n v → pnMask n v Ω → SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plDisj n v → pnFeetG n v q Ω → SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plCount n v → SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plPole n v →
    pnLayoutFeetG Ω (∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))) := by first | exact SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_assemble.main | (apply SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_assemble.main <;> assumption)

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
    pnLayoutFeetG Ω P := by
  intro n v q nx cone h1 h2 h3 h4 h5 crosses Ω P
  have hR := pn_rev n v q h1 h2 h3 h4 h5
  rcases pn_orient n v q h1 h2 h3 h4 h5 with hm | hm
  · exact pn_assemble n v q Ω h1 h2 h5 (pn_frame n v q h1 h2 h3 h4 h5) hm
      (pn_disj n v q h1 h2 h3 h4 h5) (pn_feet n v q h1 h2 h3 h4 h5) (pn_count n v q h1 h2 h3 h4 h5)
      (pn_pole n v q h1 h2 h3 h4 h5)
  · obtain ⟨g1, g2, g3, g4, g5, hΩ, hP⟩ := hR
    have key := pn_assemble n (pnRev n v) q Ω g1 g2 g5 (pn_frame n (pnRev n v) q g1 g2 g3 g4 g5) hm
      (pn_disj n (pnRev n v) q g1 g2 g3 g4 g5)
      ((congrArg (fun S => pnFeetG n (pnRev n v) q S) hΩ).mp (pn_feet n (pnRev n v) q g1 g2 g3 g4 g5))
      (pn_count n (pnRev n v) q g1 g2 g3 g4 g5)
      (pn_pole n (pnRev n v) q g1 g2 g3 g4 g5)
    rw [show (∑ i, Real.arccos (pnRev n v i ⬝ᵥ pnRev n v (finRotate (n + 3) i))) = P from hP] at key
    exact key




end SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout
