import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellAreaCount
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonPoleGeometry
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonFootpointCover
import SphereLib.Internal.Region.PolygonVertexCellCondition.CellCoverAndDisjointness
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonOrientationDensity
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs

/-! node PGCELLS_whole_pn_layout assembled -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonSideCellLayout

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
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plFrame n v := by first | exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.main | (apply SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.main <;> assumption)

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
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plCount n v := by first | exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellAreaCount.main | (apply SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellAreaCount.main <;> assumption)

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
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plPole n v := by first | exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonPoleGeometry.main | (apply SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonPoleGeometry.main <;> assumption)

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
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plDisj n v := by first | exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDisjointness.main | (apply SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDisjointness.main <;> assumption)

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
    pnMask n v Ω ∨ pnMask n (pnRev n v) Ω := by first | exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonOrientationDensity.main | (apply SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonOrientationDensity.main <;> assumption)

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
    pnFeetG n v q Ω := by first | exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonFootpointCover.main | (apply SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonFootpointCover.main <;> assumption)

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
     ∑ i, Real.arccos (w i ⬝ᵥ w (nx i)) = P) := by first | exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.main | (apply SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.main <;> assumption)

theorem pn_assemble :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)), (∀ i, v i ⬝ᵥ v i = 1) →
    (∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1) →
    (∀ i, Matrix.det ![q, v i, v (finRotate (n + 3) i)] ≠ 0) →
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plFrame n v → pnMask n v Ω → SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plDisj n v → pnFeetG n v q Ω → SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plCount n v → SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plPole n v →
    pnLayoutFeetG Ω (∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))) := by first | exact SphereLib.Internal.Region.PolygonVertexCellCondition.CellCoverAndDisjointness.main | (apply SphereLib.Internal.Region.PolygonVertexCellCondition.CellCoverAndDisjointness.main <;> assumption)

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




end SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonSideCellLayout
