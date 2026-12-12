import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.SingleEdgeCrossingBound
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
open Matrix
open SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs

/-! node PGCROSS2 assembled -/

namespace SphereLib.Internal.Crossing.PolygonEdgeCrossingBound

theorem pg_edge : ∀ (v w : Fin 3 → ℝ), v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 → -1 < v ⬝ᵥ w → v ⬝ᵥ w < 1 →
    ∀ g : ℝ → ℝ, Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
    pgEvent (pgHit v w) g ≤ 8 * Real.arccos (v ⬝ᵥ w) * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.SingleEdgeCrossingBound.main

theorem pg_assemble : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
    (∀ i, Matrix.det ![q, v i, v (finRotate (n + 3) i)] ≠ 0) →
    (∀ i (g : ℝ → ℝ), Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
      pgEvent (pgHit (v i) (v (finRotate (n + 3) i))) g ≤
        8 * Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) →
    SphereLib.Slepian.crossingBound
      {p : ℝ × ℝ | Odd (Nat.card {i // ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        SphereLib.Slepian.toSphere p.1 p.2 = a • (-q) + b • v i + c • v (finRotate (n + 3) i)})}
      (∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))) := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.main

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
      SphereLib.Slepian.crossingBound Ω P
 := by
  intro n v q nx cone hunit hdot _ _ hq crosses Ω P
  exact pg_assemble n v q hq (fun i => pg_edge (v i) (v (nx i)) (hunit i) (hunit (nx i)) (hdot i).1 (hdot i).2)


end SphereLib.Internal.Crossing.PolygonEdgeCrossingBound
