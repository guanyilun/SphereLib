import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.StrictVertexNormalPositivity
import SphereLib.Internal.Region.ConvexPolygonCellCondition.ArcInteriorDotBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FarArcMarginBound
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! node POLYCELLS2_pl_core_pc_far assembled -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.NonadjacentSideSeparation

theorem fa_strict :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j m : Fin (n + 3)), m ≠ j → m ≠ finRotate (n + 3) j → 0 < pgNrm n v j ⬝ᵥ v m := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.StrictVertexNormalPositivity.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.StrictVertexNormalPositivity.main <;> assumption)

theorem fa_arc :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i j : Fin (n + 3)) (s : ℝ), 0 ≤ s → s ≤ pgLen n v i →
      min (pgNrm n v j ⬝ᵥ v i) (pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i)) ≤ pgNrm n v j ⬝ᵥ pgPt n v i s := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.ArcInteriorDotBound.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.ArcInteriorDotBound.main <;> assumption)

theorem fa_assemble :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j m : Fin (n + 3)), m ≠ j → m ≠ finRotate (n + 3) j → 0 < pgNrm n v j ⬝ᵥ v m) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i j : Fin (n + 3)) (s : ℝ), 0 ≤ s → s ≤ pgLen n v i →
      min (pgNrm n v j ⬝ᵥ v i) (pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i)) ≤ pgNrm n v j ⬝ᵥ pgPt n v i s) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i j : Fin (n + 3)) (s h : ℝ),
      j ≠ i → j ≠ (finRotate (n + 3)).symm i → j ≠ finRotate (n + 3) i →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
        pgNrm n v j ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.FarArcMarginBound.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.FarArcMarginBound.main <;> assumption)

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i j : Fin (n + 3)) (s h : ℝ),
      j ≠ i → j ≠ (finRotate (n + 3)).symm i → j ≠ finRotate (n + 3) i →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
        pgNrm n v j ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) :=
  fa_assemble fa_strict fa_arc


end SphereLib.Internal.Region.ConvexPolygonCellCondition.NonadjacentSideSeparation
