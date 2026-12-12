import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates
import SphereLib.Internal.Region.ConvexPolygonCellCondition.CellIndexRange
import SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideNormalEstimate
import SphereLib.Internal.Region.ConvexPolygonCellCondition.NonadjacentSideSeparation
import SphereLib.Internal.Region.ConvexPolygonCellCondition.BoundaryCoreCombination
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! node POLYCELLS2_pl_core assembled -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonBoundaryCoreCondition

theorem pc_frame :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v →
    ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ) (θ φ : ℝ), 0 < δ →
      (θ, φ) ∈ pgCell n v δ R σ i k →
      ∃ s h : ℝ, |s - (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 ∧ |h| < δ ∧
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.main <;> assumption)

theorem pc_range :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∀ (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ), 0 < δ → pgShift n δ σ →
      k < pgCount n v δ (pgK n v * δ) i →
      (pgK n v - 1) * δ ≤ pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ ∧
        pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1) * δ ≤ pgLen n v i - (pgK n v - 1) * δ := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.CellIndexRange.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.CellIndexRange.main <;> assumption)

theorem pc_adj :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i : Fin (n + 3)) (s h : ℝ),
      (pgK n v - 1) * δ ≤ s → s ≤ pgLen n v i - (pgK n v - 1) * δ → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) ∧
        pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v (finRotate (n + 3) i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideNormalEstimate.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideNormalEstimate.main <;> assumption)

theorem pc_far :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i j : Fin (n + 3)) (s h : ℝ),
      j ≠ i → j ≠ (finRotate (n + 3)).symm i → j ≠ finRotate (n + 3) i →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
        pgNrm n v j ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.NonadjacentSideSeparation.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.NonadjacentSideSeparation.main <;> assumption)

theorem pc_assemble :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v →
      ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ) (θ φ : ℝ), 0 < δ →
        (θ, φ) ∈ pgCell n v δ R σ i k →
        ∃ s h : ℝ, |s - (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 ∧ |h| < δ ∧
          SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∀ (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ), 0 < δ → pgShift n δ σ →
        k < pgCount n v δ (pgK n v * δ) i →
        (pgK n v - 1) * δ ≤ pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ ∧
          pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1) * δ ≤ pgLen n v i - (pgK n v - 1) * δ) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i : Fin (n + 3)) (s h : ℝ),
        (pgK n v - 1) * δ ≤ s → s ≤ pgLen n v i - (pgK n v - 1) * δ → |h| < δ →
        pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
            pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) ∧
          pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
            pgNrm n v (finRotate (n + 3) i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i)) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i j : Fin (n + 3)) (s h : ℝ),
        j ≠ i → j ≠ (finRotate (n + 3)).symm i → j ≠ finRotate (n + 3) i →
        0 ≤ s → s ≤ pgLen n v i → |h| < δ →
        pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v j ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i)) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.BoundaryCoreCombination.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.BoundaryCoreCombination.main <;> assumption)

theorem main : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v :=
  pc_assemble SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame.main pc_frame pc_range pc_adj pc_far


end SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonBoundaryCoreCondition
