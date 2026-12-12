import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PreviousVertexNormalFormula
import SphereLib.Internal.Region.ConvexPolygonCellCondition.NextVertexNormalFormula
import SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideScalarBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentNormalDecomposition
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! node POLYCELLS2_pl_core_pc_adj assembled -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideNormalEstimate

theorem aa_prev :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i : Fin (n + 3)), ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v ((finRotate (n + 3)).symm i) = Real.cos ε • pgNrm n v i + Real.sin ε • pgTng n v i ∧ 1 + Real.cos (ε / 2) ≤ (pgK n v - 1) * Real.cos (ε / 2) := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PreviousVertexNormalFormula.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.PreviousVertexNormalFormula.main <;> assumption)

theorem aa_next :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i : Fin (n + 3)), ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v (finRotate (n + 3) i) = Real.cos ε • pgNrm n v i -
        Real.sin ε • (-Real.sin (pgLen n v i) • v i + Real.cos (pgLen n v i) • pgTng n v i) ∧ 1 + Real.cos (ε / 2) ≤ (pgK n v - 1) * Real.cos (ε / 2) := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.NextVertexNormalFormula.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.NextVertexNormalFormula.main <;> assumption)

theorem aa_scalar :
    ∀ (ε K : ℝ), 0 < ε → ε < Real.pi → 1 + Real.cos (ε / 2) ≤ (K - 1) * Real.cos (ε / 2) →
      ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ s h : ℝ, (K - 1) * δ ≤ s → s ≤ Real.pi - (K - 1) * δ → |h| < δ →
        0 < Real.cos h * Real.sin s * Real.sin ε - Real.sin h * (1 - Real.cos ε) := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideScalarBound.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideScalarBound.main <;> assumption)

theorem aa_assemble :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i : Fin (n + 3)), ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v ((finRotate (n + 3)).symm i) = Real.cos ε • pgNrm n v i + Real.sin ε • pgTng n v i ∧ 1 + Real.cos (ε / 2) ≤ (pgK n v - 1) * Real.cos (ε / 2)) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i : Fin (n + 3)), ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v (finRotate (n + 3) i) = Real.cos ε • pgNrm n v i -
        Real.sin ε • (-Real.sin (pgLen n v i) • v i + Real.cos (pgLen n v i) • pgTng n v i) ∧ 1 + Real.cos (ε / 2) ≤ (pgK n v - 1) * Real.cos (ε / 2)) →
    (∀ (ε K : ℝ), 0 < ε → ε < Real.pi → 1 + Real.cos (ε / 2) ≤ (K - 1) * Real.cos (ε / 2) →
      ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ s h : ℝ, (K - 1) * δ ≤ s → s ≤ Real.pi - (K - 1) * δ → |h| < δ →
        0 < Real.cos h * Real.sin s * Real.sin ε - Real.sin h * (1 - Real.cos ε)) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i : Fin (n + 3)) (s h : ℝ),
      (pgK n v - 1) * δ ≤ s → s ≤ pgLen n v i - (pgK n v - 1) * δ → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) ∧
        pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v (finRotate (n + 3) i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentNormalDecomposition.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentNormalDecomposition.main <;> assumption)

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i : Fin (n + 3)) (s h : ℝ),
      (pgK n v - 1) * δ ≤ s → s ≤ pgLen n v i - (pgK n v - 1) * δ → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) ∧
        pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v (finRotate (n + 3) i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) :=
  aa_assemble aa_prev aa_next aa_scalar


end SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideNormalEstimate
