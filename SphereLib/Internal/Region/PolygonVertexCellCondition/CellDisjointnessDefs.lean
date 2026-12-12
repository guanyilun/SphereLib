import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs

/-! definitions of blueprint PGCELLS_whole_pn_layout_pn_disj -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs

/-- Cells of one edge are disjoint. -/
def pdSame (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgShift n δ σ →
    ∀ i k l, k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i → l < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i → k ≠ l →
      Disjoint (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i l)

/-- Cells of different edges are disjoint. -/
def pdCross (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgShift n δ σ →
    ∀ i k j l, k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i → l < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) j → i ≠ j →
      Disjoint (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ j l)

/-- Vertex exceptions are disjoint. -/
def pdExc (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgShift n δ σ →
    ∀ i j, i ≠ j → Disjoint (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ j)


end SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs
