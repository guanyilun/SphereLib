import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PGCELLS_wholeDefs
import SphereLib.Internal.Region.PGCELLS_whole_pn_layoutDefs
import SphereLib.Internal.Region.POLYCELLS2Defs
open Matrix
open SphereLib.Internal.Region.PGCELLS_wholeDefs
open SphereLib.Internal.Region.PGCELLS_whole_pn_layoutDefs

/-! definitions of blueprint PGCELLS_whole_pn_layout_pn_disj -/

namespace SphereLib.Internal.Region.PGCELLS_whole_pn_layout_pn_disjDefs

/-- Cells of one edge are disjoint. -/
def pdSame (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Region.POLYCELLS2Defs.pgShift n δ σ →
    ∀ i k l, k < SphereLib.Internal.Region.POLYCELLS2Defs.pgCount n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) i → l < SphereLib.Internal.Region.POLYCELLS2Defs.pgCount n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) i → k ≠ l →
      Disjoint (SphereLib.Internal.Region.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) σ i k) (SphereLib.Internal.Region.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) σ i l)

/-- Cells of different edges are disjoint. -/
def pdCross (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Region.POLYCELLS2Defs.pgShift n δ σ →
    ∀ i k j l, k < SphereLib.Internal.Region.POLYCELLS2Defs.pgCount n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) i → l < SphereLib.Internal.Region.POLYCELLS2Defs.pgCount n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) j → i ≠ j →
      Disjoint (SphereLib.Internal.Region.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) σ i k) (SphereLib.Internal.Region.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) σ j l)

/-- Vertex exceptions are disjoint. -/
def pdExc (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Region.POLYCELLS2Defs.pgShift n δ σ →
    ∀ i j, i ≠ j → Disjoint (SphereLib.Internal.Region.POLYCELLS2Defs.pgExc n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) σ i) (SphereLib.Internal.Region.POLYCELLS2Defs.pgExc n v δ (SphereLib.Internal.Region.POLYCELLS2Defs.pgK n v * δ) σ j)


end SphereLib.Internal.Region.PGCELLS_whole_pn_layout_pn_disjDefs
