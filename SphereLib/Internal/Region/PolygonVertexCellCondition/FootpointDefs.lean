import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs

/-! definitions of blueprint PGCELLS_whole_pn_layout_pn_feet -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs

/-- Every pair across `Ω` starts within its own length of a point of some edge arc. -/
def pfCross (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ θ φ θ' φ' : ℝ, (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
    ∃ i s, 0 ≤ s ∧ s ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i ∧
      Real.arccos (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ SphereLib.Slepian.sphereDist θ φ θ' φ'

/-- Points of a cell of edge `i` are more than `δ/2` from every other edge arc. -/
def pfSep (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgShift n δ σ →
    ∀ i k, k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i → ∀ θ φ : ℝ, (θ, φ) ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k →
      ∀ j, j ≠ i → ∀ s, 0 ≤ s → s ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v j →
        δ / 2 < Real.arccos (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s ⬝ᵥ SphereLib.Slepian.toSphere θ φ)

/-- As `pfCross`, for points off the planes through `q` and each vertex (`pfCross` itself is false: the parity
region misses the fan apex `-q` and the spokes through the vertices). -/
def pfCrossG (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ θ φ θ' φ' : ℝ, (∀ j, Matrix.det ![q, v j, SphereLib.Slepian.toSphere θ φ] ≠ 0) →
    (∀ j, Matrix.det ![q, v j, SphereLib.Slepian.toSphere θ' φ'] ≠ 0) → (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
    ∃ i s, 0 ≤ s ∧ s ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i ∧
      Real.arccos (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ SphereLib.Slepian.sphereDist θ φ θ' φ'


end SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs
