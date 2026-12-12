import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
open Matrix

/-! definitions of blueprint POLYCELLS2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! Layout of a convex spherical polygon at scale `δ`: edge frames, cells along each edge, one exceptional set per vertex,
and the feet (cell ends on the edges).  Vertices `v : Fin (n + 3) → Fin 3 → ℝ`, edge `i` from `v i` to
`v (finRotate (n + 3) i)`. -/

/-- The unit normal of edge `i` (pointing into the polygon). -/
noncomputable def pgNrm (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) : Fin 3 → ℝ :=
  (Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ crossProduct (v i) (v (finRotate (n + 3) i))))⁻¹ •
    crossProduct (v i) (v (finRotate (n + 3) i))

/-- The unit tangent of edge `i` at its start `v i`, pointing along the edge. -/
noncomputable def pgTng (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) : Fin 3 → ℝ :=
  crossProduct (pgNrm n v i) (v i)

/-- The length of edge `i`. -/
noncomputable def pgLen (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) : ℝ :=
  Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))

/-- The point of edge `i`'s great circle at arclength `s` from `v i`. -/
noncomputable def pgPt (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (s : ℝ) : Fin 3 → ℝ :=
  Real.cos s • v i + Real.sin s • pgTng n v i

/-- The rotation whose columns are the edge point at arclength `c`, the edge direction there, and the normal. -/
noncomputable def pgFrame (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r col => (![pgPt n v i c, -Real.sin c • v i + Real.cos c • pgTng n v i, pgNrm n v i] col) r

/-- The number of cells on edge `i`. -/
noncomputable def pgCount (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (i : Fin (n + 3)) : ℕ :=
  Nat.floor ((pgLen n v i - 2 * R) / δ)

/-- Where the cells of edge `i` start: the leftover length is split between the two ends, plus a shift `σ i` that keeps
the feet off the coordinate poles. -/
noncomputable def pgStart (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) : ℝ :=
  (pgLen n v i - (pgCount n v δ R i : ℝ) * δ) / 2 + σ i

/-- Cell `k` of edge `i`: arclength in `[start + kδ, start + (k+1)δ)`, height `|h| < δ`, measured in the frame centred on
the cell (so the edge arc itself is inside the cell). -/
noncomputable def pgCell (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3))
    (k : ℕ) : Set (ℝ × ℝ) :=
  {p | let y := (pgFrame n v i (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)).transpose *ᵥ
          SphereLib.Slepian.toSphere p.1 p.2
       0 < y 0 ∧ -(δ / 2) ≤ Real.arctan (y 1 / y 0) ∧ Real.arctan (y 1 / y 0) < δ / 2 ∧ |Real.arcsin (y 2)| < δ}

/-- The exceptional set of vertex `i`: the open ball of radius `R + 2δ` about `v i`, minus every cell. -/
noncomputable def pgExc (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) :
    Set (ℝ × ℝ) :=
  {p | Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < R + 2 * δ} \
    ⋃ (j : Fin (n + 3)) (k : ℕ) (_ : k < pgCount n v δ R j), pgCell n v δ R σ j k

/-- The hypotheses of a convex spherical polygon (as in POLYCELLS2). -/
def pgPoly (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  Function.Injective v ∧ (∀ i, v i ⬝ᵥ v i = 1) ∧
  (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) ∧
  (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) ∧
  (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i)

/-- The polygon. -/
def pgOmega (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}

/-- The vertex-ball radius in units of `δ`: `2 + Σ 1/sin(αᵢ/2)`, `αᵢ = π − (angle between the normals of the two
edges at vertex i)` the interior angle. -/
noncomputable def pgK (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : ℝ :=
  2 + ∑ i, 1 / Real.sin ((Real.pi - Real.arccos (pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ pgNrm n v i)) / 2)

/-- The centre of cell `k` of edge `i` (arclength from `v i`). -/
noncomputable def pgCentre (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3))
    (k : ℕ) : ℝ :=
  pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ

/-- Admissible shifts: `0 ≤ σ i ≤ δ/4`. -/
def pgShift (n : ℕ) (δ : ℝ) (σ : Fin (n + 3) → ℝ) : Prop := ∀ i, 0 ≤ σ i ∧ σ i ≤ δ / 4

/-- (G2) every cell frame is a rotation. -/
def plFrame (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∀ i c, pgFrame n v i c ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- (G1, G5) the masks are exact: inside each cell the polygon is the half-plane of its edge, up to null arcs. -/
def plMask (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ → ∀ i k, k < pgCount n v δ (pgK n v * δ) i →
    SphereLib.Slepian.regionArea (symmDiff (pgOmega n v ∩ pgCell n v δ (pgK n v * δ) σ i k)
        (SphereLib.Slepian.rotCell δ 1 (pgFrame n v i (pgCentre n v δ σ i k)))) +
      SphereLib.Slepian.regionArea (symmDiff ((pgOmega n v)ᶜ ∩ pgCell n v δ (pgK n v * δ) σ i k)
        (SphereLib.Slepian.rotCell δ (-1) (pgFrame n v i (pgCentre n v δ σ i k)))) ≤ 0

/-- (G3) cells are pairwise disjoint, and so are the vertex exceptions. -/
def plDisj (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ →
    (∀ i k j l, k < pgCount n v δ (pgK n v * δ) i → l < pgCount n v δ (pgK n v * δ) j → (i, k) ≠ (j, l) →
      Disjoint (pgCell n v δ (pgK n v * δ) σ i k) (pgCell n v δ (pgK n v * δ) σ j l)) ∧
    (∀ i j, i ≠ j → Disjoint (pgExc n v δ (pgK n v * δ) σ i) (pgExc n v δ (pgK n v * δ) σ j))

/-- (G4) every short crossing pair that no cell and no exception holds starts within three times its length of a foot
`pgPt n v i (start + kδ)`, `k ≤ count`. -/
def plFeet (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ →
    ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
      ¬ ((∃ i k, k < pgCount n v δ (pgK n v * δ) i ∧ (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k ∧
            (θ', φ') ∈ pgCell n v δ (pgK n v * δ) σ i k) ∨
         (∃ i, (θ, φ) ∈ pgExc n v δ (pgK n v * δ) σ i ∧ (θ', φ') ∈ pgExc n v δ (pgK n v * δ) σ i)) →
      ∃ i k, k ≤ pgCount n v δ (pgK n v * δ) i ∧
        Real.arccos (pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ
          SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ'

/-- Counts: the number of cells is `P/δ + O(1)`, the exceptions have area `O(δ²)`, there are `O(1/δ)` feet. -/
def plCount (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ C τ₀ : ℝ, 0 < τ₀ ∧ ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ →
    |((∑ i, pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) - (∑ i, pgLen n v i) / δ| ≤ C ∧
    (∀ i, SphereLib.Slepian.regionArea (pgExc n v δ (pgK n v * δ) σ i) ≤ C * δ ^ 2) ∧
    ((∑ i, (pgCount n v δ (pgK n v * δ) i + 1) : ℕ) : ℝ) ≤ C / δ

/-- Pole avoidance: some admissible shift keeps every foot off the two coordinate poles. -/
def plPole (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∃ σ, pgShift n δ σ ∧ ∀ i k, k ≤ pgCount n v δ (pgK n v * δ) i →
    |pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) 2| < 1

/-- (G0) In every cell the cell's own edge is the nearest edge, with sign: its inward normal pairs with the point less
than every other edge's normal does. -/
def plCore (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ → ∀ i k, k < pgCount n v δ (pgK n v * δ) i →
    ∀ θ φ : ℝ, (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k → ∀ j, j ≠ i →
      pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ < pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ φ


end SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
