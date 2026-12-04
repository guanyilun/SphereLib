import Mathlib
import SphereLib.Slepian.RegionShells

/-!
# Boundary cells: the cell hypothesis of the general plunge law

A region `Ω` (coordinates `(θ, φ)`) satisfies the cell hypothesis with perimeter `P`, curvature `κ`, scale bound `τ` and
constant `C` if at every scale `0 < δ < τ` its boundary region can be cut into about `P/δ` regular cells and a bounded
number of small exceptional cells, such that

* each regular cell's parts inside and outside `Ω` are, up to area `C κ δ³`, a rotation of the two halves of one
  reference cell straddling the equator (width `δ` along it, depth `δ` on each side), and
* the pairs of points on opposite sides of the boundary that the cells separate (or that lie outside every cell) carry
  little weight: for a radial test function `g`, at most `(C P/δ) ∫₀^π g(u) u² sin u du`.

A cap satisfies it with `P = 2π sin Θ` and `κ = |cot Θ|`; the hemisphere with `κ = 0`.  This is the curve-free form of the
geometry the proof uses.  Not imported by the root module.
-/

namespace SphereLib.Slepian

/-- The point of the unit sphere with colatitude `θ` and longitude `φ`. -/
noncomputable def toSphere (θ φ : ℝ) : Fin 3 → ℝ := ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The area of a set of coordinates, `∫∫_A sin θ dθ dφ` over `[0, π] × [0, 2π]`. -/
noncomputable def regionArea (A : Set (ℝ × ℝ)) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), A.indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ

/-- The reference cell of size `δ` on side `s = 1` (north, latitude in `(0, δ)`) or `s = -1` (south) of the equator,
longitude in `(-δ/2, δ/2)`, as a set of points of `ℝ³`. -/
def refCell (δ s : ℝ) : Set (Fin 3 → ℝ) :=
  {x | |Real.arctan (x 1 / x 0)| < δ / 2 ∧ 0 < x 0 ∧ 0 < s * Real.arcsin (x 2) ∧ s * Real.arcsin (x 2) < δ}

/-- The reference cell rotated by `U`, as a set of coordinates: the points `p` with `Uᵀ p` in the reference cell. -/
def rotCell (δ s : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) : Set (ℝ × ℝ) :=
  {p | Matrix.mulVec U.transpose (toSphere p.1 p.2) ∈ refCell δ s}

open Classical in
/-- The cell hypothesis G3' (see the module docstring). -/
noncomputable def cellCondition (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < τ → ∀ g : ℝ → ℝ, Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
    ∃ (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ)) (U : Fin m → Matrix (Fin 3) (Fin 3) ℝ) (exc : Fin e → Set (ℝ × ℝ)),
      (∀ i, MeasurableSet (cell i)) ∧ (∀ i, MeasurableSet (exc i)) ∧
      Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧ Pairwise (fun i j => Disjoint (exc i) (exc j)) ∧
      (∀ i j, Disjoint (cell i) (exc j)) ∧
      (∀ i, U i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      |(m : ℝ) - P / δ| ≤ C ∧ (e : ℝ) ≤ C ∧ (∀ i, regionArea (exc i) ≤ C * δ ^ 2) ∧
      (∀ i, regionArea (symmDiff (Ω ∩ cell i) (rotCell δ 1 (U i))) +
          regionArea (symmDiff (Ωᶜ ∩ cell i) (rotCell δ (-1) (U i))) ≤ C * κ * δ ^ 3) ∧
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
            (if (∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i) then 0 else 1) *
            g (sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
        C * P / δ * ∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u

end SphereLib.Slepian
