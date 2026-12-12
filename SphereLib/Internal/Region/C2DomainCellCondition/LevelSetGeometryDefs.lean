import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs

/-- Geodesic distance between unit vectors. -/
noncomputable def c2gd (x y : Fin 3 → ℝ) : ℝ := Real.arccos (x ⬝ᵥ y)

/-- The gradient of `f` at `x` as a vector. -/
noncomputable def c2Grad (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => fderiv ℝ f x (Pi.single i 1)

/-- The unit tangential gradient of `f` at the unit vector `x` (the inward normal of `{f ≥ 0}` on its boundary). -/
noncomputable def c2Nrm (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt ((c2Grad f x - (c2Grad f x ⬝ᵥ x) • x) ⬝ᵥ (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x)))⁻¹ •
    (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x)

/-- The frame at `x` with columns `x` (cell centre), `n × x` (along the boundary) and `n` (inward normal). -/
noncomputable def c2Frame (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![x, crossProduct (c2Nrm f x) x, c2Nrm f x] j i

/-- Cyclic distance of parameters on a loop of length `len`. -/
noncomputable def c2cd (len s t : ℝ) : ℝ := min |s - t| (len - |s - t|)

/-- `Z` is covered by `n` closed loops `γ j` of lengths `len j` (parameter = arclength up to curvature `κ`, loops
`r`-separated from each other and from themselves away from the diagonal), with total length `P`. -/
def c2ArcSystem (Z : Set (Fin 3 → ℝ)) (P κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ) : Prop :=
  (∀ j, 0 < len j) ∧ P = ∑ j, len j ∧ (∀ j, γ j (len j) = γ j 0) ∧
  (∀ j t, 0 ≤ t → t ≤ len j → γ j t ∈ Z) ∧ (∀ z ∈ Z, ∃ j t, 0 ≤ t ∧ t ≤ len j ∧ γ j t = z) ∧
  (∀ j s t, 0 ≤ s → s ≤ len j → 0 ≤ t → t ≤ len j →
    c2gd (γ j s) (γ j t) ≤ c2cd (len j) s t ∧
    (c2cd (len j) s t ≤ r → c2cd (len j) s t ≤ c2gd (γ j s) (γ j t) + κ * c2cd (len j) s t ^ 2)) ∧
  (∀ j k s t, 0 ≤ s → s ≤ len j → 0 ≤ t → t ≤ len k → c2gd (γ j s) (γ k t) < r →
    j = k ∧ c2cd (len j) s t ≤ 2 * c2gd (γ j s) (γ k t))

/-- Frames along `Z`: rotations with first column the point, varying `κ`-Lipschitz along `Z`, and `Z` stays within
`κ d²` of each frame's equator over distance `d ≤ r`. -/
def c2FrameOK (Z : Set (Fin 3 → ℝ)) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (κ r : ℝ) : Prop :=
  (∀ z ∈ Z, U z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧ (∀ z ∈ Z, ∀ i, U z i 0 = z i) ∧
  (∀ z ∈ Z, ∀ w ∈ Z, c2gd z w ≤ r →
    (∀ i k, |U z i k - U w i k| ≤ κ * c2gd z w) ∧ |∑ i, w i * U z i 2| ≤ κ * c2gd z w ^ 2)

/-- Inside the cell of size `δ` at a point of `Z`, `Ω` is the north half up to area `K δ³`. -/
def c2MaskOK (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (K ρ : ℝ) : Prop :=
  ∀ z ∈ Z, ∀ δ : ℝ, 0 < δ → δ < ρ →
    SphereLib.Slepian.regionArea (symmDiff (Ω ∩ (SphereLib.Slepian.rotCell δ 1 (U z) ∪
      SphereLib.Slepian.rotCell δ (-1) (U z))) (SphereLib.Slepian.rotCell δ 1 (U z))) ≤ K * δ ^ 3

/-- Every pair across `Ω`'s boundary has a point of `Z` between them. -/
def c2Separates (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) : Prop :=
  ∀ p q : ℝ × ℝ, p ∈ Ω → q ∉ Ω → ∃ z ∈ Z,
    c2gd (SphereLib.Slepian.toSphere p.1 p.2) z ≤ SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2 ∧
    c2gd z (SphereLib.Slepian.toSphere q.1 q.2) ≤ SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2


end SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
