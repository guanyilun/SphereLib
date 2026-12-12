import Mathlib
import SphereLib.Slepian.RegionShells
import SphereLib.Internal.Crossing.CapCrossingBound
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound

/-!
# The crossing bound for caps and spherical polygons

`crossingBound Ω P` (`SphereLib.Slepian.RegionShells`) says that pairs of points on opposite sides of the boundary of
`Ω` at distance `u` weigh at most `4 P u sin u` against any nonnegative radial test function: the first hypothesis of the
general plunge law, with `P` playing the perimeter.  It holds for every cap with `P = 2π sin Θ`, its boundary length,
and for every spherical polygon (vertices `v i` on the unit sphere, simple and non-degenerate) with `P` the sum of its
edge lengths.  The polygon is described as the points whose ray from a fixed generic direction `-q` crosses an odd
number of edge cones.
-/

namespace SphereLib.Slepian

open Matrix

/-- **The crossing bound for every cap** `0 < Θ < π`, with the perimeter `2π sin Θ`. -/
theorem cap_crossingBound :
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
    SphereLib.Slepian.crossingBound {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} (2 * Real.pi * Real.sin Θ) :=
  SphereLib.Internal.Crossing.CapCrossingBound.main

/-- **The crossing bound for every simple spherical polygon**, with the sum of its edge lengths as perimeter. -/
theorem polygon_crossingBound :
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
    SphereLib.Slepian.crossingBound Ω P :=
  SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.main

end SphereLib.Slepian
