import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.ConvexPolygonCrossingBound.ConvexPolygonCrossingEstimate
open Matrix

/-! node POLYCROSS assembled -/

namespace SphereLib.Internal.Crossing.ConvexPolygonCrossingBound

theorem whole : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), (∀ i, v i ⬝ᵥ v i = 1) →
  (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) →
  (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) →
  (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) →
  let Ω : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}
  let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))
  SphereLib.Slepian.crossingBound Ω P := SphereLib.Internal.Crossing.ConvexPolygonCrossingBound.ConvexPolygonCrossingEstimate.main

theorem main : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), (∀ i, v i ⬝ᵥ v i = 1) →
  (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) →
  (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) →
  (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) →
  let Ω : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}
  let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))
  SphereLib.Slepian.crossingBound Ω P := whole


end SphereLib.Internal.Crossing.ConvexPolygonCrossingBound
