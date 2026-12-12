import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
open Matrix

/-! definitions of blueprint PGCROSS2 -/

namespace SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs

/-- Pairs of coordinate points whose chord meets the cone spanned by `v` and `w` (the arc of the edge `v w`). -/
def pgHit (v w : Fin 3 → ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    (1 - t) • SphereLib.Slepian.toSphere p.1.1 p.1.2 + t • SphereLib.Slepian.toSphere p.2.1 p.2.2 = a • v + b • w}

/-- `∫∫ g(d) over the pairs of an event`, coordinates with area element `sin θ`. -/
noncomputable def pgEvent (E : Set ((ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
      E.indicator (fun _ => (1 : ℝ)) ((θ, φ), (θ', φ')) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ'


end SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs
