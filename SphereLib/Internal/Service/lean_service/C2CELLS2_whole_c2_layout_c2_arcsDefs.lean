import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_arcs -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs

/-- A flow `Φ` on `Z`: it stays in `Z`, is a group action of `ℝ`, moves at unit speed up to curvature `κ` over times
`|s| ≤ r`, and every point of `Z` within `r` of `z` is reached from `z` in time at most twice the distance. -/
def c2Flow (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ) : Prop :=
  (∀ z ∈ Z, ∀ t, Φ z t ∈ Z) ∧ (∀ z ∈ Z, Φ z 0 = z) ∧ (∀ z ∈ Z, ∀ s t, Φ (Φ z s) t = Φ z (s + t)) ∧
  (∀ z ∈ Z, ∀ s, |s| ≤ r → c2gd z (Φ z s) ≤ |s| ∧ |s| ≤ c2gd z (Φ z s) + κ * s ^ 2) ∧
  (∀ z ∈ Z, ∀ w ∈ Z, c2gd z w < r → ∃ s, |s| ≤ 2 * c2gd z w ∧ Φ z s = w)


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
