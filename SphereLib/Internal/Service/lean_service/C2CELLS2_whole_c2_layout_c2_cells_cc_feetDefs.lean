import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs

/-- Cells, exceptions and wall feet at one scale `δ`: cells within `B δ³` of the reference halves at points of `Z`, and every
crossing pair shorter than `δ/16` not kept in one cell or exception straddles the wall (tangent coordinate 0) of a
nonpolar foot `f k` of `Z` near a point `w` of `Z` between them. -/
def ccTinyScaleData (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ))
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (P κ r C B δ : ℝ) : Prop :=
  ∃ (m e N : ℕ) (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
      (z : Fin m → Fin 3 → ℝ) (f : Fin N → Fin 3 → ℝ),
    (∀ i, MeasurableSet (cell i)) ∧ (∀ j, MeasurableSet (exc j)) ∧
    Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧
    Pairwise (fun i j => Disjoint (exc i) (exc j)) ∧ (∀ i j, Disjoint (cell i) (exc j)) ∧
    (∀ i, z i ∈ Z) ∧ |(m : ℝ) - P / δ| ≤ C ∧ (e : ℝ) ≤ C ∧
    (∀ j, SphereLib.Slepian.regionArea (exc j) ≤ C * δ ^ 2) ∧
    (∀ i, SphereLib.Slepian.regionArea (symmDiff
      (SphereLib.Slepian.rotCell δ 1 (U (z i)) ∪ SphereLib.Slepian.rotCell δ (-1) (U (z i)))
      (cell i)) ≤ B * δ ^ 3) ∧
    (N : ℝ) ≤ C / δ ∧ (∀ k, f k ∈ Z ∧ |f k 2| < 1) ∧
    (∀ a b : ℝ × ℝ, 0 ≤ a.1 → a.1 ≤ Real.pi → 0 ≤ b.1 → b.1 ≤ Real.pi → a ∈ Ω → b ∉ Ω →
      SphereLib.Slepian.sphereDist a.1 a.2 b.1 b.2 < δ / 16 →
      ¬ ((∃ i, a ∈ cell i ∧ b ∈ cell i) ∨ (∃ j, a ∈ exc j ∧ b ∈ exc j)) →
      ∃ (k : Fin N) (w : Fin 3 → ℝ), w ∈ Z ∧
        c2gd (SphereLib.Slepian.toSphere a.1 a.2) w ≤ SphereLib.Slepian.sphereDist a.1 a.2 b.1 b.2 ∧
        c2gd (f k) w ≤ min r (3 / 4) ∧ κ * c2gd (f k) w ≤ 1 / 8 ∧
        (let u := ((U (f k))ᵀ *ᵥ SphereLib.Slepian.toSphere a.1 a.2) 1
         let v := ((U (f k))ᵀ *ᵥ SphereLib.Slepian.toSphere b.1 b.2) 1
         (0 ≤ u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ v)))


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
