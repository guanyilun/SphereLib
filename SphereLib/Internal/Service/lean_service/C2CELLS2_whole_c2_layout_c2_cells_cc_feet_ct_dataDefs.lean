import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-- Number of cells on a loop of length `L` at scale `δ` with walls at times `s + k δ`, `k = 0, …, ctM L δ s`. -/
noncomputable def ctM (L δ s : ℝ) : ℕ := ⌊(L - s) / δ⌋₊

/-- The wall coordinate of `x` at the foot `f`: its tangent coordinate in the frame `U f` (zero on the wall). -/
noncomputable def ctSide (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (f x : Fin 3 → ℝ) : ℝ := ((U f)ᵀ *ᵥ x) 1

/-- `x` lies between the walls at `f` and `f'`, half-open, in either orientation of the loop. -/
def ctBetween (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (f f' x : Fin 3 → ℝ) : Prop :=
  (0 ≤ ctSide U f x ∧ ctSide U f' x < 0) ∨ (ctSide U f x < 0 ∧ 0 ≤ ctSide U f' x)

/-- Cell `k` of the loop `g` (walls at `s + k δ` and `s + (k+1) δ`, centre `z = g (s + k δ + δ/2)`): between the walls,
latitude below `δ` in the frame at `z`, within `2δ` of `z`. -/
def ctCell (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Fin 3 → ℝ) (δ s : ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  {p | ctBetween U (g (s + k * δ)) (g (s + (k + 1) * δ)) (SphereLib.Slepian.toSphere p.1 p.2) ∧
    |Real.arcsin (((U (g (s + k * δ + δ / 2)))ᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2)| < δ ∧
    c2gd (SphereLib.Slepian.toSphere p.1 p.2) (g (s + k * δ + δ / 2)) < 2 * δ}

/-- The seam piece of the loop `g` of length `L`: between the last wall and the first, within `3δ` of the first foot. -/
def ctSeam (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Fin 3 → ℝ) (L δ s : ℝ) : Set (ℝ × ℝ) :=
  {p | ctBetween U (g (s + ctM L δ s * δ)) (g s) (SphereLib.Slepian.toSphere p.1 p.2) ∧ c2gd (SphereLib.Slepian.toSphere p.1 p.2) (g s) < 3 * δ}

/-- Shifts `s j ∈ [0, δ)` putting every wall foot off the poles. -/
def ctShiftOK (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ) (δ : ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ j, 0 ≤ s j ∧ s j < δ ∧ ∀ k : ℕ, k ≤ ctM (len j) δ (s j) → |γ j (s j + k * δ) 2| < 1

/-- Each cell is within `B δ³` of the reference halves at its centre. -/
def ctMaskOK (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (δ : ℝ) (s : Fin n → ℝ) (B : ℝ) : Prop :=
  ∀ j k, k < ctM (len j) δ (s j) →
    SphereLib.Slepian.regionArea (symmDiff
      (SphereLib.Slepian.rotCell δ 1 (U (γ j (s j + k * δ + δ / 2))) ∪
        SphereLib.Slepian.rotCell δ (-1) (U (γ j (s j + k * δ + δ / 2))))
      (ctCell U (γ j) δ (s j) k)) ≤ B * δ ^ 3

/-- Cells and seam pieces are pairwise disjoint. -/
def ctDisjOK (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (δ : ℝ) (s : Fin n → ℝ) : Prop :=
  (∀ j k j' k', k < ctM (len j) δ (s j) → k' < ctM (len j') δ (s j') → (j ≠ j' ∨ k ≠ k') →
    Disjoint (ctCell U (γ j) δ (s j) k) (ctCell U (γ j') δ (s j') k')) ∧
  (∀ j j', j ≠ j' → Disjoint (ctSeam U (γ j) (len j) δ (s j)) (ctSeam U (γ j') (len j') δ (s j'))) ∧
  (∀ j k j', k < ctM (len j) δ (s j) → Disjoint (ctCell U (γ j) δ (s j) k) (ctSeam U (γ j') (len j') δ (s j')))

/-- Every crossing pair shorter than `δ/16` not kept in one cell or seam piece straddles the wall of a nearby foot. -/
def ctWallOK (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (κ r : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ) (δ : ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ a b : ℝ × ℝ, 0 ≤ a.1 → a.1 ≤ Real.pi → 0 ≤ b.1 → b.1 ≤ Real.pi → a ∈ Ω → b ∉ Ω →
    SphereLib.Slepian.sphereDist a.1 a.2 b.1 b.2 < δ / 16 →
    ¬ ((∃ j k, k < ctM (len j) δ (s j) ∧ a ∈ ctCell U (γ j) δ (s j) k ∧ b ∈ ctCell U (γ j) δ (s j) k) ∨
      (∃ j, a ∈ ctSeam U (γ j) (len j) δ (s j) ∧ b ∈ ctSeam U (γ j) (len j) δ (s j))) →
    ∃ (j : Fin n) (k : ℕ) (w : Fin 3 → ℝ), k ≤ ctM (len j) δ (s j) ∧ w ∈ Z ∧
      c2gd (SphereLib.Slepian.toSphere a.1 a.2) w ≤ SphereLib.Slepian.sphereDist a.1 a.2 b.1 b.2 ∧
      c2gd (γ j (s j + k * δ)) w ≤ min r (3 / 4) ∧ κ * c2gd (γ j (s j + k * δ)) w ≤ 1 / 8 ∧
      ((0 ≤ ctSide U (γ j (s j + k * δ)) (SphereLib.Slepian.toSphere a.1 a.2) ∧ ctSide U (γ j (s j + k * δ)) (SphereLib.Slepian.toSphere b.1 b.2) ≤ 0) ∨
       (ctSide U (γ j (s j + k * δ)) (SphereLib.Slepian.toSphere a.1 a.2) ≤ 0 ∧ 0 ≤ ctSide U (γ j (s j + k * δ)) (SphereLib.Slepian.toSphere b.1 b.2)))


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
