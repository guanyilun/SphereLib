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

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_zero of blueprint C2CELLS2_whole_c2_layout_c2_cells -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_zero

-- C2CELLS2_whole_c2_layout_c2_cells_cc_zero
-- P = 0 with every loop length positive forces the arc system to have no loops (Fin n empty),
-- so Z (covered by the loops) is empty; c2Separates then forbids a point of Ω together with a
-- point of Ωᶜ, hence Ω is everything or nothing.

theorem ccz_len_pos_sum_false {n : ℕ} (len : Fin n → ℝ)
    (hpos : ∀ j : Fin n, 0 < len j) (hsum : (∑ j : Fin n, len j) = 0) (j : Fin n) : False := by
  have hle : (len j) ≤ ∑ i : Fin n, len i :=
    Finset.single_le_sum (fun i _ => le_of_lt (hpos i)) (Finset.mem_univ j)
  rw [hsum] at hle
  exact lt_irrefl 0 (lt_of_lt_of_le (hpos j) hle)

theorem ccz_Z_empty {n : ℕ} (Z : Set (Fin 3 → ℝ)) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (hpos : ∀ j : Fin n, 0 < len j) (hsum : (∑ j : Fin n, len j) = 0)
    (hcover : ∀ z ∈ Z, ∃ j t, 0 ≤ t ∧ t ≤ len j ∧ γ j t = z) :
    ∀ z : Fin 3 → ℝ, z ∉ Z := by
  intro z hz
  obtain ⟨j, _⟩ := hcover z hz
  exact ccz_len_pos_sum_false len hpos hsum j

theorem main (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (_hmeas : MeasurableSet Ω) (_hκ : 0 ≤ κ) (_hr : 0 < r) (_hρ : 0 < ρ)
    (harc : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem Z P κ r n γ len)
    (_hframe : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2FrameOK Z U κ r)
    (_hmask : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2MaskOK Ω Z U K ρ)
    (hsep : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Separates Ω Z)
    (hP : P = 0) :
    (∀ p : ℝ × ℝ, p ∈ Ω) ∨ (∀ p : ℝ × ℝ, p ∉ Ω) := by
  have hpos : ∀ j : Fin n, 0 < len j := harc.1
  have hPsum : P = ∑ j : Fin n, len j := harc.2.1
  have hcover : ∀ z : Fin 3 → ℝ, z ∈ Z → ∃ j t, 0 ≤ t ∧ t ≤ len j ∧ γ j t = z := harc.2.2.2.2.1
  have hsum : (∑ j : Fin n, len j) = 0 := hPsum.symm.trans hP
  have hz : ∀ z : Fin 3 → ℝ, z ∉ Z := ccz_Z_empty Z γ len hpos hsum hcover
  by_cases hall : ∀ p : ℝ × ℝ, p ∈ Ω
  · exact Or.inl hall
  · right
    obtain ⟨p₀, hp₀⟩ := not_forall.mp hall
    intro p hp
    obtain ⟨z, hzmem, _⟩ := hsep p p₀ hp hp₀
    exact hz z hzmem


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_zero
