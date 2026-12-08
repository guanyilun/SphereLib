import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_shift
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_count
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_meas
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_mask
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_disj
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_seam
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_wall
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-! node C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data

theorem ct_shift :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∃ s : Fin n → ℝ, ctShiftOK n γ len δ s := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_shift.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_shift.main <;> assumption)

theorem ct_count :
    ∀ (n : ℕ) (len s : Fin n → ℝ) (δ : ℝ), 0 < δ → δ ≤ 1 → (∀ j, 0 ≤ s j ∧ s j < δ ∧ s j ≤ len j) →
    |((∑ j, ctM (len j) δ (s j) : ℕ) : ℝ) - (∑ j, len j) / δ| ≤ 2 * n ∧
    ((∑ j, (ctM (len j) δ (s j) + 1) : ℕ) : ℝ) ≤ ((∑ j, len j) + n) / δ := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_count.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_count.main <;> assumption)

theorem ct_meas :
    ∀ (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Fin 3 → ℝ) (L δ s : ℝ) (k : ℕ),
    MeasurableSet (ctCell U g δ s k) ∧ MeasurableSet (ctSeam U g L δ s) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_meas.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_meas.main <;> assumption)

theorem ct_mask :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctMaskOK U n γ len δ s B := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_mask.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_mask.main <;> assumption)

theorem ct_disj :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctDisjOK U n γ len δ s := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_disj.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_disj.main <;> assumption)

theorem ct_seam :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ∀ j, SphereLib.Slepian.regionArea (ctSeam U (γ j) (len j) δ (s j)) ≤ 30 * δ ^ 2 := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_seam.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_seam.main <;> assumption)

theorem ct_wall :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctWallOK Ω Z U κ r n γ len δ s := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_wall.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_wall.main <;> assumption)

theorem ct_build :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    P ≠ 0 → (∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∃ s : Fin n → ℝ, ctShiftOK n γ len δ s) → (∃ τ B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctMaskOK U n γ len δ s B) → (∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctDisjOK U n γ len δ s) →
    (∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ∀ j, SphereLib.Slepian.regionArea (ctSeam U (γ j) (len j) δ (s j)) ≤ 30 * δ ^ 2) →
    (∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctWallOK Ω Z U κ r n γ len δ s) →
    (∀ (n : ℕ) (len s : Fin n → ℝ) (δ : ℝ), 0 < δ → δ ≤ 1 → (∀ j, 0 ≤ s j ∧ s j < δ ∧ s j ≤ len j) →
      |((∑ j, ctM (len j) δ (s j) : ℕ) : ℝ) - (∑ j, len j) / δ| ≤ 2 * n ∧
      ((∑ j, (ctM (len j) δ (s j) + 1) : ℕ) : ℝ) ≤ ((∑ j, len j) + n) / δ) →
    (∀ (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Fin 3 → ℝ) (L δ s : ℝ) (k : ℕ),
      MeasurableSet (ctCell U g δ s k) ∧ MeasurableSet (ctSeam U g L δ s)) →
    ∃ τ C B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ccTinyScaleData Ω Z U P κ r C B δ := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build.main <;> assumption)

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    P ≠ 0 → ∃ τ C B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ccTinyScaleData Ω Z U P κ r C B δ := by
  intro Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS hP
  exact ct_build Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS hP (ct_shift Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) (ct_mask Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) (ct_disj Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS)
    (ct_seam Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) (ct_wall Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) ct_count ct_meas




end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data
