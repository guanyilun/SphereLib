import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
import SphereLib.Internal.Region.C2DomainCellCondition.FootCellDataDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellCoordinateShift
import SphereLib.Internal.Region.C2DomainCellCondition.CellCountApproximation
import SphereLib.Internal.Region.C2DomainCellCondition.CellMeasurability
import SphereLib.Internal.Region.C2DomainCellCondition.CellMaskGeometry
import SphereLib.Internal.Region.C2DomainCellCondition.CellDisjointness
import SphereLib.Internal.Region.C2DomainCellCondition.CellSeamControl
import SphereLib.Internal.Region.C2DomainCellCondition.CellWallGeometry
import SphereLib.Internal.Region.C2DomainCellCondition.CellMeshConstruction
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
open SphereLib.Internal.Region.C2DomainCellCondition.FootCellDataDefs
open SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs

/-! node C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data assembled -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.FootCellGeometry

theorem ct_shift :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∃ s : Fin n → ℝ, ctShiftOK n γ len δ s := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.CellCoordinateShift.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.CellCoordinateShift.main <;> assumption)

theorem ct_count :
    ∀ (n : ℕ) (len s : Fin n → ℝ) (δ : ℝ), 0 < δ → δ ≤ 1 → (∀ j, 0 ≤ s j ∧ s j < δ ∧ s j ≤ len j) →
    |((∑ j, ctM (len j) δ (s j) : ℕ) : ℝ) - (∑ j, len j) / δ| ≤ 2 * n ∧
    ((∑ j, (ctM (len j) δ (s j) + 1) : ℕ) : ℝ) ≤ ((∑ j, len j) + n) / δ := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.CellCountApproximation.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.CellCountApproximation.main <;> assumption)

theorem ct_meas :
    ∀ (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Fin 3 → ℝ) (L δ s : ℝ) (k : ℕ),
    MeasurableSet (ctCell U g δ s k) ∧ MeasurableSet (ctSeam U g L δ s) := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.CellMeasurability.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.CellMeasurability.main <;> assumption)

theorem ct_mask :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctMaskOK U n γ len δ s B := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.CellMaskGeometry.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.CellMaskGeometry.main <;> assumption)

theorem ct_disj :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctDisjOK U n γ len δ s := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.CellDisjointness.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.CellDisjointness.main <;> assumption)

theorem ct_seam :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ∀ j, SphereLib.Slepian.regionArea (ctSeam U (γ j) (len j) δ (s j)) ≤ 30 * δ ^ 2 := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.CellSeamControl.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.CellSeamControl.main <;> assumption)

theorem ct_wall :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctWallOK Ω Z U κ r n γ len δ s := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.CellWallGeometry.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.CellWallGeometry.main <;> assumption)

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
    ∃ τ C B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ccTinyScaleData Ω Z U P κ r C B δ := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.CellMeshConstruction.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.CellMeshConstruction.main <;> assumption)

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    P ≠ 0 → ∃ τ C B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ccTinyScaleData Ω Z U P κ r C B δ := by
  intro Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS hP
  exact ct_build Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS hP (ct_shift Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) (ct_mask Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) (ct_disj Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS)
    (ct_seam Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) (ct_wall Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) ct_count ct_meas




end SphereLib.Internal.Region.C2DomainCellCondition.FootCellGeometry
