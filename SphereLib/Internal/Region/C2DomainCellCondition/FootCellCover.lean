import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
import SphereLib.Internal.Region.C2DomainCellCondition.FootCellDataDefs
import SphereLib.Internal.Region.C2DomainCellCondition.ZeroLengthCellCase
import SphereLib.Internal.Region.C2DomainCellCondition.FootCellCount
import SphereLib.Internal.Region.C2DomainCellCondition.FootCellGeometry
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
open SphereLib.Internal.Region.C2DomainCellCondition.FootCellDataDefs

/-! node C2CELLS2_whole_c2_layout_c2_cells_cc_feet assembled -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.FootCellCover

theorem ct_zero :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    P = 0 → ∃ κ' : ℝ, 0 ≤ κ' ∧ c2FeetLayout Ω P κ' := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.ZeroLengthCellCase.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.ZeroLengthCellCase.main <;> assumption)

theorem ct_assemble :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∀ τ C B : ℝ, 0 < τ → (∀ δ : ℝ, 0 < δ → δ < τ → ccTinyScaleData Ω Z U P κ r C B δ) → c2FeetLayout Ω P 1 := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.FootCellCount.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.FootCellCount.main <;> assumption)

theorem ct_data :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    P ≠ 0 → ∃ τ C B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ccTinyScaleData Ω Z U P κ r C B δ := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.FootCellGeometry.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.FootCellGeometry.main <;> assumption)

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ κ' : ℝ, 0 ≤ κ' ∧ c2FeetLayout Ω P κ' := by
  intro Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS
  by_cases hP : P = 0
  · exact ct_zero Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS hP
  · obtain ⟨τ, C, B, hτ, hd⟩ := ct_data Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS hP
    exact ⟨1, zero_le_one, ct_assemble Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS τ C B hτ hd⟩




end SphereLib.Internal.Region.C2DomainCellCondition.FootCellCover
