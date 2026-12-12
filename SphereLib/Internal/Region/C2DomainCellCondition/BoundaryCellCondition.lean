import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
import SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeCellArea
import SphereLib.Internal.Region.C2DomainCellCondition.EmptyZeroSetCase
import SphereLib.Internal.Region.C2DomainCellCondition.FootCellCover
import SphereLib.Internal.Region.C2DomainCellCondition.ShortComponentCellBound
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs

/-! node C2CELLS2_whole_c2_layout_c2_cells assembled -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellCondition

theorem cc_pnonneg :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    0 ≤ P := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeCellArea.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeCellArea.main <;> assumption)

theorem cc_zero :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    P = 0 → (∀ p : ℝ × ℝ, p ∈ Ω) ∨ (∀ p : ℝ × ℝ, p ∉ Ω) := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.EmptyZeroSetCase.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.EmptyZeroSetCase.main <;> assumption)

theorem cc_feet :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ κ' : ℝ, 0 ≤ κ' ∧ c2FeetLayout Ω P κ' := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.FootCellCover.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.FootCellCover.main <;> assumption)

theorem cc_short :
    ∀ (Ω : Set (ℝ × ℝ)) (P κ : ℝ), 0 ≤ P → 0 ≤ κ →
    (P = 0 → (∀ p : ℝ × ℝ, p ∈ Ω) ∨ (∀ p : ℝ × ℝ, p ∉ Ω)) →
    c2FeetLayout Ω P κ → ∃ τ C : ℝ, 0 ≤ C ∧ 0 < τ ∧ c2ShortLayout Ω P κ τ C := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.ShortComponentCellBound.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.ShortComponentCellBound.main <;> assumption)

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ κ' τ C : ℝ, 0 ≤ κ' ∧ 0 ≤ C ∧ 0 < τ ∧ c2ShortLayout Ω P κ' τ C := by
  intro Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS
  obtain ⟨κ', hκ', hL⟩ := cc_feet Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS
  obtain ⟨τ, C, hC, hτ, hS'⟩ := cc_short Ω P κ' (cc_pnonneg Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) hκ'
    (cc_zero Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS) hL
  exact ⟨κ', τ, C, hκ', hC, hτ, hS'⟩




end SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellCondition
