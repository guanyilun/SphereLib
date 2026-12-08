import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_pnonneg
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_zero
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_short
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs

/-! node C2CELLS2_whole_c2_layout_c2_cells assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells

theorem cc_pnonneg :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    0 ≤ P := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_pnonneg.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_pnonneg.main <;> assumption)

theorem cc_zero :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    P = 0 → (∀ p : ℝ × ℝ, p ∈ Ω) ∨ (∀ p : ℝ × ℝ, p ∉ Ω) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_zero.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_zero.main <;> assumption)

theorem cc_feet :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ κ' : ℝ, 0 ≤ κ' ∧ c2FeetLayout Ω P κ' := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet.main <;> assumption)

theorem cc_short :
    ∀ (Ω : Set (ℝ × ℝ)) (P κ : ℝ), 0 ≤ P → 0 ≤ κ →
    (P = 0 → (∀ p : ℝ × ℝ, p ∈ Ω) ∨ (∀ p : ℝ × ℝ, p ∉ Ω)) →
    c2FeetLayout Ω P κ → ∃ τ C : ℝ, 0 ≤ C ∧ 0 < τ ∧ c2ShortLayout Ω P κ τ C := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_short.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_short.main <;> assumption)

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




end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells
