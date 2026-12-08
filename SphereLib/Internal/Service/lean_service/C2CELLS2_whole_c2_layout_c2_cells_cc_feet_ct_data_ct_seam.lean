import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_count
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_meas
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_seam of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_seam

lemma ct_len_margin (n : ℕ) (len : Fin n → ℝ) (hlen : ∀ j, 0 < len j)
    (hn : 0 < n) : ∃ a : ℝ, 0 < a ∧ ∀ j, a ≤ len j := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min (α := Fin n) (β := ℝ) len
  exact ⟨len j₀, hlen j₀, fun j => hj₀ j⟩

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ)
    (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ →
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem Z P κ r n γ len →
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2FrameOK Z U κ r →
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2MaskOK Ω Z U K ρ →
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ,
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctShiftOK n γ len δ s →
      ∀ j, SphereLib.Slepian.regionArea
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U (γ j) (len j) δ (s j))
        ≤ 30 * δ ^ 2 := by
  intro Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ harc hframe hmask hsep
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    intro δ hδ hδτ s hs j
    exact Fin.elim0 j
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨a, ha, hall⟩ := ct_len_margin n len harc.1 hnpos
    let τ := min a (Real.pi / 3)
    have hτ : 0 < τ := lt_min ha (by positivity)
    refine ⟨τ, hτ, ?_⟩
    intro δ hδ hδτ s hs j
    have hδa : δ < a := lt_of_lt_of_le hδτ (min_le_left a (Real.pi / 3))
    have hδlen : δ < len j := lt_of_lt_of_le hδa (hall j)
    have hs0 : 0 ≤ s j := (hs j).1
    have hslt : s j < δ := (hs j).2.1
    have hsle : s j ≤ len j := le_of_lt (lt_trans hslt hδlen)
    have hz : γ j (s j) ∈ Z := harc.2.2.2.1 j (s j) hs0 hsle
    have hSO : U (γ j (s j)) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := hframe.1 _ hz
    have horth : (U (γ j (s j))).transpose * U (γ j (s j)) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (A := U (γ j (s j)))).mp
        ((Matrix.mem_specialOrthogonalGroup_iff (A := U (γ j (s j))).mp hSO).1)
    have hfirst : ∀ i : Fin 3, U (γ j (s j)) i 0 = γ j (s j) i := hframe.2.1 _ hz
    have hunit : (∑ i : Fin 3, (γ j (s j) i) ^ 2) = 1 := by
      have hentry := congrFun (congrFun horth 0) 0
      simpa [Matrix.mul_apply, Matrix.transpose_apply, hfirst, pow_two] using hentry
    have hδpi : 3 * δ ≤ Real.pi := by
      have hδthird : δ < Real.pi / 3 := lt_of_lt_of_le hδτ (min_le_right a (Real.pi / 3))
      nlinarith
    let B : Set (ℝ × ℝ) := {p | Real.arccos (γ j (s j) ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < 3 * δ}
    have hBmeas : MeasurableSet B := by
      dsimp [B]
      exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_count.ball_meas_lt (γ j (s j)) (3 * δ)
    have hSmeas : MeasurableSet
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U (γ j) (len j) δ (s j)) :=
      (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_meas.main U (γ j) (len j) δ (s j) 0).2
    have hsub : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U (γ j) (len j) δ (s j) ⊆ B := by
      intro p hp
      change (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctBetween U
          (γ j (s j + ↑(SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM (len j) δ (s j) * δ)))
          (γ j (s j)) (SphereLib.Slepian.toSphere p.1 p.2) ∧
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd (SphereLib.Slepian.toSphere p.1 p.2) (γ j (s j)) < 3 * δ) at hp
      change Real.arccos (γ j (s j) ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < 3 * δ
      simpa [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd, dotProduct, mul_comm] using hp.2
    have hmono := SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_count.regionArea_mono hsub hSmeas hBmeas
    have hball := SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_count.ball_area_vec
      (γ j (s j)) hunit (3 * δ) (by positivity) hδpi
    have hpi : Real.pi < 10 / 3 := by
      have hp := Real.pi_lt_d20
      norm_num at hp ⊢
      linarith
    have hsquare : 0 ≤ (3 * δ) ^ 2 := sq_nonneg (3 * δ)
    calc
      SphereLib.Slepian.regionArea
          (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U (γ j) (len j) δ (s j))
          ≤ SphereLib.Slepian.regionArea B := hmono
      _ ≤ Real.pi * (3 * δ) ^ 2 := hball
      _ ≤ (10 / 3) * (3 * δ) ^ 2 := mul_le_mul_of_nonneg_right hpi.le hsquare
      _ = 30 * δ ^ 2 := by ring


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_seam
