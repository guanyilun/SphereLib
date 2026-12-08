import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build

lemma ctBuild_pos_lower_bound (n : ℕ) (len : Fin n → ℝ)
    (h : ∀ j, 0 < len j) : ∃ η : ℝ, 0 < η ∧ ∀ j, η ≤ len j := by
  induction n with
  | zero => exact ⟨1, by norm_num, fun j => Fin.elim0 j⟩
  | succ n ih =>
      let tail : Fin n → ℝ := fun j => len j.succ
      have ht : ∀ j, 0 < tail j := fun j => h j.succ
      obtain ⟨η, hη, hηlen⟩ := ih tail ht
      refine ⟨min η (len 0), lt_min hη (h 0), ?_⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hηlen j)

lemma ctBuild_time_le {L δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s)
    (hsL : s ≤ L) (k : ℕ) (hk : k ≤
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM L δ s) :
    s + (k : ℝ) * δ ≤ L := by
  have hq : 0 ≤ (L - s) / δ := div_nonneg (sub_nonneg.mpr hsL) hδ.le
  have hf : (⌊(L - s) / δ⌋₊ : ℝ) ≤ (L - s) / δ := Nat.floor_le hq
  have hk' : (k : ℝ) ≤ (⌊(L - s) / δ⌋₊ : ℝ) := by
    change k ≤ ⌊(L - s) / δ⌋₊ at hk
    exact_mod_cast hk
  have heq : (L - s) / δ * δ = L - s := by field_simp [ne_of_gt hδ]
  have hm := mul_le_mul_of_nonneg_right (le_trans hk' hf) hδ.le
  nlinarith

lemma ctBuild_at_scale
    (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r C B δ : ℝ)
    (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len s : Fin n → ℝ)
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hArc : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem Z P κ r n γ len)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hLen : ∀ j, δ ≤ len j)
    (hC2 : 2 * (n : ℝ) ≤ C) (hCn : (n : ℝ) ≤ C) (hC30 : 30 ≤ C)
    (hCP : P + (n : ℝ) ≤ C)
    (hs : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctShiftOK n γ len δ s)
    (hMask : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctMaskOK U n γ len δ s B)
    (hDisj : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctDisjOK U n γ len δ s)
    (hSeam : ∀ j, SphereLib.Slepian.regionArea
      (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U (γ j) (len j) δ (s j)) ≤ 30 * δ ^ 2)
    (hWall : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctWallOK Ω Z U κ r n γ len δ s)
    (hCount : ∀ (n : ℕ) (len s : Fin n → ℝ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      (∀ j, 0 ≤ s j ∧ s j < δ ∧ s j ≤ len j) →
      |((∑ j, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM (len j) δ (s j) : ℕ) : ℝ) - (∑ j, len j) / δ| ≤ 2 * n ∧
      ((∑ j, (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM (len j) δ (s j) + 1) : ℕ) : ℝ) ≤ ((∑ j, len j) + n) / δ)
    (hMeas : ∀ (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Fin 3 → ℝ) (L δ s : ℝ) (k : ℕ),
      MeasurableSet (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctCell U g δ s k) ∧
      MeasurableSet (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U g L δ s)) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs.ccTinyScaleData Ω Z U P κ r C B δ := by
  classical
  let M : Fin n → ℕ := fun j => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM (len j) δ (s j)
  let m : ℕ := ∑ j, M j
  let N : ℕ := ∑ j, (M j + 1)
  let ec : (Σ j : Fin n, Fin (M j)) ≃ Fin m := finSigmaFinEquiv
  let ef : (Σ j : Fin n, Fin (M j + 1)) ≃ Fin N := finSigmaFinEquiv
  let cell : Fin m → Set (ℝ × ℝ) := fun i =>
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctCell U
      (γ (ec.symm i).1) δ (s (ec.symm i).1) (ec.symm i).2.val
  let exc : Fin n → Set (ℝ × ℝ) := fun j =>
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U (γ j) (len j) δ (s j)
  let z : Fin m → Fin 3 → ℝ := fun i =>
    γ (ec.symm i).1 (s (ec.symm i).1 + (ec.symm i).2.val * δ + δ / 2)
  let feet : Fin N → Fin 3 → ℝ := fun i =>
    γ (ef.symm i).1 (s (ef.symm i).1 + (ef.symm i).2.val * δ)
  have hShift : ∀ j, 0 ≤ s j ∧ s j < δ ∧
      ∀ k : ℕ, k ≤ M j → |γ j (s j + k * δ) 2| < 1 := by
    intro j
    simpa [M, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctShiftOK] using hs j
  have hAtLen : ∀ j, s j ≤ len j := by
    intro j
    exact (hShift j).2.1.le.trans (hLen j)
  have hMtime : ∀ j, s j + (M j : ℝ) * δ ≤ len j := by
    intro j
    exact ctBuild_time_le hδ (hShift j).1 (hAtLen j) (M j) (Nat.le_refl _)
  have hcnt := hCount n len s δ hδ hδ1 (fun j => ⟨(hShift j).1, (hShift j).2.1, hAtLen j⟩)
  have hcnt1 : |(m : ℝ) - P / δ| ≤ 2 * (n : ℝ) := by
    simpa [m, M, ← hArc.2.1] using hcnt.1
  have hcnt2 : (N : ℝ) ≤ (P + (n : ℝ)) / δ := by
    simpa [N, M, ← hArc.2.1] using hcnt.2
  refine ⟨m, n, N, cell, exc, z, feet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    let q := ec.symm i
    exact (hMeas U (γ q.1) (0 : ℝ) δ (s q.1) q.2.val).1
  · intro j
    exact (hMeas U (γ j) (len j) δ (s j) 0).2
  · intro i i' hii
    let q := ec.symm i
    let q' := ec.symm i'
    have hindex : q.1 ≠ q'.1 ∨ q.2.val ≠ q'.2.val := by
      by_contra hn
      push_neg at hn
      rcases hn with ⟨hj, hk⟩
      have hq : q = q' := by
        apply Sigma.ext hj
        exact (Fin.heq_ext_iff (by rw [hj])).mpr hk
      exact hii (by simpa [q, q'] using congrArg ec hq)
    exact hDisj.1 q.1 q.2.val q'.1 q'.2.val q.2.isLt q'.2.isLt hindex
  · intro j j' hjj
    exact hDisj.2.1 j j' hjj
  · intro i j
    let q := ec.symm i
    exact hDisj.2.2 q.1 q.2.val j q.2.isLt
  · intro i
    let q := ec.symm i
    have hk : q.2.val + 1 ≤ M q.1 := Nat.succ_le_of_lt q.2.isLt
    have ht0 : 0 ≤ s q.1 + (q.2.val : ℝ) * δ + δ / 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg q.2.val : (0 : ℝ) ≤ (q.2.val : ℝ)) hδ.le,
        (hShift q.1).1]
    have hk' : (q.2.val : ℝ) + 1 ≤ (M q.1 : ℝ) := by exact_mod_cast hk
    have htL : s q.1 + (q.2.val : ℝ) * δ + δ / 2 ≤ len q.1 := by
      have hh : s q.1 + (q.2.val : ℝ) * δ + δ / 2 ≤ s q.1 + (M q.1 : ℝ) * δ := by
        nlinarith [hδ]
      exact hh.trans (hMtime q.1)
    exact hArc.2.2.2.1 q.1 _ ht0 htL
  · exact hcnt1.trans hC2
  · exact hCn
  · intro j
    exact (hSeam j).trans (mul_le_mul_of_nonneg_right hC30 (sq_nonneg δ))
  · intro i
    let q := ec.symm i
    exact hMask q.1 q.2.val q.2.isLt
  · exact hcnt2.trans (div_le_div_of_nonneg_right hCP hδ.le)
  · intro i
    let q := ef.symm i
    have hk : q.2.val ≤ M q.1 := Nat.le_of_lt_succ q.2.isLt
    have htL := ctBuild_time_le hδ (hShift q.1).1 (hAtLen q.1) q.2.val hk
    have ht0 : 0 ≤ s q.1 + (q.2.val : ℝ) * δ := by
      positivity [hδ.le, (hShift q.1).1]
    exact ⟨hArc.2.2.2.1 q.1 _ ht0 htL,
      (hShift q.1).2.2 q.2.val hk⟩
  · intro a b ha hapi hb hbpi haΩ hbΩ hdist hsplit
    have hsplit' : ¬ ((∃ j k, k < M j ∧ a ∈
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctCell U (γ j) δ (s j) k ∧ b ∈
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctCell U (γ j) δ (s j) k) ∨
        (∃ j, a ∈ exc j ∧ b ∈ exc j)) := by
      intro hbad
      apply hsplit
      rcases hbad with hcell | hExc
      · rcases hcell with ⟨j, k, hk, hak, hbk⟩
        refine Or.inl ⟨ec ⟨j, ⟨k, hk⟩⟩, ?_, ?_⟩
        · have hq : ec.symm (ec ⟨j, ⟨k, hk⟩⟩) = ⟨j, ⟨k, hk⟩⟩ := ec.symm_apply_apply _
          change a ∈ SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctCell U
            (γ (ec.symm (ec ⟨j, ⟨k, hk⟩⟩)).1) δ (s (ec.symm (ec ⟨j, ⟨k, hk⟩⟩)).1)
            (ec.symm (ec ⟨j, ⟨k, hk⟩⟩)).2.val
          rw [hq]
          exact hak
        · have hq : ec.symm (ec ⟨j, ⟨k, hk⟩⟩) = ⟨j, ⟨k, hk⟩⟩ := ec.symm_apply_apply _
          change b ∈ SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctCell U
            (γ (ec.symm (ec ⟨j, ⟨k, hk⟩⟩)).1) δ (s (ec.symm (ec ⟨j, ⟨k, hk⟩⟩)).1)
            (ec.symm (ec ⟨j, ⟨k, hk⟩⟩)).2.val
          rw [hq]
          exact hbk
      · rcases hExc with ⟨j, haj, hbj⟩
        exact Or.inr ⟨j, by simpa [exc] using haj, by simpa [exc] using hbj⟩
    obtain ⟨j, k, w, hk, hw, hxw, hfw, hκfw, hsides⟩ :=
      hWall a b ha hapi hb hbpi haΩ hbΩ hdist (by simpa [M, exc] using hsplit')
    let i : Fin N := ef ⟨j, ⟨k, Nat.lt_succ_of_le hk⟩⟩
    have hq : ef.symm i = (⟨j, ⟨k, Nat.lt_succ_of_le hk⟩⟩ : Σ j : Fin n, Fin (M j + 1)) :=
      ef.symm_apply_apply _
    have hfeet : feet i = γ j (s j + (k : ℝ) * δ) := by
      change γ (ef.symm i).1 (s (ef.symm i).1 + (ef.symm i).2.val * δ) = _
      rw [hq]
    refine ⟨i, w, hw, hxw, ?_, ?_, ?_⟩
    · simpa [hfeet] using hfw
    · simpa [hfeet] using hκfw
    · simpa [hfeet, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSide] using hsides

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ)
      (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ →
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem Z P κ r n γ len →
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2FrameOK Z U κ r →
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2MaskOK Ω Z U K ρ →
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Separates Ω Z →
    P ≠ 0 →
    (∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∃ s : Fin n → ℝ,
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctShiftOK n γ len δ s) →
    (∃ τ B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ,
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctShiftOK n γ len δ s →
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctMaskOK U n γ len δ s B) →
    (∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ,
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctShiftOK n γ len δ s →
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctDisjOK U n γ len δ s) →
    (∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ,
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctShiftOK n γ len δ s →
      ∀ j, SphereLib.Slepian.regionArea
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U (γ j) (len j) δ (s j)) ≤ 30 * δ ^ 2) →
    (∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ,
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctShiftOK n γ len δ s →
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctWallOK Ω Z U κ r n γ len δ s) →
    (∀ (n : ℕ) (len s : Fin n → ℝ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      (∀ j, 0 ≤ s j ∧ s j < δ ∧ s j ≤ len j) →
      |((∑ j, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM (len j) δ (s j) : ℕ) : ℝ) - (∑ j, len j) / δ| ≤ 2 * n ∧
      ((∑ j, (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM (len j) δ (s j) + 1) : ℕ) : ℝ) ≤ ((∑ j, len j) + n) / δ) →
    (∀ (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Fin 3 → ℝ) (L δ s : ℝ) (k : ℕ),
      MeasurableSet (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctCell U g δ s k) ∧
      MeasurableSet (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U g L δ s)) →
    ∃ τ C B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ →
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs.ccTinyScaleData Ω Z U P κ r C B δ := by
  intro Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hArc hFrame hMask hSep hP hShiftData hMaskData hDisjData hSeamData hWallData hCount hMeas
  obtain ⟨τs, hτs, hShift⟩ := hShiftData
  obtain ⟨τm, B, hτm, hMaskAt⟩ := hMaskData
  obtain ⟨τd, hτd, hDisjAt⟩ := hDisjData
  obtain ⟨τa, hτa, hSeamAt⟩ := hSeamData
  obtain ⟨τw, hτw, hWallAt⟩ := hWallData
  obtain ⟨η, hη, hηlen⟩ := ctBuild_pos_lower_bound n len hArc.1
  let C : ℝ := max (2 * (n : ℝ)) (max 30 (max (n : ℝ) (P + (n : ℝ))))
  let τ : ℝ := min 1 (min η (min τs (min τm (min τd (min τa τw)))))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by dsimp [τ]; exact min_le_left _ _
  have hτη : τ ≤ η := by dsimp [τ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hτs' : τ ≤ τs := by
    dsimp [τ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτm' : τ ≤ τm := by
    dsimp [τ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτd' : τ ≤ τd := by
    dsimp [τ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hτa' : τ ≤ τa := by
    dsimp [τ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hτw' : τ ≤ τw := by
    dsimp [τ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hC2 : 2 * (n : ℝ) ≤ C := by dsimp [C]; exact le_max_left _ _
  have hC30 : 30 ≤ C := by dsimp [C]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hCn : (n : ℝ) ≤ C := by
    dsimp [C]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCP : P + (n : ℝ) ≤ C := by
    dsimp [C]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨τ, C, B, hτ, ?_⟩
  intro δ hδ hδτ
  have hδ1 : δ ≤ 1 := (le_of_lt hδτ).trans hτ1
  have hδlen : ∀ j, δ ≤ len j := fun j => (le_of_lt hδτ).trans (hτη.trans (hηlen j))
  obtain ⟨s, hs⟩ := hShift δ hδ (hδτ.trans_le hτs')
  exact ctBuild_at_scale Ω Z P κ r C B δ n γ len s U hArc hδ hδ1 hδlen hC2 hCn hC30 hCP hs
    (hMaskAt δ hδ (hδτ.trans_le hτm') s hs)
    (hDisjAt δ hδ (hδτ.trans_le hτd') s hs)
    (hSeamAt δ hδ (hδτ.trans_le hτa') s hs)
    (show SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctWallOK Ω Z U κ r n γ len δ s from
      @hWallAt δ hδ (hδτ.trans_le hτw') s hs) hCount hMeas


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build
