import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lo_far
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_frame
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_int
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs

/-! node C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local

theorem lo_far :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), prHyp f A B l →
    ∀ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ → 0 < r →
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
    ∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → f z ≠ 0 → prLocalAt f n γ len z := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lo_far.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lo_far.main <;> assumption)

theorem lr_frame :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), prHyp f A B l → ∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → f z = 0 →
    ∃ V : Matrix (Fin 3) (Fin 3) ℝ, V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ V *ᵥ ![-1, 0, 0] = z ∧
      fderiv ℝ (fun x => f (V *ᵥ x)) ![-1, 0, 0] ![0, 0, 1] = 0 ∧ l ≤ fderiv ℝ (fun x => f (V *ᵥ x)) ![-1, 0, 0] ![0, -1, 0] := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_frame.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_frame.main <;> assumption)

theorem lr_hyp :
    ∀ (V : Matrix (Fin 3) (Fin 3) ℝ), V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), prHyp f A B l →
    ∀ (P κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} P κ r n γ len →
    prHyp (fun x => f (V *ᵥ x)) A B l ∧ c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f (V *ᵥ x) = 0} P κ r n (fun j t => Vᵀ *ᵥ γ j t) len := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.main <;> assumption)

theorem lr_int :
    ∀ (V : Matrix (Fin 3) (Fin 3) ℝ), V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ (f : (Fin 3 → ℝ) → ℝ), ContDiff ℝ 2 f →
    ∀ (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ) (z : Fin 3 → ℝ), V *ᵥ ![-1, 0, 0] = z →
    prLocalAt (fun x => f (V *ᵥ x)) n (fun j t => Vᵀ *ᵥ γ j t) len ![-1, 0, 0] → prLocalAt f n γ len z := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_int.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_int.main <;> assumption)

theorem lz :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), prHyp f A B l →
    ∀ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ → 0 < r →
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
    f ![-1, 0, 0] = 0 → fderiv ℝ f ![-1, 0, 0] ![0, 0, 1] = 0 → l ≤ fderiv ℝ f ![-1, 0, 0] ![0, -1, 0] →
    prLocalAt f n γ len ![-1, 0, 0] := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz.main <;> assumption)

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∀ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ → 0 < r →
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
    ∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → ∃ η : ℝ, 0 < η ∧ ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ →
      (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0) →
      Filter.Tendsto (fun ε : ℝ => prI f χ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (prL n γ len χ)) := by
  intro f A B l hf hl hbd htr κ r n γ len hκ hr hA z hz
  have hH : prHyp f A B l := ⟨hf, hl, hbd, htr⟩
  by_cases h0 : f z = 0
  · obtain ⟨V, hV, hVz, hd2, hd1⟩ := lr_frame f A B l hH z hz h0
    obtain ⟨hH', hA'⟩ := lr_hyp V hV f A B l hH _ κ r n γ len hA
    have hz0 : (fun x => f (V *ᵥ x)) ![-1, 0, 0] = 0 := by simp only [hVz]; exact h0
    have hloc := lz (fun x => f (V *ᵥ x)) A B l hH' κ r n (fun j t => Vᵀ *ᵥ γ j t) len hκ hr hA' hz0 hd2 hd1
    exact lr_int V hV f hf n γ len z hVz hloc
  · exact lo_far f A B l hH κ r n γ len hκ hr hA z hz h0




end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local
