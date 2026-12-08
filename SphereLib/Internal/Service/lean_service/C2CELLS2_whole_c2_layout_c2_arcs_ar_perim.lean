import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_glue
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs

/-! node C2CELLS2_whole_c2_layout_c2_arcs_ar_perim assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim

theorem pr_local :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∀ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ → 0 < r →
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
    ∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → ∃ η : ℝ, 0 < η ∧ ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ →
      (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0) →
      Filter.Tendsto (fun ε : ℝ => prI f χ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (prL n γ len χ)) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local.main <;> assumption)

theorem pr_glue :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∀ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ → 0 < r →
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
    (∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → ∃ η : ℝ, 0 < η ∧ ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ →
        (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0) →
        Filter.Tendsto (fun ε : ℝ => prI f χ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (prL n γ len χ))) →
    Filter.Tendsto (fun ε : ℝ => prI f (fun _ => 1) ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (prL n γ len (fun _ => 1))) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_glue.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_glue.main <;> assumption)

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    let sg : (Fin 3 → ℝ) → ℝ := fun x =>
      Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)
    Filter.Tendsto
      (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
          sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
    ∀ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ → 0 < r →
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len → P = ∑ j, len j := by
  intro f A B l P hf hl hbd htr sg hlim κ r n γ len hκ hr hA
  have hloc := pr_local f A B l hf hl hbd htr κ r n γ len hκ hr hA
  have hglob := pr_glue f A B l hf hl hbd htr κ r n γ len hκ hr hA hloc
  have hI : (fun ε : ℝ => prI f (fun _ => 1) ε) = (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
        sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) := by
    funext ε; simp only [prI, prSg, mul_one]; rfl
  have hL : prL n γ len (fun _ => 1) = ∑ j, len j := by
    simp only [prL, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [hI, hL] at hglob
  exact tendsto_nhds_unique hlim hglob




end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim
