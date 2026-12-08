import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_loops
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs

/-! node C2CELLS2_whole_c2_layout_c2_arcs assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs

theorem ar_compact :
    ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → IsCompact {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact.main <;> assumption)

theorem ar_unit :
    ∀ f : (Fin 3 → ℝ) → ℝ, ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, z ⬝ᵥ z = 1 := fun f z hz => hz.1

theorem ar_flow :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∃ (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ), 0 ≤ κ ∧ 0 < r ∧ c2Flow {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} Φ κ r := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.main <;> assumption)

theorem ar_loops :
    ∀ (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ), IsCompact Z → (∀ z ∈ Z, z ⬝ᵥ z = 1) →
    0 ≤ κ → 0 < r → c2Flow Z Φ κ r →
    ∃ (κ' r' : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ' ∧ 0 < r' ∧
      c2ArcSystem Z (∑ j, len j) κ' r' n γ len := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_loops.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_loops.main <;> assumption)

theorem ar_perim :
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
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len → P = ∑ j, len j := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim.main <;> assumption)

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
    ∃ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ ∧ 0 < r ∧ c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} P κ r n γ len := by
  intro f A B l P hf hl hbd htr sg hlim
  obtain ⟨Φ, κ, r, hκ, hr, hΦ⟩ := ar_flow f A B l P hf hl hbd htr
  obtain ⟨κ', r', n, γ, len, hκ', hr', hA⟩ :=
    ar_loops _ Φ κ r (ar_compact f hf.continuous) (ar_unit f) hκ hr hΦ
  have hP := ar_perim f A B l P hf hl hbd htr hlim κ' r' n γ len hκ' hr' hA
  exact ⟨κ', r', n, γ, len, hκ', hr', hP ▸ hA⟩




end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs
