import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_meas2
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_mono
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_mono
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs

/-! node C2CELLS2_whole_c2_layout assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout

theorem c2_meas2 :
    ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → MeasurableSet {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_meas2.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_meas2.main <;> assumption)

theorem c2_sep :
    ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → c2Separates {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.main <;> assumption)

theorem c2_frames :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∃ κ r : ℝ, 0 ≤ κ ∧ 0 < r ∧ c2FrameOK {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (c2Frame f) κ r := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames.main <;> assumption)

theorem c2_mask :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∃ K ρ : ℝ, 0 < ρ ∧ c2MaskOK {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (c2Frame f) K ρ := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask.main <;> assumption)

theorem c2_arcs :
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
    ∃ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ ∧ 0 < r ∧ c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} P κ r n γ len := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs.main <;> assumption)

theorem c2_arcs_mono :
    ∀ (Z : Set (Fin 3 → ℝ)) (P κ κ' r r' : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ),
    κ ≤ κ' → r' ≤ r → 0 < r' → c2ArcSystem Z P κ r n γ len → c2ArcSystem Z P κ' r' n γ len := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_mono.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_mono.main <;> assumption)

theorem c2_frames_mono :
    ∀ (Z : Set (Fin 3 → ℝ)) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (κ κ' r r' : ℝ),
    κ ≤ κ' → r' ≤ r → c2FrameOK Z U κ r → c2FrameOK Z U κ' r' := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_mono.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_mono.main <;> assumption)

theorem c2_cells :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ κ' τ C : ℝ, 0 ≤ κ' ∧ 0 ≤ C ∧ 0 < τ ∧ c2ShortLayout Ω P κ' τ C := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells.main <;> assumption)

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
    ∃ κ τ C : ℝ, 0 ≤ κ ∧ 0 ≤ C ∧ 0 < τ ∧ c2ShortLayout {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} P κ τ C := by
  intro f A B l P hf hl hbd htr sg hlim
  obtain ⟨κ1, r1, hκ1, hr1, hF⟩ := c2_frames f A B l P hf hl hbd htr
  obtain ⟨K, ρ, hρ, hM⟩ := c2_mask f A B l P hf hl hbd htr
  obtain ⟨κ2, r2, n, γ, len, hκ2, hr2, hA⟩ := c2_arcs f A B l P hf hl hbd htr hlim
  have hr : 0 < min r1 r2 := lt_min hr1 hr2
  have hA' := c2_arcs_mono _ P κ2 (max κ1 κ2) r2 (min r1 r2) n γ len (le_max_right _ _) (min_le_right _ _) hr hA
  have hF' := c2_frames_mono _ (c2Frame f) κ1 (max κ1 κ2) r1 (min r1 r2) (le_max_left _ _) (min_le_left _ _) hF
  exact c2_cells _ _ P (max κ1 κ2) (min r1 r2) K ρ n γ len (c2Frame f) (c2_meas2 f hf.continuous)
    (le_max_of_le_left hκ1) hr hρ hA' hF' hM (c2_sep f hf.continuous)


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout
