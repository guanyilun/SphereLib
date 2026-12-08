import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_so3
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_col
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_lip
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_flat
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs

/-! node C2CELLS2_whole_c2_layout_c2_frames assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames

theorem fr_so3 :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, c2Frame f z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_so3.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_so3.main <;> assumption)

theorem fr_col :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (i : Fin 3), c2Frame f z i 0 = z i := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_col.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_col.main <;> assumption)

theorem fr_lip :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∃ κ₁ r₁ : ℝ, 0 ≤ κ₁ ∧ 0 < r₁ ∧ ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ w ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, c2gd z w ≤ r₁ →
      ∀ i k, |c2Frame f z i k - c2Frame f w i k| ≤ κ₁ * c2gd z w := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_lip.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_lip.main <;> assumption)

theorem fr_flat :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∃ κ₂ r₂ : ℝ, 0 ≤ κ₂ ∧ 0 < r₂ ∧ ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ w ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, c2gd z w ≤ r₂ →
      |∑ i, w i * c2Frame f z i 2| ≤ κ₂ * c2gd z w ^ 2 := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_flat.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_flat.main <;> assumption)

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∃ κ r : ℝ, 0 ≤ κ ∧ 0 < r ∧ c2FrameOK {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (c2Frame f) κ r := by
  intro f A B l P hf hl hbd htr
  obtain ⟨κ₁, r₁, hκ₁, hr₁, hL⟩ := fr_lip f A B l P hf hl hbd htr
  obtain ⟨κ₂, r₂, hκ₂, hr₂, hF⟩ := fr_flat f A B l P hf hl hbd htr
  refine ⟨max κ₁ κ₂, min r₁ r₂, le_max_of_le_left hκ₁, lt_min hr₁ hr₂, ?_, ?_, ?_⟩
  · exact fr_so3 f A B l P hf hl hbd htr
  · intro z _ i; exact fr_col f z i
  · intro z hz w hw hd
    have hg : 0 ≤ c2gd z w := Real.arccos_nonneg _
    refine ⟨fun i k => ?_, ?_⟩
    · exact le_trans (hL z hz w hw (le_trans hd (min_le_left _ _)) i k)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hg)
    · exact le_trans (hF z hz w hw (le_trans hd (min_le_right _ _)))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))




end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames
