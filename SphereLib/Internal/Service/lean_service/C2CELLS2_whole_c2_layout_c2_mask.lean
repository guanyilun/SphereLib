import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_so3
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_taylor
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_band
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs

/-! node C2CELLS2_whole_c2_layout_c2_mask assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask

theorem mk_lower :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, l ≤ c2Gs f z := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower.main <;> assumption)

theorem mk_so3 :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, c2Frame f z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_so3.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_so3.main <;> assumption)

theorem mk_taylor :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∃ K₁ ρ₁ : ℝ, 0 ≤ K₁ ∧ 0 < ρ₁ ∧ ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ δ : ℝ, 0 < δ → δ < ρ₁ →
      ∀ p ∈ (SphereLib.Slepian.rotCell δ 1 (c2Frame f z) ∪ SphereLib.Slepian.rotCell δ (-1) (c2Frame f z)),
        |f (SphereLib.Slepian.toSphere p.1 p.2) - c2Gs f z * ((c2Frame f z).transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤
          K₁ * δ ^ 2 := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_taylor.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_taylor.main <;> assumption)

theorem mk_band :
    ∀ (F : (Fin 3 → ℝ) → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (δ c E : ℝ), Continuous F →
    U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ → 0 < δ → δ ≤ 1 → 0 < c → 0 ≤ E →
    (∀ p ∈ (SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U),
      |F (SphereLib.Slepian.toSphere p.1 p.2) - c * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E) →
    SphereLib.Slepian.regionArea (symmDiff ({p : ℝ × ℝ | 0 ≤ F (SphereLib.Slepian.toSphere p.1 p.2)} ∩ (SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U))
      (SphereLib.Slepian.rotCell δ 1 U)) ≤ 4 * δ * (E / c) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_band.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_band.main <;> assumption)

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∃ K ρ : ℝ, 0 < ρ ∧ c2MaskOK {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (c2Frame f) K ρ := by
  intro f A B l P hf hl hbd htr
  obtain ⟨K₁, ρ₁, hK₁, hρ₁, hT⟩ := mk_taylor f A B l P hf hl hbd htr
  refine ⟨4 * K₁ / l, min ρ₁ 1, lt_min hρ₁ one_pos, ?_⟩
  intro z hz δ hδ hδρ
  have hδ1 : δ < ρ₁ := lt_of_lt_of_le hδρ (min_le_left _ _)
  have hδ2 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδρ (min_le_right _ _))
  have hc : l ≤ c2Gs f z := mk_lower f A B l P hf hl hbd htr z hz
  have hcpos : 0 < c2Gs f z := lt_of_lt_of_le hl hc
  have hE : 0 ≤ K₁ * δ ^ 2 := mul_nonneg hK₁ (sq_nonneg δ)
  have h := mk_band f (c2Frame f z) δ (c2Gs f z) (K₁ * δ ^ 2) hf.continuous
    (mk_so3 f A B l P hf hl hbd htr z hz) hδ hδ2 hcpos hE (hT z hz δ hδ hδ1)
  refine le_trans h ?_
  have h1 : K₁ * δ ^ 2 / c2Gs f z ≤ K₁ * δ ^ 2 / l := div_le_div_of_nonneg_left hE hl hc
  have h2 : 4 * δ * (K₁ * δ ^ 2 / l) = 4 * K₁ / l * δ ^ 3 := by ring
  calc 4 * δ * (K₁ * δ ^ 2 / c2Gs f z) ≤ 4 * δ * (K₁ * δ ^ 2 / l) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * K₁ / l * δ ^ 3 := h2




end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask
