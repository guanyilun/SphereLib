import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_frame
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_mask_mk_so3 of blueprint C2CELLS2_whole_c2_layout_c2_mask -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_so3

/-- The tangential part of the gradient at a unit vector z: g - (g·z) z. -/
noncomputable def c2Tang (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  c2Grad f z - (c2Grad f z ⬝ᵥ z) • z

/-- `c2Nrm` is the normalisation of `c2Tang`. -/
theorem c2Nrm_eq (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) :
    c2Nrm f z = (Real.sqrt (c2Tang f z ⬝ᵥ c2Tang f z))⁻¹ • c2Tang f z := rfl

theorem grad_dot (f : (Fin 3 → ℝ) → ℝ) (z v : Fin 3 → ℝ) :
    c2Grad f z ⬝ᵥ v = fderiv ℝ f z v :=
  (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower.grad_dot f z v).symm

theorem tang_dot_z (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) :
    c2Tang f z ⬝ᵥ z = 0 := by
  change (c2Grad f z - (c2Grad f z ⬝ᵥ z) • z) ⬝ᵥ z = 0
  rw [sub_dotProduct, smul_dotProduct, hz]
  ring

theorem tang_dot_v (f : (Fin 3 → ℝ) → ℝ) (z v : Fin 3 → ℝ) (hperp : v ⬝ᵥ z = 0) :
    c2Tang f z ⬝ᵥ v = fderiv ℝ f z v := by
  change (c2Grad f z - (c2Grad f z ⬝ᵥ z) • z) ⬝ᵥ v = fderiv ℝ f z v
  have hzp : z ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hperp
  rw [sub_dotProduct, smul_dotProduct, hzp, smul_zero, sub_zero]
  exact grad_dot f z v

theorem tang_ne (f : (Fin 3 → ℝ) → ℝ) (z v : Fin 3 → ℝ)
    (hperp : v ⬝ᵥ z = 0) (hlt : 0 < fderiv ℝ f z v) : c2Tang f z ≠ 0 := by
  intro h
  have h1 := tang_dot_v f z v hperp
  rw [h, zero_dotProduct] at h1
  linarith

/-- A nonzero tangent vector normalises to a unit vector. -/
theorem smul_unit (s : ℝ) (T : Fin 3 → ℝ) (hs0 : s ≠ 0) (hss : s * s = T ⬝ᵥ T) :
    (s⁻¹ • T) ⬝ᵥ (s⁻¹ • T) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, ← hss]
  simp only [smul_eq_mul]
  calc s⁻¹ * (s⁻¹ * (s * s)) = (s⁻¹ * s) * (s⁻¹ * s) := by ring
    _ = (1:ℝ) * 1 := by rw [inv_mul_cancel₀ hs0]
    _ = 1 := by ring

theorem nrm_unit (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (hne : c2Tang f z ≠ 0) :
    c2Nrm f z ⬝ᵥ c2Nrm f z = 1 := by
  rw [c2Nrm_eq]
  set s := Real.sqrt (c2Tang f z ⬝ᵥ c2Tang f z) with hs
  have hpos : 0 < c2Tang f z ⬝ᵥ c2Tang f z :=
    SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_frame.pf_dot_self_pos hne
  have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hpos
  have hs0 : s ≠ 0 := ne_of_gt hspos
  have hss : s * s = c2Tang f z ⬝ᵥ c2Tang f z := by
    rw [hs]; exact Real.mul_self_sqrt (le_of_lt hpos)
  exact smul_unit s (c2Tang f z) hs0 hss

theorem nrm_dot_z (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1)
    (hne : c2Tang f z ≠ 0) : c2Nrm f z ⬝ᵥ z = 0 := by
  rw [c2Nrm_eq, smul_dotProduct, tang_dot_z f z hz]
  simp only [smul_eq_mul, mul_zero]

theorem frame_diag (z n : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) (hn : n ⬝ᵥ n = 1)
    (hnz : n ⬝ᵥ z = 0) :
    ∀ r : Fin 3, (![z, crossProduct n z, n] : Fin 3 → Fin 3 → ℝ) r ⬝ᵥ
      (![z, crossProduct n z, n] : Fin 3 → Fin 3 → ℝ) r = 1 := by
  have hzn : z ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact hnz
  intro r
  fin_cases r <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
  · exact hz
  · rw [cross_dot_cross, hn, hz, hnz, hzn]; ring
  · exact hn

theorem frame_off (z n : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) (hn : n ⬝ᵥ n = 1)
    (hnz : n ⬝ᵥ z = 0) :
    ∀ p q : Fin 3, p = q ∨ (![z, crossProduct n z, n] : Fin 3 → Fin 3 → ℝ) p ⬝ᵥ
      (![z, crossProduct n z, n] : Fin 3 → Fin 3 → ℝ) q = 0 := by
  have hzn : z ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact hnz
  have hzn2 : crossProduct n z ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact dot_cross_self n z
  have hzn3 : crossProduct n z ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact dot_self_cross n z
  intro p q
  fin_cases p <;> fin_cases q <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
  · exact Or.inl (by simp)
  · exact Or.inr (dot_cross_self n z)
  · exact Or.inr hzn
  · exact Or.inr hzn2
  · exact Or.inl (by simp)
  · exact Or.inr hzn3
  · exact Or.inr hnz
  · exact Or.inr (dot_self_cross n z)
  · exact Or.inl (by simp)

theorem frame_det (z n : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) (hn : n ⬝ᵥ n = 1)
    (hnz : n ⬝ᵥ z = 0) : Matrix.det ![z, crossProduct n z, n] = 1 := by
  have hzn : z ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact hnz
  rw [← triple_product_eq_det z (crossProduct n z) n]
  rw [cross_cross_eq_smul_sub_smul, hn, hzn]
  simp only [one_smul, zero_smul, sub_zero]
  exact hz

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0},
      c2Frame f z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro f A B l _P _hcd hl _hbdd htr z hz
  have hset : z ⬝ᵥ z = 1 ∧ f z = 0 := Set.mem_ofPred.mp hz
  have hzz : z ⬝ᵥ z = 1 := hset.1
  obtain ⟨v, hvv, hvz, hlv⟩ := htr z hzz hset.2
  have hgt : 0 < fderiv ℝ f z v := lt_of_lt_of_le hl hlv
  have hne : c2Tang f z ≠ 0 := tang_ne f z v hvz hgt
  have hnn : c2Nrm f z ⬝ᵥ c2Nrm f z = 1 := nrm_unit f z hne
  have hnz : c2Nrm f z ⬝ᵥ z = 0 := nrm_dot_z f z hzz hne
  change (Matrix.of fun r col => (![z, crossProduct (c2Nrm f z) z, c2Nrm f z] col) r) ∈
    Matrix.specialOrthogonalGroup (Fin 3) ℝ
  refine SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_frame.pf_frame_SO3
    ![z, crossProduct (c2Nrm f z) z, c2Nrm f z] ?_ ?_ ?_
  · exact frame_diag z (c2Nrm f z) hzz hnn hnz
  · exact frame_off z (c2Nrm f z) hzz hnn hnz
  · exact frame_det z (c2Nrm f z) hzz hnn hnz


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_so3
