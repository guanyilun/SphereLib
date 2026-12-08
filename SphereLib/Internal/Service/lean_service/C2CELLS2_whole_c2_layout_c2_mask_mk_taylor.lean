import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower
import SphereLib.Internal.Service.lean_service.ROTCROSS_whole
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_so3
import SphereLib.Internal.Service.lean_service.C2CROSS2
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_mask_mk_taylor of blueprint C2CELLS2_whole_c2_layout_c2_mask -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_taylor

-- Stage A: elementary facts (unit vectors, constants, gradient bounds, frame)

theorem sphere_dot_abs_le (x z : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hz : z ⬝ᵥ z = 1) :
    |z ⬝ᵥ x| ≤ 1 := by
  have h := SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2.cs3 z x
  rw [hz, hx, mul_one] at h
  have h2 : (z ⬝ᵥ x) ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using h
  have h3 : |z ⬝ᵥ x| ≤ |(1:ℝ)| := sq_le_sq.mp h2
  simpa using h3

theorem eq_of_unit_dot_one (x z : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hz : z ⬝ᵥ z = 1)
    (h : z ⬝ᵥ x = 1) : x = z := by
  have key : (x - z) ⬝ᵥ (x - z) = 0 := by
    simp only [sub_dotProduct, SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2.dot_sub_right]
    rw [SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2.dot_comm x z, hz, h, hx]
    ring
  have hex : ∀ i : Fin 3, x i = z i := by
    intro i
    have hsum0 : ∑ j : Fin 3, (x j - z j) ^ 2 = 0 := by
      simpa [dotProduct, Pi.sub_apply, pow_two] using key
    have hle : (x i - z i) ^ 2 ≤ ∑ j : Fin 3, (x j - z j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j - z j)) (Finset.mem_univ i)
    nlinarith [sq_nonneg (x i - z i)]
  funext i
  exact hex i

theorem AB_nonneg (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) : 0 ≤ A ∧ 0 ≤ B := by
  have he : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have h := hbd ![1, 0, 0] he ![1, 0, 0] ![1, 0, 0] he he
  exact ⟨le_trans (abs_nonneg _) h.2, le_trans (abs_nonneg _) h.1⟩

theorem grad_dot_eq (f : (Fin 3 → ℝ) → ℝ) (z v : Fin 3 → ℝ) :
    fderiv ℝ f z v
      = SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z ⬝ᵥ v :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower.grad_dot f z v

theorem gdot_le_B (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (z v : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) (hv : v ⬝ᵥ v = 1) :
    |SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z ⬝ᵥ v| ≤ B := by
  have h := (hbd z hz v v hv hv).1
  rw [← grad_dot_eq]
  exact h

theorem y_unit (f : (Fin 3 → ℝ) → ℝ) (z x : Fin 3 → ℝ)
    (hU : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z
        ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hx : x ⬝ᵥ x = 1) :
    ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose *ᵥ x)
        ⬝ᵥ ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose *ᵥ x) = 1 := by
  rw [SphereLib.Internal.Service.lean_service.ROTCROSS_whole.so3_dot
    (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z) hU x x]
  exact hx

theorem refCell_parts {δ s : ℝ} {y : Fin 3 → ℝ}
    (h : y ∈ SphereLib.Slepian.refCell δ s) :
    |Real.arctan (y 1 / y 0)| < δ / 2 ∧ 0 < y 0 ∧ 0 < s * Real.arcsin (y 2)
      ∧ s * Real.arcsin (y 2) < δ := by
  exact h

theorem gs_pos_of_trans
    (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ) (hcd : ContDiff ℝ 2 f) (hl : 0 < l)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (z : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) (hfz : f z = 0) :
    0 < SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z := by
  have h := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower.main
    f A B l P hcd hl hbd htr z (Set.mem_ofPred.mpr ⟨hz, hfz⟩)
  exact lt_of_lt_of_le hl h

theorem nrm_eq (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Nrm f z
      = (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z)⁻¹
          • (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z
              - (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z ⬝ᵥ z)
                  • z) := rfl

theorem gs_id (f : (Fin 3 → ℝ) → ℝ) (x z : Fin 3 → ℝ)
    (hgs : 0 < SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z
        * ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
            *ᵥ x) 2
      = (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z) ⬝ᵥ (x - z)
          + ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z) ⬝ᵥ z)
              * (1 - z ⬝ᵥ x) := by
  have h1 : ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
      *ᵥ x) 2
      = dotProduct (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Nrm f z) x := by
    simp [Matrix.mulVec_apply, Matrix.transpose_apply,
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame,
      Matrix.of_apply, dotProduct, Fin.sum_univ_three]
  rw [h1]
  have h2 : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z
        * dotProduct (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Nrm f z) x
      = (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z
          - (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z ⬝ᵥ z) • z)
          ⬝ᵥ x := by
    rw [nrm_eq, smul_dotProduct, smul_eq_mul, ← mul_assoc]
    rw [mul_inv_cancel₀ (ne_of_gt hgs), one_mul]
  rw [h2]
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_sub]
  ring

theorem frame_col0 (f : (Fin 3 → ℝ) → ℝ) (z x : Fin 3 → ℝ) :
    ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose *ᵥ x) 0
      = z ⬝ᵥ x := by
  simp [Matrix.mulVec_apply, Matrix.transpose_apply,
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame,
    Matrix.of_apply, dotProduct, Fin.sum_univ_three]
-- Stage B1: arc calculus helpers (from probe1) + arc geometry

theorem myconv (f : (Fin 3 → ℝ) → ℝ) (x a b : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ f) x a b = iteratedFDeriv ℝ 2 f x ![a, b] := by
  have h : iteratedFDeriv ℝ 2 f x ![a, b]
      = fderiv ℝ (fderiv ℝ f) x (![a, b] 0) (![a, b] 1) :=
    iteratedFDeriv_two_apply f x ![a, b]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h.symm

theorem t1 (z W : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun s => Real.cos s • z + Real.sin s • W)
      ((-Real.sin s) • z + (Real.cos s) • W) s :=
  ((Real.hasDerivAt_cos s).smul_const z).add ((Real.hasDerivAt_sin s).smul_const W)

theorem t2a (z : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun s => (-Real.sin s) • z) ((-Real.cos s) • z) s :=
  ((Real.hasDerivAt_sin s).neg).smul_const z

theorem t2b (W : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun s => (Real.cos s) • W) ((-Real.sin s) • W) s :=
  (Real.hasDerivAt_cos s).smul_const W

theorem t2 (z W : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun s => (-Real.sin s) • z + (Real.cos s) • W)
      ((-Real.cos s) • z + (-Real.sin s) • W) s :=
  (t2a z s).add (t2b W s)

theorem arc_h2 (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (z W : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt
      (fun t => fderiv ℝ f (Real.cos t • z + Real.sin t • W) ((-Real.sin t) • z + (Real.cos t) • W))
      (fderiv ℝ f (Real.cos s • z + Real.sin s • W) ((-Real.cos s) • z + (-Real.sin s) • W)
        + iteratedFDeriv ℝ 2 f (Real.cos s • z + Real.sin s • W)
            ![(-Real.sin s) • z + (Real.cos s) • W, (-Real.sin s) • z + (Real.cos s) • W]) s := by
  have hG := t1 z W s
  have hG1 := t2 z W s
  have hcf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdf : Differentiable ℝ (fderiv ℝ f) := hcf.differentiable (by norm_num)
  have hc : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (Real.cos s • z + Real.sin s • W))
      (Real.cos s • z + Real.sin s • W) := (hdf _).hasFDerivAt
  have h1 : HasDerivAt (fun t => fderiv ℝ f (Real.cos t • z + Real.sin t • W))
      (fderiv ℝ (fderiv ℝ f) (Real.cos s • z + Real.sin s • W) ((-Real.sin s) • z + (Real.cos s) • W)) s :=
    HasFDerivAt.comp_hasDerivAt s hc hG
  have hclm : HasFDerivAt
      (fun t => (fderiv ℝ f (Real.cos t • z + Real.sin t • W)) ((-Real.sin t) • z + (Real.cos t) • W))
      ((fderiv ℝ f (Real.cos s • z + Real.sin s • W)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ ((-Real.cos s) • z + (-Real.sin s) • W))
        + (ContinuousLinearMap.toSpanSingleton ℝ
            (fderiv ℝ (fderiv ℝ f) (Real.cos s • z + Real.sin s • W) ((-Real.sin s) • z + (Real.cos s) • W))).flip
          ((-Real.sin s) • z + (Real.cos s) • W)) s :=
    HasFDerivAt.clm_apply h1.hasFDerivAt hG1.hasFDerivAt
  have hfinal : HasDerivAt
      (fun t => (fderiv ℝ f (Real.cos t • z + Real.sin t • W)) ((-Real.sin t) • z + (Real.cos t) • W))
      (((fderiv ℝ f (Real.cos s • z + Real.sin s • W)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ ((-Real.cos s) • z + (-Real.sin s) • W))
        + (ContinuousLinearMap.toSpanSingleton ℝ
            (fderiv ℝ (fderiv ℝ f) (Real.cos s • z + Real.sin s • W) ((-Real.sin s) • z + (Real.cos s) • W))).flip
          ((-Real.sin s) • z + (Real.cos s) • W)) 1) s :=
    hclm.hasDerivAt
  convert hfinal using 1
  simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.flip_apply, one_smul]
  rw [myconv]

theorem smul_dot_add (z W : Fin 3 → ℝ) (a b c d : ℝ) :
    (a • z + b • W) ⬝ᵥ (c • z + d • W)
      = a * c * (z ⬝ᵥ z) + b * d * (W ⬝ᵥ W) + a * d * (z ⬝ᵥ W) + b * c * (W ⬝ᵥ z) := by
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem arc_unit_eq (z W : Fin 3 → ℝ) (t : ℝ) (hz : z ⬝ᵥ z = 1) (hW : W ⬝ᵥ W = 1)
    (hzW : z ⬝ᵥ W = 0) :
    (Real.cos t • z + Real.sin t • W) ⬝ᵥ (Real.cos t • z + Real.sin t • W) = 1 := by
  rw [smul_dot_add, hz, hW, hzW, dotProduct_comm W z, hzW]
  nlinarith [Real.cos_sq_add_sin_sq t]

theorem arcp_unit_eq (z W : Fin 3 → ℝ) (t : ℝ) (hz : z ⬝ᵥ z = 1) (hW : W ⬝ᵥ W = 1)
    (hzW : z ⬝ᵥ W = 0) :
    ((-Real.sin t) • z + (Real.cos t) • W) ⬝ᵥ ((-Real.sin t) • z + (Real.cos t) • W) = 1 := by
  rw [smul_dot_add, hz, hW, hzW, dotProduct_comm W z, hzW]
  nlinarith [Real.cos_sq_add_sin_sq t]

theorem neg_arc (z W : Fin 3 → ℝ) (t : ℝ) :
    (-Real.cos t) • z + (-Real.sin t) • W
      = -(Real.cos t • z + Real.sin t • W) := by
  rw [neg_smul, neg_smul, neg_add]

theorem arc_first (f : (Fin 3 → ℝ) → ℝ) (hcd : ContDiff ℝ 2 f) (z W : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => f (Real.cos s • z + Real.sin s • W))
      (fderiv ℝ f (Real.cos t • z + Real.sin t • W) ((-Real.sin t) • z + (Real.cos t) • W)) t := by
  have hG := t1 z W t
  have hd : Differentiable ℝ f := hcd.differentiable (by norm_num)
  have hc : HasFDerivAt f (fderiv ℝ f (Real.cos t • z + Real.sin t • W))
      (Real.cos t • z + Real.sin t • W) := (hd _).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt t hc hG

theorem arc_second_bound (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (z W : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) (hW : W ⬝ᵥ W = 1) (hzW : z ⬝ᵥ W = 0) (t : ℝ) :
    |fderiv ℝ f (Real.cos t • z + Real.sin t • W) ((-Real.cos t) • z + (-Real.sin t) • W)
      + iteratedFDeriv ℝ 2 f (Real.cos t • z + Real.sin t • W)
          ![(-Real.sin t) • z + (Real.cos t) • W, (-Real.sin t) • z + (Real.cos t) • W]|
      ≤ A + B := by
  have hgu : (Real.cos t • z + Real.sin t • W) ⬝ᵥ (Real.cos t • z + Real.sin t • W) = 1 :=
    arc_unit_eq z W t hz hW hzW
  have hpu : ((-Real.sin t) • z + (Real.cos t) • W) ⬝ᵥ ((-Real.sin t) • z + (Real.cos t) • W)
      = 1 := arcp_unit_eq z W t hz hW hzW
  have h1 := hbd (Real.cos t • z + Real.sin t • W) hgu
    ((-Real.sin t) • z + (Real.cos t) • W) ((-Real.sin t) • z + (Real.cos t) • W) hpu hpu
  have h2 := hbd (Real.cos t • z + Real.sin t • W) hgu
    (Real.cos t • z + Real.sin t • W) (Real.cos t • z + Real.sin t • W) hgu hgu
  have hneg : fderiv ℝ f (Real.cos t • z + Real.sin t • W)
        ((-Real.cos t) • z + (-Real.sin t) • W)
      = - fderiv ℝ f (Real.cos t • z + Real.sin t • W) (Real.cos t • z + Real.sin t • W) := by
    rw [neg_arc, map_neg]
  have h3 : |fderiv ℝ f (Real.cos t • z + Real.sin t • W)
      ((-Real.cos t) • z + (-Real.sin t) • W)| ≤ B := by
    rw [hneg, abs_neg]
    exact h2.1
  have h4 : |iteratedFDeriv ℝ 2 f (Real.cos t • z + Real.sin t • W)
      ![(-Real.sin t) • z + (Real.cos t) • W, (-Real.sin t) • z + (Real.cos t) • W]| ≤ A := h1.2
  have h5 := abs_add_le (fderiv ℝ f (Real.cos t • z + Real.sin t • W)
      ((-Real.cos t) • z + (-Real.sin t) • W))
    (iteratedFDeriv ℝ 2 f (Real.cos t • z + Real.sin t • W)
      ![(-Real.sin t) • z + (Real.cos t) • W, (-Real.sin t) • z + (Real.cos t) • W])
  linarith
-- Stage B2: arc Taylor bound |f(γ θ) - f z - θ * fderiv f z W| <= (A + B) * θ^2

theorem arc_taylor (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (hcd : ContDiff ℝ 2 f)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (z W : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) (hW : W ⬝ᵥ W = 1) (hzW : z ⬝ᵥ W = 0)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    |f (Real.cos θ • z + Real.sin θ • W) - f z - θ * fderiv ℝ f z W| ≤ (A + B) * θ ^ 2 := by
  have hAB : 0 ≤ A + B :=
    le_trans (abs_nonneg _) (arc_second_bound f A B hbd z W hz hW hzW 0)
  have hq : ∀ t : ℝ, HasDerivAt (fun s => f (Real.cos s • z + Real.sin s • W))
      (fderiv ℝ f (Real.cos t • z + Real.sin t • W) ((-Real.sin t) • z + (Real.cos t) • W)) t :=
    fun t => arc_first f hcd z W t
  have hstep1 : ∀ u ∈ Set.Icc 0 θ,
      |fderiv ℝ f (Real.cos u • z + Real.sin u • W) ((-Real.sin u) • z + (Real.cos u) • W)
        - fderiv ℝ f z W| ≤ (A + B) * u := by
    intro u hu
    have hmvt : ‖(fderiv ℝ f (Real.cos u • z + Real.sin u • W)
            ((-Real.sin u) • z + (Real.cos u) • W))
        - (fderiv ℝ f (Real.cos (0:ℝ) • z + Real.sin (0:ℝ) • W)
            ((-Real.sin (0:ℝ)) • z + (Real.cos (0:ℝ)) • W))‖ ≤ (A + B) * ‖u - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (x := (0:ℝ)) (y := u)
        (f := fun t => fderiv ℝ f (Real.cos t • z + Real.sin t • W)
          ((-Real.sin t) • z + (Real.cos t) • W))
        (f' := fun t => fderiv ℝ f (Real.cos t • z + Real.sin t • W)
            ((-Real.cos t) • z + (-Real.sin t) • W)
          + iteratedFDeriv ℝ 2 f (Real.cos t • z + Real.sin t • W)
              ![(-Real.sin t) • z + (Real.cos t) • W, (-Real.sin t) • z + (Real.cos t) • W])
        (C := A + B) (fun t _ => (arc_h2 f hcd z W t).hasDerivWithinAt)
        (fun t _ => by
          simp only [Real.norm_eq_abs]
          exact arc_second_bound f A B hbd z W hz hW hzW t)
        (convex_Icc 0 u) ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
    simp only [Real.norm_eq_abs, sub_zero] at hmvt
    rw [abs_of_nonneg hu.1] at hmvt
    have h0 : fderiv ℝ f (Real.cos (0:ℝ) • z + Real.sin (0:ℝ) • W)
        ((-Real.sin (0:ℝ)) • z + (Real.cos (0:ℝ)) • W) = fderiv ℝ f z W := by
      simp
    rw [h0] at hmvt
    exact hmvt
  have hpsi : ∀ t : ℝ, HasDerivAt
      (fun s => f (Real.cos s • z + Real.sin s • W) - f z - s * fderiv ℝ f z W)
      (fderiv ℝ f (Real.cos t • z + Real.sin t • W) ((-Real.sin t) • z + (Real.cos t) • W)
        - fderiv ℝ f z W) t := by
    intro t
    have h1 : HasDerivAt (fun s => f (Real.cos s • z + Real.sin s • W) - f z)
        (fderiv ℝ f (Real.cos t • z + Real.sin t • W) ((-Real.sin t) • z + (Real.cos t) • W)) t := by
      have h := (hq t).sub (hasDerivAt_const t (f z))
      rw [sub_zero] at h
      exact h
    have h2 : HasDerivAt (fun s => s * fderiv ℝ f z W) (fderiv ℝ f z W) t := by
      have h := (hasDerivAt_id' t).mul_const (fderiv ℝ f z W)
      rw [one_mul] at h
      exact h
    exact h1.sub h2
  have h : |f (Real.cos θ • z + Real.sin θ • W) - f z - θ * fderiv ℝ f z W|
      ≤ (A + B) * θ ^ 2 := by
    have hmvt : ‖(f (Real.cos θ • z + Real.sin θ • W) - f z - θ * fderiv ℝ f z W)
        - (f (Real.cos (0:ℝ) • z + Real.sin (0:ℝ) • W) - f z - (0:ℝ) * fderiv ℝ f z W)‖
        ≤ (A + B) * θ * ‖θ - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (x := (0:ℝ)) (y := θ)
        (f := fun s => f (Real.cos s • z + Real.sin s • W) - f z - s * fderiv ℝ f z W)
        (f' := fun t => fderiv ℝ f (Real.cos t • z + Real.sin t • W)
          ((-Real.sin t) • z + (Real.cos t) • W) - fderiv ℝ f z W)
        (C := (A + B) * θ) (fun t _ => (hpsi t).hasDerivWithinAt)
        (fun t ht => by
          simp only [Real.norm_eq_abs]
          exact le_trans (hstep1 t ⟨ht.1, ht.2⟩)
            (mul_le_mul_of_nonneg_left ht.2 hAB))
        (convex_Icc 0 θ) ⟨le_rfl, hθ⟩ ⟨hθ, le_rfl⟩
    have h0 : f (Real.cos (0:ℝ) • z + Real.sin (0:ℝ) • W) - f z
        - (0:ℝ) * fderiv ℝ f z W = 0 := by
      simp
    simp only [Real.norm_eq_abs, sub_zero] at hmvt
    rw [h0, sub_zero] at hmvt
    rw [abs_of_nonneg hθ] at hmvt
    have key : (A + B) * θ * θ = (A + B) * θ ^ 2 := by ring
    rw [key] at hmvt
    exact hmvt
  exact h
-- Stage C: trig bounds and the tangent vector W

theorem theta_trig (θ : ℝ) (hθ : 0 ≤ θ) (hθ2 : θ ≤ 2) :
    |θ - Real.sin θ| ≤ θ ^ 2 ∧ 0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 := by
  have h1 : |θ - Real.sin θ| ≤ θ ^ 3 / 6 := by
    have h := Real.abs_sub_sin_le θ
    rwa [abs_of_nonneg hθ] at h
  have h1' : θ ^ 3 / 6 ≤ θ ^ 2 := by
    have hpow : θ ^ 3 = θ ^ 2 * θ := by ring
    have h6 : θ ≤ 6 := by linarith
    have h : 0 ≤ θ ^ 2 * (6 - θ) := mul_nonneg (sq_nonneg θ) (by linarith)
    rw [hpow, div_le_iff₀ (by norm_num : (0:ℝ) < 6)]
    nlinarith
  have h2 : 1 - Real.cos θ ≤ θ ^ 2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := θ)
    nlinarith [sq_nonneg θ]
  have h3 : 0 ≤ 1 - Real.cos θ := by
    have h := Real.cos_le_one θ
    linarith
  exact ⟨le_trans h1 h1', h3, h2⟩

theorem one_sub_cos (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h1 : Real.cos (2 * (x / 2)) = 2 * Real.cos (x / 2) ^ 2 - 1 := Real.cos_two_mul _
  have h2 : Real.cos (x / 2) ^ 2 = 1 - Real.sin (x / 2) ^ 2 := Real.cos_sq' _
  rw [show (2:ℝ) * (x / 2) = x by ring] at h1
  rw [h2] at h1
  nlinarith

theorem sin_ge_half (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : x / 2 ≤ Real.sin x := by
  have h := Real.sin_ge_sub_cube hx
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  have h3 : x ^ 3 ≤ x := by
    rw [show x ^ 3 = x * x ^ 2 by ring]
    nlinarith
  have h4 : x ^ 3 / 6 ≤ x / 6 := by
    rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 6)]
    exact h3
  linarith

theorem arccos_sq_le (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.arccos c ^ 2 ≤ 8 * (1 - c) := by
  have hθ0 : 0 ≤ Real.arccos c := Real.arccos_nonneg _
  have hθ : Real.arccos c ≤ Real.pi / 2 := (Real.arccos_le_pi_div_two).2 hc
  have hθ2 : Real.arccos c ≤ 2 := le_trans hθ (by have := Real.pi_le_four; linarith)
  have hcos : Real.cos (Real.arccos c) = c :=
    Real.cos_arccos (by have := Real.pi_pos; linarith) hc1
  have hs := sin_ge_half (Real.arccos c / 2) (by positivity) (by linarith)
  have hone := one_sub_cos (Real.arccos c)
  rw [hcos] at hone
  nlinarith [sq_nonneg (Real.sin (Real.arccos c / 2))]

theorem W_props (x z : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hz : z ⬝ᵥ z = 1)
    (hc : 0 < z ⬝ᵥ x) (hc1 : z ⬝ᵥ x < 1) :
    let c := z ⬝ᵥ x
    let θ := Real.arccos c
    let W : Fin 3 → ℝ := (Real.sin θ)⁻¹ • (x - c • z)
    0 < Real.sin θ ∧ W ⬝ᵥ W = 1 ∧ W ⬝ᵥ z = 0
      ∧ Real.cos θ • z + Real.sin θ • W = x
      ∧ 0 ≤ θ ∧ θ ≤ 2 ∧ θ ^ 2 ≤ 8 * (1 - c) := by
  intro c θ W
  have hc1' : -1 ≤ c := by
    change -1 ≤ z ⬝ᵥ x
    linarith
  have hc1'' : c ≤ 1 := by
    change z ⬝ᵥ x ≤ 1
    exact le_of_lt hc1
  have hcos : Real.cos θ = c := by
    change Real.cos (Real.arccos (z ⬝ᵥ x)) = z ⬝ᵥ x
    exact Real.cos_arccos hc1' hc1''
  have hθ0 : 0 ≤ θ := by
    change 0 ≤ Real.arccos (z ⬝ᵥ x)
    exact Real.arccos_nonneg _
  have hθ2 : θ ≤ 2 := by
    change Real.arccos (z ⬝ᵥ x) ≤ 2
    have h1 : Real.arccos (z ⬝ᵥ x) ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (le_of_lt hc)
    have h2 : Real.pi ≤ (4:ℝ) := Real.pi_le_four
    linarith
  have hθsq : θ ^ 2 ≤ 8 * (1 - c) := by
    change Real.arccos (z ⬝ᵥ x) ^ 2 ≤ 8 * (1 - z ⬝ᵥ x)
    exact arccos_sq_le (z ⬝ᵥ x) (le_of_lt hc) hc1''
  have hsin : 0 < Real.sin θ := by
    change 0 < Real.sin (Real.arccos (z ⬝ᵥ x))
    rw [Real.sin_arccos]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hsne : Real.sin θ ≠ 0 := ne_of_gt hsin
  have hsq : Real.sin θ ^ 2 = 1 - c ^ 2 := by
    change Real.sin (Real.arccos (z ⬝ᵥ x)) ^ 2 = 1 - (z ⬝ᵥ x) ^ 2
    rw [Real.sin_arccos]
    exact Real.sq_sqrt (by nlinarith)
  have hvec : (x - c • z) ⬝ᵥ (x - c • z) = 1 - c ^ 2 := by
    change (x - (z ⬝ᵥ x) • z) ⬝ᵥ (x - (z ⬝ᵥ x) • z) = 1 - (z ⬝ᵥ x) ^ 2
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x z, hz, hx]
    ring
  have hWz : W ⬝ᵥ z = 0 := by
    change ((Real.sin θ)⁻¹ • (x - c • z)) ⬝ᵥ z = 0
    rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, hz]
    rw [dotProduct_comm x z]
    change (Real.sin θ)⁻¹ * ((z ⬝ᵥ x - z ⬝ᵥ x * 1) : ℝ) = 0
    ring
  have hWW : W ⬝ᵥ W = 1 := by
    change ((Real.sin θ)⁻¹ • (x - c • z)) ⬝ᵥ ((Real.sin θ)⁻¹ • (x - c • z)) = 1
    have hss : Real.sin θ * Real.sin θ = (x - c • z) ⬝ᵥ (x - c • z) := by
      rw [← pow_two, hsq, ← hvec]
    exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_so3.smul_unit
      (Real.sin θ) (x - c • z) hsne hss
  have hsum : Real.cos θ • z + Real.sin θ • W = x := by
    change Real.cos θ • z + Real.sin θ • ((Real.sin θ)⁻¹ • (x - c • z)) = x
    rw [hcos, smul_smul, mul_inv_cancel₀ hsne, one_smul]
    exact add_sub_cancel (c • z) x
  exact ⟨hsin, hWW, hWz, hsum, hθ0, hθ2, hθsq⟩
-- Stage D: cell geometry: y in refCell implies 1 - y 0 <= delta^2

theorem y_norm {y : Fin 3 → ℝ} (hy : y ⬝ᵥ y = 1) : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
  rw [dotProduct, Fin.sum_univ_three] at hy
  ring_nf at hy ⊢
  exact hy

theorem abs_y2_lt (s δ : ℝ) (y : Fin 3 → ℝ) (hs : s = 1 ∨ s = -1) (hy : y ⬝ᵥ y = 1)
    (h1 : 0 < s * Real.arcsin (y 2)) (h2 : s * Real.arcsin (y 2) < δ) : |y 2| < δ := by
  have habs : |Real.arcsin (y 2)| < δ := by
    have h3 : |s * Real.arcsin (y 2)| < δ := abs_lt.mpr ⟨by linarith, h2⟩
    rw [abs_mul] at h3
    rcases hs with rfl | rfl <;> simp at h3 <;> simpa using h3
  have hsq : y 2 ^ 2 ≤ 1 := by have := y_norm hy; nlinarith
  have hone : |y 2| ≤ 1 :=
    abs_le_of_sq_le_sq (by simpa using hsq) (by norm_num)
  have hsin : Real.sin (Real.arcsin (y 2)) = y 2 :=
    Real.sin_arcsin (abs_le.mp hone).1 (abs_le.mp hone).2
  have hsinle : |Real.sin (Real.arcsin (y 2))| ≤ |Real.arcsin (y 2)| := Real.abs_sin_le_abs
  rw [hsin] at hsinle
  linarith

theorem tan_le_two (u : ℝ) (hu : |u| ≤ 1 / 2) : |Real.tan u| ≤ 2 * |u| := by
  by_cases hu0 : u = 0
  · subst u; simp
  have hlt : |u| < Real.pi / 2 := by
    have h1 : |u| < 1 := lt_of_le_of_lt hu (by norm_num)
    have h2 : (1:ℝ) ≤ Real.pi / 2 := by have h := Real.pi_gt_three; linarith
    linarith
  have hcos : 0 < Real.cos u := by
    apply Real.cos_pos_of_mem_Ioo
    have h := abs_lt.mp hlt
    exact ⟨h.1, h.2⟩
  have hcos2 : 1 / 2 ≤ Real.cos u := by
    have h1 : Real.cos (Real.pi / 3) ≤ Real.cos |u| := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) ?_ ?_
      · have h := Real.pi_pos; linarith
      · have h := Real.pi_gt_three; linarith
    rw [Real.cos_abs] at h1
    rwa [Real.cos_pi_div_three] at h1
  have hdiv : |Real.sin u / Real.cos u| = |Real.sin u| / |Real.cos u| := abs_div ..
  calc |Real.tan u| = |Real.sin u / Real.cos u| := by rw [Real.tan_eq_sin_div_cos]
    _ = |Real.sin u| / |Real.cos u| := hdiv
    _ ≤ |u| / |Real.cos u| := div_le_div_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _)
    _ = |u| / Real.cos u := by rw [abs_of_nonneg (le_of_lt hcos)]
    _ ≤ |u| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hcos2
    _ = 2 * |u| := by ring

theorem cell_y1 (y : Fin 3 → ℝ) (δ : ℝ) (hy0 : 0 < y 0) (_hδ0 : 0 < δ) (hδ : δ < 1)
    (h : |Real.arctan (y 1 / y 0)| < δ / 2) : |y 1| < y 0 * δ := by
  have hy1 : y 1 = y 0 * Real.tan (Real.arctan (y 1 / y 0)) := by
    rw [Real.tan_arctan]
    field_simp
  have hle : |Real.arctan (y 1 / y 0)| ≤ 1 / 2 := by linarith
  have htan : |Real.tan (Real.arctan (y 1 / y 0))| ≤ 2 * |Real.arctan (y 1 / y 0)| :=
    tan_le_two (Real.arctan (y 1 / y 0)) hle
  have habsy : |y 0 * Real.tan (Real.arctan (y 1 / y 0))|
      = y 0 * |Real.tan (Real.arctan (y 1 / y 0))| := by
    rw [abs_mul, abs_of_pos hy0]
  rw [hy1, habsy]
  have key : y 0 * |Real.tan (Real.arctan (y 1 / y 0))|
      ≤ y 0 * (2 * |Real.arctan (y 1 / y 0)|) :=
    mul_le_mul_of_nonneg_left htan (le_of_lt hy0)
  have key2 : y 0 * (2 * |Real.arctan (y 1 / y 0)|) < y 0 * δ := by
    have h2 : 2 * |Real.arctan (y 1 / y 0)| < δ := by linarith
    exact mul_lt_mul_of_pos_left h2 hy0
  linarith

theorem y0_close {δ s : ℝ} {y : Fin 3 → ℝ} (hy : y ⬝ᵥ y = 1) (hδ0 : 0 < δ) (hδ : δ < 1)
    (hs : s = 1 ∨ s = -1)
    (h : |Real.arctan (y 1 / y 0)| < δ / 2 ∧ 0 < y 0 ∧ 0 < s * Real.arcsin (y 2)
        ∧ s * Real.arcsin (y 2) < δ) :
    1 - y 0 ≤ δ ^ 2 := by
  rcases h with ⟨hlt, hy0, h3, h3'⟩
  have hunit : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := y_norm hy
  have abs_y2 : |y 2| < δ := abs_y2_lt s δ y hs hy h3 h3'
  have abs_y1 : |y 1| < y 0 * δ := cell_y1 y δ hy0 hδ0 hδ hlt
  have hy0le : y 0 ≤ 1 := by
    have hsq1 : y 0 ^ 2 ≤ 1 := by nlinarith
    have habs1 : |y 0| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hsq1) (by norm_num)
    rw [abs_of_pos hy0] at habs1
    exact habs1
  have hsq : y 1 ^ 2 + y 2 ^ 2 ≤ δ ^ 2 * (1 + y 0) := by
    have s1 : y 1 ^ 2 ≤ (y 0 * δ) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (le_of_lt hy0) (le_of_lt hδ0))]
        exact le_of_lt abs_y1)
    have s2 : y 2 ^ 2 ≤ δ ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (le_of_lt hδ0)]
        exact le_of_lt abs_y2)
    nlinarith
  have key : (1 - y 0) * (1 + y 0) ≤ δ ^ 2 * (1 + y 0) := by
    have h1 : 1 - y 0 ^ 2 = y 1 ^ 2 + y 2 ^ 2 := by nlinarith [hunit]
    nlinarith
  have hpos : 0 < 1 + y 0 := by linarith
  exact le_of_mul_le_mul_right key hpos
-- Stage E: assembly

theorem cell_geo (f : (Fin 3 → ℝ) → ℝ) (z x : Fin 3 → ℝ) (δ s : ℝ)
    (hU : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z
        ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hz : z ⬝ᵥ z = 1) (hx : x ⬝ᵥ x = 1) (hδ0 : 0 < δ) (hδ : δ < 1) (hs : s = 1 ∨ s = -1)
    (h : Matrix.mulVec
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose x
        ∈ SphereLib.Slepian.refCell δ s) :
    0 < z ⬝ᵥ x ∧ z ⬝ᵥ x ≤ 1 ∧ 1 - z ⬝ᵥ x ≤ δ ^ 2 := by
  have hyunit : ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
      *ᵥ x) ⬝ᵥ ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
      *ᵥ x) = 1 := y_unit f z x hU hx
  have hparts := refCell_parts h
  have hy0 : ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
      *ᵥ x) 0 = z ⬝ᵥ x := frame_col0 f z x
  have h1 : 0 < z ⬝ᵥ x := by rw [← hy0]; exact hparts.2.1
  have h2 : z ⬝ᵥ x ≤ 1 :=
    le_trans (le_abs_self (z ⬝ᵥ x)) (sphere_dot_abs_le x z hx hz)
  have h3 : 1 - z ⬝ᵥ x ≤ δ ^ 2 := by
    have hcl : 1 - ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
        *ᵥ x) 0 ≤ δ ^ 2 :=
      y0_close hyunit hδ0 hδ hs ⟨hparts.1, hparts.2.1, hparts.2.2.1, hparts.2.2.2⟩
    rw [hy0] at hcl
    exact hcl
  exact ⟨h1, h2, h3⟩

theorem case_one (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (z x : Fin 3 → ℝ) (δ : ℝ)
    (hz : z ⬝ᵥ z = 1) (hfz : f z = 0) (hx : x ⬝ᵥ x = 1) (hcz : z ⬝ᵥ x = 1)
    (hgs : 0 < SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z) :
    |f x - SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z
        * ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
          *ᵥ x) 2| ≤ 100 * (A + B + 1) * δ ^ 2 := by
  have hAB := AB_nonneg f A B hbd
  have hxeq : x = z := eq_of_unit_dot_one x z hx hz hcz
  rw [hxeq]
  rw [gs_id f z z hgs]
  have hzid : (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z) ⬝ᵥ (z - z)
      + ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Grad f z) ⬝ᵥ z)
        * (1 - z ⬝ᵥ z) = 0 := by
    rw [sub_self, dotProduct_zero, hz, sub_self, mul_zero, add_zero]
  rw [hzid, hfz, sub_self, abs_zero]
  refine mul_nonneg ?_ (sq_nonneg δ)
  nlinarith [hAB.1, hAB.2]

theorem case_two (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (hcd : ContDiff ℝ 2 f)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (z x : Fin 3 → ℝ) (δ : ℝ)
    (hz : z ⬝ᵥ z = 1) (hfz : f z = 0) (hx : x ⬝ᵥ x = 1)
    (hcz0 : 0 < z ⬝ᵥ x) (hcz1 : z ⬝ᵥ x < 1) (hdelta : 1 - z ⬝ᵥ x ≤ δ ^ 2)
    (hgs : 0 < SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z) :
    |f x - SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z
        * ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
          *ᵥ x) 2| ≤ 100 * (A + B + 1) * δ ^ 2 := by
  have hAB := AB_nonneg f A B hbd
  set c : ℝ := z ⬝ᵥ x
  set θ : ℝ := Real.arccos c
  set W : Fin 3 → ℝ := (Real.sin θ)⁻¹ • (x - c • z)
  have hcz0' : 0 < z ⬝ᵥ x := hcz0
  have hcz1' : z ⬝ᵥ x < 1 := hcz1
  have hdelta' : 1 - z ⬝ᵥ x ≤ δ ^ 2 := hdelta
  have hWP : 0 < Real.sin θ ∧ W ⬝ᵥ W = 1 ∧ W ⬝ᵥ z = 0
      ∧ Real.cos θ • z + Real.sin θ • W = x
      ∧ 0 ≤ θ ∧ θ ≤ 2 ∧ θ ^ 2 ≤ 8 * (1 - c) :=
    W_props x z hx hz hcz0 hcz1
  rcases hWP with ⟨hsin, hWW, hWz, hsum, hθ0, hθ2, hθsq⟩
  have hθsq' : θ ^ 2 ≤ 8 * (1 - z ⬝ᵥ x) := hθsq
  have hθ8 : θ ^ 2 ≤ 8 * δ ^ 2 := by
    have h2 : 8 * (1 - z ⬝ᵥ x) ≤ 8 * δ ^ 2 := mul_le_mul_of_nonneg_left hdelta' (by norm_num)
    linarith [hθsq']
  have htrig := theta_trig θ hθ0 hθ2
  have hWz' : z ⬝ᵥ W = 0 := by rw [dotProduct_comm]; exact hWz
  have htay : |f x - f z - θ * fderiv ℝ f z W| ≤ (A + B) * θ ^ 2 := by
    have h := arc_taylor f A B hcd hbd z W hz hWW hWz' θ hθ0
    rw [hsum] at h
    exact h
  have hWb : |fderiv ℝ f z W| ≤ B := by
    rw [grad_dot_eq]
    exact gdot_le_B f A B hbd z W hz hWW
  have hzb : |fderiv ℝ f z z| ≤ B := by
    rw [grad_dot_eq]
    exact gdot_le_B f A B hbd z z hz hz
  have hvec : x - z = (Real.cos θ - 1) • z + Real.sin θ • W := by
    rw [← hsum, sub_smul, one_smul]
    abel
  have hgd : fderiv ℝ f z (x - z) = (Real.cos θ - 1) * fderiv ℝ f z z
      + Real.sin θ * fderiv ℝ f z W := by
    rw [hvec]
    have hadd := (fderiv ℝ f z).map_add ((Real.cos θ - 1) • z) (Real.sin θ • W)
    rw [hadd, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hid : f x
        - SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z
          * ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
            *ᵥ x) 2
      = (f x - f z - θ * fderiv ℝ f z W)
        + (θ - Real.sin θ) * fderiv ℝ f z W
        + (1 - Real.cos θ) * fderiv ℝ f z z
        - fderiv ℝ f z z * (1 - z ⬝ᵥ x) := by
    rw [gs_id f x z hgs, ← grad_dot_eq f z (x - z), ← grad_dot_eq f z z, hgd, hfz]
    ring
  have ha1 : |(f x - f z - θ * fderiv ℝ f z W)
        + ((θ - Real.sin θ) * fderiv ℝ f z W)|
      ≤ |f x - f z - θ * fderiv ℝ f z W| + |(θ - Real.sin θ) * fderiv ℝ f z W| :=
    abs_add_le _ _
  have ha2 : |(f x - f z - θ * fderiv ℝ f z W)
        + ((θ - Real.sin θ) * fderiv ℝ f z W)
        + ((1 - Real.cos θ) * fderiv ℝ f z z)|
      ≤ |(f x - f z - θ * fderiv ℝ f z W)
          + ((θ - Real.sin θ) * fderiv ℝ f z W)|
        + |(1 - Real.cos θ) * fderiv ℝ f z z| := abs_add_le _ _
  have ha3 : |(f x - f z - θ * fderiv ℝ f z W)
        + ((θ - Real.sin θ) * fderiv ℝ f z W)
        + ((1 - Real.cos θ) * fderiv ℝ f z z)
        - (fderiv ℝ f z z * (1 - z ⬝ᵥ x))|
      ≤ |(f x - f z - θ * fderiv ℝ f z W)
          + ((θ - Real.sin θ) * fderiv ℝ f z W)
          + ((1 - Real.cos θ) * fderiv ℝ f z z)|
        + |fderiv ℝ f z z * (1 - z ⬝ᵥ x)| := by
    have h := abs_add_le
      ((f x - f z - θ * fderiv ℝ f z W) + ((θ - Real.sin θ) * fderiv ℝ f z W)
        + ((1 - Real.cos θ) * fderiv ℝ f z z)) (-(fderiv ℝ f z z * (1 - z ⬝ᵥ x)))
    rw [abs_neg] at h
    rwa [sub_eq_add_neg]
  have hb1 : |(θ - Real.sin θ) * fderiv ℝ f z W| ≤ θ ^ 2 * B := by
    rw [abs_mul]
    exact mul_le_mul htrig.1 hWb (abs_nonneg _) (sq_nonneg _)
  have hb2 : |(1 - Real.cos θ) * fderiv ℝ f z z| ≤ θ ^ 2 * B := by
    rw [abs_mul, abs_of_nonneg htrig.2.1]
    exact mul_le_mul htrig.2.2 hzb (abs_nonneg _) (sq_nonneg _)
  have hb3 : |fderiv ℝ f z z * (1 - z ⬝ᵥ x)| ≤ B * δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - z ⬝ᵥ x by linarith [hcz1'])]
    exact mul_le_mul hzb hdelta' (by linarith [hcz1']) hAB.2
  rw [hid]
  have hsum2 : |(f x - f z - θ * fderiv ℝ f z W)
      + ((θ - Real.sin θ) * fderiv ℝ f z W)
      + ((1 - Real.cos θ) * fderiv ℝ f z z)
      - (fderiv ℝ f z z * (1 - z ⬝ᵥ x))|
      ≤ |f x - f z - θ * fderiv ℝ f z W| + |(θ - Real.sin θ) * fderiv ℝ f z W|
        + |(1 - Real.cos θ) * fderiv ℝ f z z| + |fderiv ℝ f z z * (1 - z ⬝ᵥ x)| := by
    linarith [ha1, ha2, ha3]
  have hcore : |f x - f z - θ * fderiv ℝ f z W| + |(θ - Real.sin θ) * fderiv ℝ f z W|
      + |(1 - Real.cos θ) * fderiv ℝ f z z| + |fderiv ℝ f z z * (1 - z ⬝ᵥ x)|
      ≤ (A + B) * θ ^ 2 + θ ^ 2 * B + θ ^ 2 * B + B * δ ^ 2 := by
    linarith [htay, hb1, hb2, hb3]
  have hAB2 : 0 ≤ A + 3 * B := by nlinarith [hAB.1, hAB.2]
  have hstep : (A + B) * θ ^ 2 + θ ^ 2 * B + θ ^ 2 * B ≤ 8 * (A + 3 * B) * δ ^ 2 := by
    have heq : (A + B) * θ ^ 2 + θ ^ 2 * B + θ ^ 2 * B = (A + 3 * B) * θ ^ 2 := by ring
    rw [heq]
    have := mul_le_mul_of_nonneg_left hθ8 hAB2
    nlinarith
  have hfin : 8 * (A + 3 * B) * δ ^ 2 + B * δ ^ 2 ≤ 100 * (A + B + 1) * δ ^ 2 := by
    have h1 : 8 * (A + 3 * B) + B ≤ 100 * (A + B + 1) := by nlinarith [hAB.1, hAB.2]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
  linarith
-- Stage F: main

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∃ K₁ ρ₁ : ℝ, 0 ≤ K₁ ∧ 0 < ρ₁ ∧
      ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ δ : ℝ, 0 < δ → δ < ρ₁ →
        ∀ p ∈ (SphereLib.Slepian.rotCell δ 1
                (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z) ∪
              SphereLib.Slepian.rotCell δ (-1)
                (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z)),
          |f (SphereLib.Slepian.toSphere p.1 p.2)
              - SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z
                * ((SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z).transpose
                    *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2|
            ≤ K₁ * δ ^ 2 := by
  intro f A B l P hcd hl hbd htr
  have hAB := AB_nonneg f A B hbd
  refine ⟨100 * (A + B + 1), 1, ?_, by norm_num, ?_⟩
  · nlinarith [hAB.1, hAB.2]
  · intro z hz0 δ hδ0 hδρ p hp
    have hzz : z ⬝ᵥ z = 1 ∧ f z = 0 := Set.mem_ofPred.mp hz0
    have hU : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Frame f z
        ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_so3.main
        f A B l P hcd hl hbd htr z hz0
    have hxs : SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 1 :=
      SphereLib.Internal.Service.lean_service.C2CROSS2.toSphere_norm p.1 p.2
    have hgs : 0 < SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs.c2Gs f z :=
      gs_pos_of_trans f A B l P hcd hl hbd htr z hzz.1 hzz.2
    have hgeo : 0 < z ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2
        ∧ z ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 ≤ 1
        ∧ 1 - z ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 ≤ δ ^ 2 := by
      rcases (Set.mem_union p _ _).mp hp with hp1 | hp2
      · exact cell_geo f z (SphereLib.Slepian.toSphere p.1 p.2) δ 1 hU hzz.1 hxs hδ0 hδρ
          (Or.inl rfl) (Set.mem_ofPred.mp hp1)
      · exact cell_geo f z (SphereLib.Slepian.toSphere p.1 p.2) δ (-1) hU hzz.1 hxs hδ0 hδρ
          (Or.inr rfl) (Set.mem_ofPred.mp hp2)
    by_cases hcz : z ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 1
    · exact case_one f A B hbd z (SphereLib.Slepian.toSphere p.1 p.2) δ hzz.1 hzz.2 hxs hcz hgs
    · have hczlt : z ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 < 1 :=
        lt_of_le_of_ne hgeo.2.1 hcz
      exact case_two f A B hcd hbd z (SphereLib.Slepian.toSphere p.1 p.2) δ hzz.1 hzz.2 hxs
        hgeo.1 hczlt hgeo.2.2 hgs


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_taylor
