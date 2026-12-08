import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CROSS2
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_so3
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_frames_fr_lip of blueprint C2CELLS2_whole_c2_layout_c2_frames -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_lip

-- Part 1: great-circle machinery (verified in parent scratch s4.lean) and
-- time-parameterised mean-value lemmas.

noncomputable def gc (z u : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := Real.cos t • z + Real.sin t • u
noncomputable def gd (z u : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := -Real.sin t • z + Real.cos t • u

lemma gc_zero (z u : Fin 3 → ℝ) : gc z u 0 = z := by simp [gc]
lemma gd_zero (z u : Fin 3 → ℝ) : gd z u 0 = u := by simp [gd]

lemma gc_hasDeriv (z u : Fin 3 → ℝ) (t : ℝ) : HasDerivAt (gc z u) (gd z u t) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.cos s • z) (-Real.sin t • z) t :=
    (Real.hasDerivAt_cos t).smul_const z
  have h2 : HasDerivAt (fun s : ℝ => Real.sin s • u) (Real.cos t • u) t :=
    (Real.hasDerivAt_sin t).smul_const u
  exact h1.add h2

lemma gd_hasDeriv (z u : Fin 3 → ℝ) (t : ℝ) : HasDerivAt (gd z u) (- gc z u t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -Real.sin s • z) (-Real.cos t • z) t :=
    ((Real.hasDerivAt_sin t).neg).smul_const z
  have h2 : HasDerivAt (fun s : ℝ => Real.cos s • u) (-Real.sin t • u) t :=
    (Real.hasDerivAt_cos t).smul_const u
  have h := h1.add h2
  have key : (-Real.cos t • z + -Real.sin t • u) = - gc z u t := by
    simp [gc, neg_smul, neg_add, add_comm]
  rw [key] at h
  exact h

lemma gc_unit (z u : Fin 3 → ℝ) (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (t : ℝ) : gc z u t ⬝ᵥ gc z u t = 1 := by
  have huz : u ⬝ᵥ z = 0 := by rw [dotProduct_comm, hzu]
  rw [gc]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hzz, huu, hzu, huz]
  nlinarith [Real.cos_sq_add_sin_sq t]

lemma gd_unit (z u : Fin 3 → ℝ) (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (t : ℝ) : gd z u t ⬝ᵥ gd z u t = 1 := by
  have huz : u ⬝ᵥ z = 0 := by rw [dotProduct_comm, hzu]
  rw [gd]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hzz, huu, hzu, huz]
  nlinarith [Real.cos_sq_add_sin_sq t]

lemma gc_comp_bound (z u : Fin 3 → ℝ) (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (t : ℝ) (i : Fin 3) : |gc z u t i| ≤ 1 := by
  have h := gc_unit z u hzz huu hzu t
  have h1 : (gc z u t i) ^ 2 ≤ ∑ j : Fin 3, (gc z u t j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ j : Fin 3, (gc z u t j) ^ 2 = gc z u t ⬝ᵥ gc z u t := by
    rw [dotProduct]; simp only [sq]
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith

lemma gd_comp_bound (z u : Fin 3 → ℝ) (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (t : ℝ) (i : Fin 3) : |gd z u t i| ≤ 1 := by
  have h := gd_unit z u hzz huu hzu t
  have h1 : (gd z u t i) ^ 2 ≤ ∑ j : Fin 3, (gd z u t j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ j : Fin 3, (gd z u t j) ^ 2 = gd z u t ⬝ᵥ gd z u t := by
    rw [dotProduct]; simp only [sq]
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith

lemma mvt0 {ψ ψ' : ℝ → ℝ} {a C : ℝ} (_ha : 0 ≤ a)
    (hψ : ∀ t : ℝ, t ∈ Set.Icc 0 a → HasDerivAt ψ (ψ' t) t)
    (hb : ∀ t : ℝ, t ∈ Set.Ico 0 a → |ψ' t| ≤ C) :
    ∀ t : ℝ, t ∈ Set.Icc 0 a → |ψ t - ψ 0| ≤ C * t := by
  intro t ht
  have hcont : ContinuousOn ψ (Set.Icc 0 a) :=
    fun x hx => (hψ x hx).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Set.Ico (0:ℝ) a, HasDerivWithinAt ψ (ψ' x) (Set.Ici x) x :=
    fun x hx => (hψ x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment (f := ψ) (f' := ψ') (C := C)
    (a := (0:ℝ)) (b := a) hcont hder hb t ht
  simpa [sub_zero] using h

lemma single_unit (i : Fin 3) : (Pi.single i (1:ℝ)) ⬝ᵥ (Pi.single i (1:ℝ)) = 1 := by
  rw [dotProduct]
  simp [Pi.single_apply]

lemma dot3 (u w : Fin 3 → ℝ) (au aw : ℝ) (hu : ∀ i : Fin 3, |u i| ≤ au)
    (hw : ∀ i : Fin 3, |w i| ≤ aw) : |u ⬝ᵥ w| ≤ 3 * au * aw := by
  rw [dotProduct]
  have h1 : |∑ i : Fin 3, u i * w i| ≤ ∑ i : Fin 3, |u i * w i| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i : Fin 3, |u i * w i| = |u 0 * w 0| + |u 1 * w 1| + |u 2 * w 2| := by
    rw [Fin.sum_univ_three]
  have h3 : |u 0 * w 0| + |u 1 * w 1| + |u 2 * w 2| ≤ 3 * au * aw := by
    rw [abs_mul, abs_mul, abs_mul]
    nlinarith [hu 0, hu 1, hu 2, hw 0, hw 1, hw 2,
      abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2),
      abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]
  linarith

lemma df_eq_dot (f : (Fin 3 → ℝ) → ℝ) (x v : Fin 3 → ℝ) :
    fderiv ℝ f x v = v ⬝ᵥ c2Grad f x := by
  have h := SphereLib.Internal.Service.lean_service.C2CROSS2.lin_apply3 (fderiv ℝ f x) v
  simp only [c2Grad, dotProduct, Fin.sum_univ_three]
  exact h

lemma fderiv_fderiv_apply (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x w v : Fin 3 → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = iteratedFDeriv ℝ 2 f x ![w, v] := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) := h1.differentiable (by norm_num)
  have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := (h2 x).hasFDerivAt
  have h4 : HasFDerivAt (fun _ : Fin 3 → ℝ => v)
      (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) x := hasFDerivAt_const v x
  have h5 := h3.clm_apply h4
  have h6 := h5.fderiv
  rw [h6]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, ContinuousLinearMap.flip_apply, add_zero]
  rw [iteratedFDeriv_two_apply]
  simp

lemma fderiv_circle (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (z u v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ f (gc z u s) v)
      (iteratedFDeriv ℝ 2 f (gc z u t) ![gd z u t, v]) t := by
  have h1 : ContDiff ℝ 1 (fun y => fderiv ℝ f y v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) (gc z u t) :=
    h1.differentiable (by norm_num) (gc z u t)
  have h3 : HasFDerivAt (fun y => fderiv ℝ f y v)
      (fderiv ℝ (fun y => fderiv ℝ f y v) (gc z u t)) (gc z u t) := h2.hasFDerivAt
  have h5 := h3.comp_hasDerivAt (f := gc z u) (f' := gd z u t) (x := t) (gc_hasDeriv z u t)
  have h6 : fderiv ℝ (fun y => fderiv ℝ f y v) (gc z u t) (gd z u t)
      = iteratedFDeriv ℝ 2 f (gc z u t) ![gd z u t, v] :=
    fderiv_fderiv_apply f hf (gc z u t) (gd z u t) v
  rw [h6] at h5
  change HasDerivAt (fun s => fderiv ℝ f (gc z u s) v) _ t
  exact h5

lemma gc_comp_deriv (z u : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun q => gc z u q i) (gd z u s i) s := by
  have d1 : HasDerivAt (fun q => Real.cos q * z i) (-Real.sin s * z i) s :=
    (Real.hasDerivAt_cos s).mul_const (z i)
  have d2 : HasDerivAt (fun q => Real.sin q * u i) (Real.cos s * u i) s :=
    (Real.hasDerivAt_sin s).mul_const (u i)
  have d := d1.add d2
  have heq : (fun q : ℝ => gc z u q i) = (fun q : ℝ => Real.cos q * z i + Real.sin q * u i) := by
    funext q
    simp [gc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]
  have hgd : gd z u s i = -Real.sin s * z i + Real.cos s * u i := by
    simp [gd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq, hgd]
  exact d

lemma gc_distT (z u : Fin 3 → ℝ) (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (T : ℝ) (hT : 0 ≤ T) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (i : Fin 3) :
    |gc z u t i - gc z u 0 i| ≤ t := by
  have hstep : ∀ s : ℝ, s ∈ Set.Icc 0 T → HasDerivAt (fun q => gc z u q i) (gd z u s i) s := by
    intro s _hs
    exact gc_comp_deriv z u i s
  have hbound : ∀ s : ℝ, s ∈ Set.Ico 0 T → |gd z u s i| ≤ 1 := by
    intro s _hs
    exact gd_comp_bound z u hzz huu hzu s i
  have h := mvt0 (C := (1:ℝ)) (a := T) hT hstep hbound t ht
  simpa using h

lemma grad_lipT (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (z u : Fin 3 → ℝ) (T : ℝ) (t : ℝ) (i : Fin 3)
    (hf : ContDiff ℝ 2 f) (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (hT : 0 ≤ T) (ht : t ∈ Set.Icc 0 T) :
    |c2Grad f (gc z u t) i - c2Grad f z i| ≤ A * t := by
  have hunit : ∀ s : ℝ, gc z u s ⬝ᵥ gc z u s = 1 := gc_unit z u hzz huu hzu
  have hgd : ∀ s : ℝ, gd z u s ⬝ᵥ gd z u s = 1 := gd_unit z u hzz huu hzu
  have hstep : ∀ s : ℝ, s ∈ Set.Icc 0 T →
      HasDerivAt (fun q => fderiv ℝ f (gc z u q) (Pi.single i 1))
        (iteratedFDeriv ℝ 2 f (gc z u s) ![gd z u s, Pi.single i 1]) s := by
    intro s _hs
    exact fderiv_circle f hf z u (Pi.single i 1) s
  have hbound : ∀ s : ℝ, s ∈ Set.Ico 0 T →
      |iteratedFDeriv ℝ 2 f (gc z u s) ![gd z u s, Pi.single i 1]| ≤ A := by
    intro s _hs
    exact (hbd (gc z u s) (hunit s) (gd z u s) (Pi.single i 1) (hgd s) (single_unit i)).2
  have h : |fderiv ℝ f (gc z u t) (Pi.single i 1) - fderiv ℝ f (gc z u 0) (Pi.single i 1)|
      ≤ A * t := mvt0 (C := A) (a := T) hT hstep hbound t ht
  simpa [c2Grad, gc_zero] using h

-- Part 2: the tangential gradient tg, and its Lipschitz bound along the great circle.

noncomputable def tg (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  c2Grad f x - (c2Grad f x ⬝ᵥ x) • x

lemma dot_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  show (0:ℝ) ≤ ∑ i : Fin 3, x i * x i
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma dot_swap (a b c d : Fin 3 → ℝ) :
    a ⬝ᵥ b - c ⬝ᵥ d = a ⬝ᵥ (b - d) + (a - c) ⬝ᵥ d := by
  rw [dotProduct_sub, sub_dotProduct]; ring

lemma comp_abs_le_one (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (i : Fin 3) : |x i| ≤ 1 := by
  have h1 : (x i) ^ 2 ≤ ∑ j : Fin 3, (x j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ j : Fin 3, (x j) ^ 2 = x ⬝ᵥ x := by rw [dotProduct]; simp only [sq]
  rw [h2] at h1
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith

lemma tg_apply (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    tg f x i = c2Grad f x i - (c2Grad f x ⬝ᵥ x) * x i := by
  rw [tg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

lemma nrm_apply (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    c2Nrm f x i = tg f x i / Real.sqrt (tg f x ⬝ᵥ tg f x) := by
  have h1 : c2Nrm f x = (Real.sqrt (tg f x ⬝ᵥ tg f x))⁻¹ • tg f x :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_so3.c2Nrm_eq f x
  rw [h1, Pi.smul_apply, smul_eq_mul]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

lemma grad_comp_le (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (hx : x ⬝ᵥ x = 1) : |c2Grad f x i| ≤ B := by
  have h := (hbd x hx (Pi.single i 1) (Pi.single i 1) (single_unit i) (single_unit i)).1
  change |fderiv ℝ f x (Pi.single i 1)| ≤ B
  exact h

lemma dot_self_le (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (x : Fin 3 → ℝ)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (hx : x ⬝ᵥ x = 1) : |c2Grad f x ⬝ᵥ x| ≤ B := by
  have h := (hbd x hx x x hx hx).1
  rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_so3.grad_dot f x x]
  exact h

lemma tg_comp_le (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (hx : x ⬝ᵥ x = 1) : |tg f x i| ≤ 2 * B := by
  rw [tg_apply]
  have h1 : |c2Grad f x i| ≤ B := grad_comp_le f A B x i hbd hx
  have h2 : |c2Grad f x ⬝ᵥ x| ≤ B := dot_self_le f A B x hbd hx
  have h3 : |x i| ≤ 1 := comp_abs_le_one x hx i
  have hB : 0 ≤ B := le_trans (abs_nonneg _) h1
  have h4 : |(c2Grad f x ⬝ᵥ x) * x i| ≤ B * 1 := by
    rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hB
  have h5 : |c2Grad f x i - (c2Grad f x ⬝ᵥ x) * x i| ≤
      |c2Grad f x i| + |(c2Grad f x ⬝ᵥ x) * x i| := abs_sub _ _
  linarith

lemma tg_lipT (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (z u : Fin 3 → ℝ) (T t : ℝ) (i : Fin 3)
    (hf : ContDiff ℝ 2 f) (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (hT : 0 ≤ T) (ht : t ∈ Set.Icc 0 T) :
    |tg f (gc z u t) i - tg f (gc z u 0) i| ≤ (4 * (A + B)) * t := by
  have hunitT : gc z u t ⬝ᵥ gc z u t = 1 := gc_unit z u hzz huu hzu t
  have ht0 : 0 ≤ t := (Set.mem_Icc.mp ht).1
  have hunit0 : gc z u 0 ⬝ᵥ gc z u 0 = 1 := gc_unit z u hzz huu hzu 0
  have hgT : |c2Grad f (gc z u t) i - c2Grad f (gc z u 0) i| ≤ A * t := by
    rw [gc_zero]; exact grad_lipT f A B z u T t i hf hzz huu hzu hbd hT ht
  have hgTj : ∀ j : Fin 3, |c2Grad f (gc z u t) j - c2Grad f (gc z u 0) j| ≤ A * t := by
    intro j; rw [gc_zero]; exact grad_lipT f A B z u T t j hf hzz huu hzu hbd hT ht
  have hxT : |gc z u t i - gc z u 0 i| ≤ t := gc_distT z u hzz huu hzu T hT t ht i
  have hxTj : ∀ j : Fin 3, |gc z u t j - gc z u 0 j| ≤ t :=
    fun j => gc_distT z u hzz huu hzu T hT t ht j
  have hg0j : ∀ j : Fin 3, |c2Grad f (gc z u 0) j| ≤ B :=
    fun j => grad_comp_le f A B (gc z u 0) j hbd hunit0
  have hx01 : ∀ j : Fin 3, |gc z u t j| ≤ 1 :=
    fun j => comp_abs_le_one (gc z u t) hunitT j
  have hselfT : |c2Grad f (gc z u t) ⬝ᵥ gc z u t| ≤ B :=
    dot_self_le f A B (gc z u t) hbd hunitT
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) ((hbd (gc z u t) hunitT (Pi.single i 1)
      (Pi.single i 1) (single_unit i) (single_unit i)).2)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hg0j 0)
  have hdots : (c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) - (c2Grad f (gc z u t) ⬝ᵥ gc z u t)
      = c2Grad f (gc z u 0) ⬝ᵥ (gc z u 0 - gc z u t)
        + (c2Grad f (gc z u 0) - c2Grad f (gc z u t)) ⬝ᵥ gc z u t := by
    rw [dot_swap]
  have hb2 : |c2Grad f (gc z u 0) ⬝ᵥ (gc z u 0 - gc z u t)| ≤ 3 * B * t := by
    have e1 : ∀ j : Fin 3, |c2Grad f (gc z u 0) j| ≤ B := hg0j
    have e2 : ∀ j : Fin 3, |gc z u 0 j - gc z u t j| ≤ t := by
      intro j; rw [abs_sub_comm]; exact hxTj j
    exact dot3 (c2Grad f (gc z u 0)) (gc z u 0 - gc z u t) B t e1 e2
  have hb3 : |(c2Grad f (gc z u 0) - c2Grad f (gc z u t)) ⬝ᵥ gc z u t| ≤ 3 * (A * t) * 1 := by
    have e1 : ∀ j : Fin 3, |c2Grad f (gc z u 0) j - c2Grad f (gc z u t) j| ≤ A * t := by
      intro j; rw [abs_sub_comm]; exact hgTj j
    have e2 : ∀ j : Fin 3, |gc z u t j| ≤ 1 := hx01
    exact dot3 (c2Grad f (gc z u 0) - c2Grad f (gc z u t)) (gc z u t) (A * t) 1 e1 e2
  have hb23 : |(c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) - (c2Grad f (gc z u t) ⬝ᵥ gc z u t)|
      ≤ 3 * B * t + 3 * (A * t) * 1 := by
    rw [hdots]
    exact le_trans (abs_add_le _ _) (add_le_add hb2 hb3)
  have m1 : |gc z u 0 i - gc z u t i| ≤ t := by rw [abs_sub_comm]; exact hxT
  have hb4 : |(c2Grad f (gc z u t) ⬝ᵥ gc z u t) * (gc z u 0 i - gc z u t i)| ≤ B * t := by
    rw [abs_mul]
    exact mul_le_mul hselfT m1 (abs_nonneg _) hB0
  have step2 : |((c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) - (c2Grad f (gc z u t) ⬝ᵥ gc z u t)) * gc z u 0 i|
      ≤ (3 * B * t + 3 * (A * t) * 1) * 1 := by
    rw [abs_mul]
    refine mul_le_mul hb23 (comp_abs_le_one (gc z u 0) hunit0 i) (abs_nonneg _) ?_
    nlinarith [hA0, hB0, ht0]
  have hkey : (c2Grad f (gc z u t) i - c2Grad f (gc z u 0) i)
        + ((c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) - (c2Grad f (gc z u t) ⬝ᵥ gc z u t)) * gc z u 0 i
        + (c2Grad f (gc z u t) ⬝ᵥ gc z u t) * (gc z u 0 i - gc z u t i)
      = (c2Grad f (gc z u t) i - (c2Grad f (gc z u t) ⬝ᵥ gc z u t) * gc z u t i)
        - (c2Grad f (gc z u 0) i - (c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) * gc z u 0 i) := by
    ring
  rw [tg_apply, tg_apply, ← hkey]
  have X := hgT
  have Y := step2
  have Z := hb4
  have t1 : |(c2Grad f (gc z u t) i - c2Grad f (gc z u 0) i)
        + ((c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) - (c2Grad f (gc z u t) ⬝ᵥ gc z u t)) * gc z u 0 i
        + (c2Grad f (gc z u t) ⬝ᵥ gc z u t) * (gc z u 0 i - gc z u t i)|
      ≤ |(c2Grad f (gc z u t) i - c2Grad f (gc z u 0) i)
          + ((c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) - (c2Grad f (gc z u t) ⬝ᵥ gc z u t)) * gc z u 0 i|
        + |(c2Grad f (gc z u t) ⬝ᵥ gc z u t) * (gc z u 0 i - gc z u t i)| :=
    abs_add_le _ _
  have t2 : |(c2Grad f (gc z u t) i - c2Grad f (gc z u 0) i)
        + ((c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) - (c2Grad f (gc z u t) ⬝ᵥ gc z u t)) * gc z u 0 i|
      ≤ |c2Grad f (gc z u t) i - c2Grad f (gc z u 0) i|
        + |((c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) - (c2Grad f (gc z u t) ⬝ᵥ gc z u t)) * gc z u 0 i| :=
    abs_add_le _ _
  have t3 : |c2Grad f (gc z u t) i - c2Grad f (gc z u 0) i|
        + |((c2Grad f (gc z u 0) ⬝ᵥ gc z u 0) - (c2Grad f (gc z u t) ⬝ᵥ gc z u t)) * gc z u 0 i|
        + |(c2Grad f (gc z u t) ⬝ᵥ gc z u t) * (gc z u 0 i - gc z u t i)|
      ≤ 4 * (A + B) * t := by
    nlinarith [hgT, step2, hb4]
  exact le_trans t1 (le_trans (add_le_add t2 le_rfl) t3)

-- Part 3: the normalised tangential gradient n = tg / |tg| is Lipschitz along the
-- great circle through z, and the frame columns inherit the bound.

lemma gc_end (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ∃ u : Fin 3 → ℝ, x ⬝ᵥ u = 0 ∧ u ⬝ᵥ u = 1 ∧
      y = Real.cos (c2gd x y) • x + Real.sin (c2gd x y) • u := by
  obtain ⟨W, h1, h2, h3⟩ :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.sep_W x y (x ⬝ᵥ y) (c2gd x y)
      hx hy rfl rfl
  exact ⟨W, h1, h2, h3.symm⟩

lemma A_nonneg (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) : 0 ≤ A :=
  le_trans (abs_nonneg _)
    ((hbd x hx (Pi.single 0 1) (Pi.single 0 1) (single_unit 0) (single_unit 0)).2)

lemma B_nonneg (f : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) : 0 ≤ B :=
  le_trans (abs_nonneg _) (grad_comp_le f A B x 0 hbd hx)

noncomputable def cK (A B l : ℝ) : ℝ := 4 * (A + B) * (l ^ 2 + 24 * B ^ 2) / l ^ 3

lemma cK_nonneg (A B l : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 < l) : 0 ≤ cK A B l := by
  have h1 : 0 ≤ 4 * (A + B) := by nlinarith
  have h2 : 0 ≤ l ^ 2 + 24 * B ^ 2 := by nlinarith
  have h3 : 0 ≤ l ^ 3 := by positivity
  rw [cK]
  exact div_nonneg (mul_nonneg h1 h2) h3

lemma nrm_arith (A B l T : ℝ) (hl : 0 < l) :
    (4 * (A + B) * T) / l + (2 * B * ((3 * (4 * (A + B) * T) * (4 * B)) / l)) / (l * l)
      = cK A B l * T := by
  have h : l ≠ 0 := ne_of_gt hl
  have key : (4 * (A + B) * T) / l + (2 * B * ((3 * (4 * (A + B) * T) * (4 * B)) / l)) / (l * l)
      = (4 * (A + B) * (l ^ 2 + 24 * B ^ 2) / l ^ 3) * T := by
    field_simp
    ring
  have hdef : cK A B l * T = (4 * (A + B) * (l ^ 2 + 24 * B ^ 2) / l ^ 3) * T := rfl
  rw [hdef]
  exact key

noncomputable def rho (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := Real.sqrt (tg f x ⬝ᵥ tg f x)

lemma rho_nonneg (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : 0 ≤ rho f x := Real.sqrt_nonneg _

lemma rho_sq (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    rho f x * rho f x = tg f x ⬝ᵥ tg f x :=
  Real.mul_self_sqrt (dot_self_nonneg (tg f x))

lemma nrm_rho (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    c2Nrm f x i = tg f x i / rho f x := nrm_apply f x i

lemma tg_norm_ge (f : (Fin 3 → ℝ) → ℝ) (l : ℝ)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hfx : f x = 0) : l ≤ rho f x := by
  obtain ⟨v, hv, hvx, hvl⟩ := htr x hx hfx
  have hgd := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower.grad_dot f x v
  have htl := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_lower.tangential_le
    (c2Grad f x) x v hv hvx
  have key : rho f x = Real.sqrt (dotProduct (c2Grad f x - dotProduct (c2Grad f x) x • x)
      (c2Grad f x - dotProduct (c2Grad f x) x • x)) := rfl
  calc l ≤ fderiv ℝ f x v := hvl
    _ = dotProduct (c2Grad f x) v := hgd
    _ ≤ Real.sqrt (dotProduct (c2Grad f x - dotProduct (c2Grad f x) x • x)
        (c2Grad f x - dotProduct (c2Grad f x) x • x)) := htl
    _ = rho f x := key.symm

lemma nrm_split (pt p0 : Fin 3 → ℝ) (rt r0 : ℝ) (ht : rt ≠ 0) (h0 : r0 ≠ 0) (i : Fin 3) :
    pt i / rt - p0 i / r0 = (pt i - p0 i) / rt + p0 i * (r0 - rt) / (rt * r0) := by
  field_simp [ht, h0]
  ring

lemma abs_sq_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| * (a + b) = |a ^ 2 - b ^ 2| := by
  have h1 : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
  have h3 : |a + b| = a + b := abs_of_nonneg (add_nonneg ha hb)
  calc |a - b| * (a + b) = |a - b| * |a + b| := by rw [h3]
    _ = |(a - b) * (a + b)| := (abs_mul (a - b) (a + b)).symm
    _ = |a ^ 2 - b ^ 2| := by rw [h1]

lemma gap_bound {a b M l : ℝ} (h : |a - b| * (a + b) ≤ M) (hl : 0 < l)
    (hs : l ≤ a + b) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ M / l := by
  have hd : 0 ≤ |a - b| := abs_nonneg _
  have hstep : |a - b| * l ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left hs hd
  have hfin : |a - b| * l ≤ M := le_trans hstep h
  rw [le_div_iff₀ hl]
  exact hfin

lemma rho_gap (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ) (z u : Fin 3 → ℝ) (T : ℝ)
    (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (hz : f z = 0) (hw : f (gc z u T) = 0) (hT : 0 ≤ T) :
    |rho f (gc z u T) - rho f (gc z u 0)| ≤ (3 * (4 * (A + B) * T) * (4 * B)) / l := by
  have hT0 : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have unitT : gc z u T ⬝ᵥ gc z u T = 1 := gc_unit z u hzz huu hzu T
  have unit0 : gc z u 0 ⬝ᵥ gc z u 0 = 1 := gc_unit z u hzz huu hzu 0
  have h0z : f (gc z u 0) = 0 := by rw [gc_zero]; exact hz
  have hrT : l ≤ rho f (gc z u T) := tg_norm_ge f l htr (gc z u T) unitT hw
  have hr0 : l ≤ rho f (gc z u 0) := tg_norm_ge f l htr (gc z u 0) unit0 h0z
  have dp : ∀ j : Fin 3, |tg f (gc z u T) j - tg f (gc z u 0) j| ≤ 4 * (A + B) * T :=
    fun j => tg_lipT f A B z u T T j hf hzz huu hzu hbd hT hT0
  have bpT : ∀ j : Fin 3, |tg f (gc z u T) j| ≤ 2 * B :=
    fun j => tg_comp_le f A B (gc z u T) j hbd unitT
  have bp0 : ∀ j : Fin 3, |tg f (gc z u 0) j| ≤ 2 * B :=
    fun j => tg_comp_le f A B (gc z u 0) j hbd unit0
  have bsum : ∀ j : Fin 3, |tg f (gc z u T) j + tg f (gc z u 0) j| ≤ 4 * B := by
    intro j
    have := abs_add_le (tg f (gc z u T) j) (tg f (gc z u 0) j)
    linarith [bpT j, bp0 j]
  have hdot : (tg f (gc z u T) - tg f (gc z u 0)) ⬝ᵥ (tg f (gc z u T) + tg f (gc z u 0))
      = (tg f (gc z u T) ⬝ᵥ tg f (gc z u T)) - (tg f (gc z u 0) ⬝ᵥ tg f (gc z u 0)) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply]
    ring
  have hpp : |(tg f (gc z u T) - tg f (gc z u 0)) ⬝ᵥ (tg f (gc z u T) + tg f (gc z u 0))|
      ≤ 3 * (4 * (A + B) * T) * (4 * B) := by
    refine dot3 (tg f (gc z u T) - tg f (gc z u 0)) (tg f (gc z u T) + tg f (gc z u 0))
      (4 * (A + B) * T) (4 * B) ?_ ?_
    · intro j; simp only [Pi.sub_apply]; exact dp j
    · intro j; simp only [Pi.add_apply]; exact bsum j
  have hrr : |rho f (gc z u T) ^ 2 - rho f (gc z u 0) ^ 2| ≤ 3 * (4 * (A + B) * T) * (4 * B) := by
    have e1 : rho f (gc z u T) ^ 2 - rho f (gc z u 0) ^ 2
        = (tg f (gc z u T) - tg f (gc z u 0)) ⬝ᵥ (tg f (gc z u T) + tg f (gc z u 0)) := by
      have a1 : rho f (gc z u T) ^ 2 - rho f (gc z u 0) ^ 2
          = rho f (gc z u T) * rho f (gc z u T) - rho f (gc z u 0) * rho f (gc z u 0) := by
        ring
      rw [a1, rho_sq, rho_sq, hdot]
    rw [e1]
    exact hpp
  have hprod : |rho f (gc z u T) - rho f (gc z u 0)| * (rho f (gc z u T) + rho f (gc z u 0))
      = |rho f (gc z u T) ^ 2 - rho f (gc z u 0) ^ 2| :=
    abs_sq_sub (rho_nonneg f (gc z u T)) (rho_nonneg f (gc z u 0))
  have hle : |rho f (gc z u T) - rho f (gc z u 0)| * (rho f (gc z u T) + rho f (gc z u 0))
      ≤ 3 * (4 * (A + B) * T) * (4 * B) := by rw [hprod]; exact hrr
  have hsum : l ≤ rho f (gc z u T) + rho f (gc z u 0) := by
    have := rho_nonneg f (gc z u 0)
    linarith [hrT, hr0]
  exact gap_bound hle hl hsum (rho_nonneg f (gc z u T)) (rho_nonneg f (gc z u 0))

lemma nrm_pair (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ) (z u : Fin 3 → ℝ) (T : ℝ) (i : Fin 3)
    (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (hz : f z = 0) (hw : f (gc z u T) = 0) (hT : 0 ≤ T) :
    |c2Nrm f (gc z u T) i - c2Nrm f (gc z u 0) i| ≤ cK A B l * T := by
  have hT0 : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have unitT : gc z u T ⬝ᵥ gc z u T = 1 := gc_unit z u hzz huu hzu T
  have unit0 : gc z u 0 ⬝ᵥ gc z u 0 = 1 := gc_unit z u hzz huu hzu 0
  have h0z : f (gc z u 0) = 0 := by rw [gc_zero]; exact hz
  have hrT : l ≤ rho f (gc z u T) := tg_norm_ge f l htr (gc z u T) unitT hw
  have hr0 : l ≤ rho f (gc z u 0) := tg_norm_ge f l htr (gc z u 0) unit0 h0z
  have hnT : 0 < rho f (gc z u T) := lt_of_lt_of_le hl hrT
  have hn0 : 0 < rho f (gc z u 0) := lt_of_lt_of_le hl hr0
  have hA0 : 0 ≤ A := A_nonneg f A B (gc z u T) unitT hbd
  have hB0 : 0 ≤ B := B_nonneg f A B (gc z u T) unitT hbd
  have hkey : c2Nrm f (gc z u T) i - c2Nrm f (gc z u 0) i
      = (tg f (gc z u T) i - tg f (gc z u 0) i) / rho f (gc z u T)
        + tg f (gc z u 0) i * (rho f (gc z u 0) - rho f (gc z u T))
          / (rho f (gc z u T) * rho f (gc z u 0)) := by
    rw [nrm_rho f (gc z u T) i, nrm_rho f (gc z u 0) i]
    exact nrm_split (tg f (gc z u T)) (tg f (gc z u 0)) (rho f (gc z u T)) (rho f (gc z u 0))
      (ne_of_gt hnT) (ne_of_gt hn0) i
  have t1 : |(tg f (gc z u T) i - tg f (gc z u 0) i) / rho f (gc z u T)|
      ≤ (4 * (A + B) * T) / l := by
    rw [abs_div, abs_of_nonneg (rho_nonneg f (gc z u T))]
    have hnum : |tg f (gc z u T) i - tg f (gc z u 0) i| ≤ 4 * (A + B) * T :=
      tg_lipT f A B z u T T i hf hzz huu hzu hbd hT hT0
    have h1 : |tg f (gc z u T) i - tg f (gc z u 0) i| / rho f (gc z u T)
        ≤ (4 * (A + B) * T) / rho f (gc z u T) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hnT)
    have hnn : 0 ≤ 4 * (A + B) * T := by nlinarith [hA0, hB0, hT]
    have h2 : (4 * (A + B) * T) / rho f (gc z u T) ≤ (4 * (A + B) * T) / l :=
      div_le_div_of_nonneg_left hnn hl hrT
    exact le_trans h1 h2
  have hgap : |rho f (gc z u 0) - rho f (gc z u T)|
      ≤ (3 * (4 * (A + B) * T) * (4 * B)) / l := by
    have := rho_gap f A B l z u T hf hl hzz huu hzu hbd htr hz hw hT
    rw [abs_sub_comm] at this
    exact this
  have t2 : |tg f (gc z u 0) i * (rho f (gc z u 0) - rho f (gc z u T))
        / (rho f (gc z u T) * rho f (gc z u 0))|
      ≤ (2 * B * ((3 * (4 * (A + B) * T) * (4 * B)) / l)) / (l * l) := by
    have hg : |tg f (gc z u 0) i| ≤ 2 * B := tg_comp_le f A B (gc z u 0) i hbd unit0
    have hden : 0 < rho f (gc z u T) * rho f (gc z u 0) := mul_pos hnT hn0
    rw [abs_div, abs_mul, abs_of_nonneg (le_of_lt hden)]
    have hsum : 0 ≤ A + B := by nlinarith [hA0, hB0]
    have hAT : 0 ≤ 4 * (A + B) * T := mul_nonneg (mul_nonneg (by norm_num) hsum) hT
    have hB4 : 0 ≤ 4 * B := by nlinarith [hB0]
    have hM : 0 ≤ 3 * (4 * (A + B) * T) * (4 * B) :=
      mul_nonneg (mul_nonneg (by norm_num) hAT) hB4
    have hMl : 0 ≤ (3 * (4 * (A + B) * T) * (4 * B)) / l := div_nonneg hM (le_of_lt hl)
    have step1 : |tg f (gc z u 0) i| * |rho f (gc z u 0) - rho f (gc z u T)|
        ≤ 2 * B * ((3 * (4 * (A + B) * T) * (4 * B)) / l) :=
      mul_le_mul hg hgap (abs_nonneg _) (by nlinarith [hB0, hMl])
    have step2 : (2 * B * ((3 * (4 * (A + B) * T) * (4 * B)) / l))
          / (rho f (gc z u T) * rho f (gc z u 0))
        ≤ (2 * B * ((3 * (4 * (A + B) * T) * (4 * B)) / l)) / (l * l) := by
      refine div_le_div_of_nonneg_left ?_ (mul_pos hl hl) ?_
      · nlinarith [hB0, hMl]
      · have p1 : l * l ≤ rho f (gc z u T) * l := mul_le_mul_of_nonneg_right hrT (le_of_lt hl)
        have p2 : rho f (gc z u T) * l ≤ rho f (gc z u T) * rho f (gc z u 0) :=
          mul_le_mul_of_nonneg_left hr0 (rho_nonneg f (gc z u T))
        exact le_trans p1 p2
    exact le_trans (div_le_div_of_nonneg_right step1 (le_of_lt hden)) step2
  rw [hkey]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add t1 t2) (le_of_eq (nrm_arith A B l T hl)))

lemma frame0 (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : c2Frame f x i 0 = x i := rfl

lemma frame1 (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    c2Frame f x i 1 = crossProduct (c2Nrm f x) x i := rfl

lemma frame2 (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : c2Frame f x i 2 = c2Nrm f x i := rfl

lemma cross_sub_apply (a b c e : Fin 3 → ℝ) (i : Fin 3) :
    crossProduct a b i - crossProduct c e i
      = crossProduct (a - c) b i + crossProduct c (b - e) i := by
  have h : (crossProduct a b - crossProduct c e) i
      = (crossProduct (a - c) b + crossProduct c (b - e)) i :=
    congrArg (fun v : Fin 3 → ℝ => v i)
      (show crossProduct a b - crossProduct c e
          = crossProduct (a - c) b + crossProduct c (b - e) by
        funext j
        fin_cases j <;> simp only [cross_apply, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> ring)
  simpa only [Pi.sub_apply, Pi.add_apply] using h

lemma cross_bound (p q : Fin 3 → ℝ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ i : Fin 3, |p i| ≤ P) (hq : ∀ i : Fin 3, |q i| ≤ Q) (i : Fin 3) :
    |crossProduct p q i| ≤ 2 * P * Q := by
  fin_cases i
  · simp only [cross_apply, Pi.sub_apply, Matrix.cons_val_zero', Matrix.cons_val_succ']
    have t : |p 1 * q 2 - p 2 * q 1| ≤ |p 1 * q 2| + |p 2 * q 1| := abs_sub _ _
    rw [abs_mul, abs_mul] at t
    have u1 : |p 1| * |q 2| ≤ P * Q := mul_le_mul (hp 1) (hq 2) (abs_nonneg _) hP
    have u2 : |p 2| * |q 1| ≤ P * Q := mul_le_mul (hp 2) (hq 1) (abs_nonneg _) hP
    linarith
  · simp only [cross_apply, Pi.sub_apply, Matrix.cons_val_zero', Matrix.cons_val_succ']
    have t : |p 2 * q 0 - p 0 * q 2| ≤ |p 2 * q 0| + |p 0 * q 2| := abs_sub _ _
    rw [abs_mul, abs_mul] at t
    have u1 : |p 2| * |q 0| ≤ P * Q := mul_le_mul (hp 2) (hq 0) (abs_nonneg _) hP
    have u2 : |p 0| * |q 2| ≤ P * Q := mul_le_mul (hp 0) (hq 2) (abs_nonneg _) hP
    linarith
  · simp only [cross_apply, Pi.sub_apply, Matrix.cons_val_zero', Matrix.cons_val_succ']
    have t : |p 0 * q 1 - p 1 * q 0| ≤ |p 0 * q 1| + |p 1 * q 0| := abs_sub _ _
    rw [abs_mul, abs_mul] at t
    have u1 : |p 0| * |q 1| ≤ P * Q := mul_le_mul (hp 0) (hq 1) (abs_nonneg _) hP
    have u2 : |p 1| * |q 0| ≤ P * Q := mul_le_mul (hp 1) (hq 0) (abs_nonneg _) hP
    linarith

-- Part 4: component bounds for the normalised field, and the three frame columns.

lemma abs_tg_le_rho (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    |tg f x i| ≤ rho f x := by
  have h1 : tg f x i ^ 2 ≤ tg f x ⬝ᵥ tg f x := by
    have h : tg f x i ^ 2 ≤ ∑ j : Fin 3, tg f x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ j : Fin 3, tg f x j ^ 2 = tg f x ⬝ᵥ tg f x := by
      rw [dotProduct]; simp only [sq]
    rw [h2] at h; exact h
  have h3 : |tg f x i| ≤ Real.sqrt (tg f x ⬝ᵥ tg f x) := Real.abs_le_sqrt h1
  exact h3

lemma abs_nrm_le_one (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    |c2Nrm f x i| ≤ 1 := by
  rw [nrm_rho]
  by_cases h : rho f x = 0
  · rw [h, div_zero, abs_zero]; norm_num
  · have hr : 0 < rho f x := lt_of_le_of_ne (rho_nonneg f x) (Ne.symm h)
    rw [abs_div, abs_of_nonneg (rho_nonneg f x), div_le_iff₀ hr]
    have h2 : |tg f x i| ≤ rho f x := abs_tg_le_rho f x i
    nlinarith

lemma gc_end' (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ∃ u : Fin 3 → ℝ, x ⬝ᵥ u = 0 ∧ u ⬝ᵥ u = 1 ∧ y = gc x u (c2gd x y) := by
  obtain ⟨u, h1, h2, h3⟩ := gc_end x y hx hy
  refine ⟨u, h1, h2, ?_⟩
  show y = Real.cos (c2gd x y) • x + Real.sin (c2gd x y) • u
  exact h3

lemma col0_bound (z u w : Fin 3 → ℝ) (T : ℝ) (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1)
    (hzu : z ⬝ᵥ u = 0) (hT : 0 ≤ T) (hwu : w = gc z u T) (i : Fin 3) : |z i - w i| ≤ T := by
  have h := gc_distT z u hzz huu hzu T hT T ⟨hT, le_rfl⟩ i
  rw [← hwu, gc_zero] at h
  rw [abs_sub_comm]
  exact h

lemma col2_bound (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ) (z u w : Fin 3 → ℝ) (T : ℝ)
    (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (hz0 : f z = 0) (hw0 : f w = 0) (hT : 0 ≤ T) (hwu : w = gc z u T) (i : Fin 3) :
    |c2Nrm f z i - c2Nrm f w i| ≤ cK A B l * T := by
  have hfw : f (gc z u T) = 0 := by rw [← hwu]; exact hw0
  have h := nrm_pair f A B l z u T i hf hl hzz huu hzu hbd htr hz0 hfw hT
  rw [← hwu, gc_zero] at h
  rw [abs_sub_comm]
  exact h

lemma col1_bound (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ) (z u w : Fin 3 → ℝ) (T : ℝ)
    (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hzz : z ⬝ᵥ z = 1) (huu : u ⬝ᵥ u = 1) (hzu : z ⬝ᵥ u = 0)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (hz0 : f z = 0) (hw0 : f w = 0) (hT : 0 ≤ T) (hwu : w = gc z u T) (i : Fin 3) :
    |crossProduct (c2Nrm f z) z i - crossProduct (c2Nrm f w) w i|
      ≤ (2 * cK A B l + 2) * T := by
  have unitT : gc z u T ⬝ᵥ gc z u T = 1 := gc_unit z u hzz huu hzu T
  have hA0 : 0 ≤ A := A_nonneg f A B (gc z u T) unitT hbd
  have hB0 : 0 ≤ B := B_nonneg f A B (gc z u T) unitT hbd
  have hK0 : 0 ≤ cK A B l := cK_nonneg A B l hA0 hB0 hl
  have hcol0 : ∀ j : Fin 3, |z j - w j| ≤ T := fun j => col0_bound z u w T hzz huu hzu hT hwu j
  have hcol2 : ∀ j : Fin 3, |c2Nrm f z j - c2Nrm f w j| ≤ cK A B l * T :=
    fun j => col2_bound f A B l z u w T hf hl hzz huu hzu hbd htr hz0 hw0 hT hwu j
  have h1 : |crossProduct (c2Nrm f z - c2Nrm f w) z i| ≤ 2 * (cK A B l * T) * 1 := by
    apply cross_bound (c2Nrm f z - c2Nrm f w) z (cK A B l * T) 1
    · exact mul_nonneg hK0 hT
    · norm_num
    · intro j; simpa only [Pi.sub_apply] using hcol2 j
    · exact fun j => comp_abs_le_one z hzz j
  have h2 : |crossProduct (c2Nrm f w) (z - w) i| ≤ 2 * 1 * T := by
    apply cross_bound (c2Nrm f w) (z - w) 1 T
    · norm_num
    · exact hT
    · exact fun j => abs_nrm_le_one f w j
    · intro j; simpa only [Pi.sub_apply] using hcol0 j
  rw [cross_sub_apply]
  refine le_trans (abs_add_le _ _) ?_
  nlinarith [h1, h2, hK0, hT]

theorem main (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ) (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) :
    ∃ κ₁ r₁ : ℝ, 0 ≤ κ₁ ∧ 0 < r₁ ∧
      ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0},
      ∀ w ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, c2gd z w ≤ r₁ →
      ∀ i k, |c2Frame f z i k - c2Frame f w i k| ≤ κ₁ * c2gd z w := by
  have hA0 : 0 ≤ A := A_nonneg f A B (Pi.single 0 1) (single_unit 0) hbd
  have hB0 : 0 ≤ B := B_nonneg f A B (Pi.single 0 1) (single_unit 0) hbd
  have hK0 : 0 ≤ cK A B l := cK_nonneg A B l hA0 hB0 hl
  refine ⟨2 * cK A B l + 3, 1, ?_, ?_, ?_⟩
  · nlinarith
  · norm_num
  · intro z hz w hw hd i k
    have hzz : z ⬝ᵥ z = 1 := hz.1
    have hz0 : f z = 0 := hz.2
    have hww : w ⬝ᵥ w = 1 := hw.1
    have hw0 : f w = 0 := hw.2
    have hT0 : 0 ≤ c2gd z w := Real.arccos_nonneg (z ⬝ᵥ w)
    obtain ⟨u, hzu, huu, hwu⟩ := gc_end' z w hzz hww
    fin_cases k
    · have h := col0_bound z u w (c2gd z w) hzz huu hzu hT0 hwu i
      show |z i - w i| ≤ (2 * cK A B l + 3) * c2gd z w
      nlinarith [h, hK0, hT0]
    · have h := col1_bound f A B l z u w (c2gd z w) hf hl hzz huu hzu hbd htr
        hz0 hw0 hT0 hwu i
      show |crossProduct (c2Nrm f z) z i - crossProduct (c2Nrm f w) w i|
        ≤ (2 * cK A B l + 3) * c2gd z w
      nlinarith [h, hK0, hT0]
    · have h := col2_bound f A B l z u w (c2gd z w) hf hl hzz huu hzu hbd htr
        hz0 hw0 hT0 hwu i
      show |c2Nrm f z i - c2Nrm f w i| ≤ (2 * cK A B l + 3) * c2gd z w
      nlinarith [h, hK0, hT0]


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_lip
