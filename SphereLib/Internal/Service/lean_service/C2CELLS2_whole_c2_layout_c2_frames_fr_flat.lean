import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_frames_fr_flat of blueprint C2CELLS2_whole_c2_layout_c2_frames -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_flat

lemma secBound (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1),
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M := by
  have hg : ContDiff ℝ 1 (fderiv ℝ f) :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.c2_fderiv_contDiff f hf
  have key := contDiff_one_iff_fderiv.1 hg
  have hcf : Continuous (fderiv ℝ (fderiv ℝ f)) := key.2
  have hcn : Continuous (fun y : Fin 3 → ℝ => ‖fderiv ℝ (fderiv ℝ f) y‖) :=
    continuous_norm.comp hcf
  have hcp : IsCompact (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)) :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact.ar_box_compact
  have hne : (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)).Nonempty :=
    ⟨0, fun i _ => by simp⟩
  obtain ⟨y, hy, hmax⟩ := hcp.exists_isMaxOn hne hcn.continuousOn
  exact ⟨‖fderiv ℝ (fderiv ℝ f) y‖, norm_nonneg _, fun x hx => hmax hx⟩

lemma fderivLip (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (M : ℝ)
    (hM : ∀ y ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1), ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (x z : Fin 3 → ℝ) (hx : x ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1))
    (hz : z ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)) :
    ‖fderiv ℝ f x - fderiv ℝ f z‖ ≤ M * ‖x - z‖ := by
  have hg : ContDiff ℝ 1 (fderiv ℝ f) :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.c2_fderiv_contDiff f hf
  have key := contDiff_one_iff_fderiv.1 hg
  have hd : ∀ y ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1),
      DifferentiableAt ℝ (fderiv ℝ f) y := fun y _ => key.1 y
  have hcv : Convex ℝ (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)) :=
    convex_pi (fun i _ => convex_Icc _ _)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hd hM hcv hz hx

lemma chordBnd (z w : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) (hw : w ⬝ᵥ w = 1) :
    ‖w - z‖ ≤ c2gd z w ∧ 1 - z ⬝ᵥ w ≤ (c2gd z w) ^ 2 / 2 := by
  have hs : Real.sqrt ((w - z) ⬝ᵥ (w - z)) ≤ c2gd z w :=
    (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.chord_le_gd w z hw hz).trans
      (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.gd_symm w z).le
  have hnorm : ‖w - z‖ ≤ Real.sqrt ((w - z) ⬝ᵥ (w - z)) := by
    have e := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics.fm_enorm (w - z)
    rw [← e]
    exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics.fm_sup_le (w - z)
  refine ⟨le_trans hnorm hs, ?_⟩
  have hsq : (Real.sqrt ((w - z) ⬝ᵥ (w - z))) ^ 2 ≤ (c2gd z w) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  have hsq0 : (Real.sqrt ((w - z) ⬝ᵥ (w - z))) ^ 2 = (w - z) ⬝ᵥ (w - z) :=
    Real.sq_sqrt (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_self_nonneg (w - z))
  have hch : (w - z) ⬝ᵥ (w - z) = 2 - 2 * (z ⬝ᵥ w) := by
    rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.sub_dot_sub,
      hz, hw, dotProduct_comm w z]
    ring
  have h2 : 2 - 2 * (z ⬝ᵥ w) ≤ (c2gd z w) ^ 2 := by rw [← hch, ← hsq0]; exact hsq
  have key : 2 * (1 - z ⬝ᵥ w) = 2 - 2 * (z ⬝ᵥ w) := by ring
  linarith

lemma unit_box (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) :
    x ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1) := by
  have hsum : x ⬝ᵥ x = ∑ j : Fin 3, x j * x j := rfl
  rw [hsum] at hx
  intro i _
  have hle : x i * x i ≤ 1 := by
    have h := Finset.single_le_sum
      (fun (j : Fin 3) _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    linarith
  have hsq : x i ^ 2 ≤ 1 := by rwa [pow_two]
  have habs : |x i| ≤ 1 := by
    have h2 : x i ^ 2 ≤ (1:ℝ) ^ 2 := by simpa using hsq
    exact abs_le_of_sq_le_sq h2 (by norm_num)
  exact abs_le.mp habs

lemma norm_sq_le_dot (x : Fin 3 → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have hnorm : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
    have e := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics.fm_enorm x
    rw [← e]
    exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics.fm_sup_le x
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (x ⬝ᵥ x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x) hnorm 2
  rwa [Real.sq_sqrt (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_self_nonneg x)] at hsq

lemma frame_col2 (f : (Fin 3 → ℝ) → ℝ) (z w : Fin 3 → ℝ) :
    (∑ i : Fin 3, w i * c2Frame f z i 2) = w ⬝ᵥ c2Nrm f z := by
  change (∑ i : Fin 3, w i *
      (Matrix.of (fun i j => ![z, crossProduct (c2Nrm f z) z, c2Nrm f z] j i) i 2)) = _
  simp only [Matrix.of_apply]
  rfl

lemma taylor2 (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (M : ℝ)
    (hM : ∀ y ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1),
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (z w : Fin 3 → ℝ)
    (hz : z ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1))
    (hw : w ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)) :
    |f w - f z - fderiv ℝ f z (w - z)| ≤ M * ‖w - z‖ ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM z hz)
  have hd0 : ∀ x ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1),
      DifferentiableAt ℝ f x := fun x _ => hf.differentiable (by norm_num) x
  have hcvS : Convex ℝ (segment ℝ z w) := convex_segment z w
  have hcvB : Convex ℝ (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)) :=
    convex_pi (fun i _ => convex_Icc _ _)
  have hsub : segment ℝ z w ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1) :=
    hcvB.segment_subset hz hw
  have hd : ∀ x ∈ segment ℝ z w, DifferentiableAt ℝ f x := fun x hx => hd0 x (hsub hx)
  have hseg : ∀ x ∈ segment ℝ z w, ‖x - z‖ ≤ ‖w - z‖ := by
    intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (w - z))).trans_eq (one_mul _)
  have hbound : ∀ x ∈ segment ℝ z w, ‖fderiv ℝ f x - fderiv ℝ f z‖ ≤ M * ‖w - z‖ := by
    intro x hx
    exact le_trans (fderivLip f hf M hM x z (hsub hx) hz)
      (mul_le_mul_of_nonneg_left (hseg x hx) hM0)
  have key : ‖f w - f z - fderiv ℝ f z (w - z)‖ ≤ (M * ‖w - z‖) * ‖w - z‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le' hd hbound hcvS
      (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
  have hpow : (M * ‖w - z‖) * ‖w - z‖ = M * ‖w - z‖ ^ 2 := by ring
  rw [Real.norm_eq_abs, hpow] at key
  exact key

lemma taylor2' (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1),
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (z w : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1) (hw : w ⬝ᵥ w = 1) (hzf : f z = 0) (hwf : f w = 0) :
    |fderiv ℝ f z (w - z)| ≤ M * ((w - z) ⬝ᵥ (w - z)) := by
  have h : |f w - f z - fderiv ℝ f z (w - z)| ≤ M * ‖w - z‖ ^ 2 :=
    taylor2 f hf M hM z w (unit_box z hz) (unit_box w hw)
  have h' : |fderiv ℝ f z (w - z)| ≤ M * ‖w - z‖ ^ 2 := by
    have h2 : f w - f z - fderiv ℝ f z (w - z) = - fderiv ℝ f z (w - z) := by
      rw [hwf, hzf]
      ring
    rw [h2, abs_neg] at h
    exact h
  exact le_trans h' (mul_le_mul_of_nonneg_left (norm_sq_le_dot (w - z)) hM0)

lemma grad_split (f : (Fin 3 → ℝ) → ℝ) (z w : Fin 3 → ℝ) :
    w ⬝ᵥ (c2Grad f z - (c2Grad f z ⬝ᵥ z) • z)
      = fderiv ℝ f z (w - z) + fderiv ℝ f z z * (1 - w ⬝ᵥ z) := by
  have hg := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.fderiv_dot_grad f z
  have hsub : fderiv ℝ f z (w - z) = fderiv ℝ f z w - fderiv ℝ f z z :=
    map_sub (fderiv ℝ f z) w z
  have h1 : w ⬝ᵥ (c2Grad f z - (c2Grad f z ⬝ᵥ z) • z)
      = w ⬝ᵥ c2Grad f z - (c2Grad f z ⬝ᵥ z) * (w ⬝ᵥ z) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [h1, dotProduct_comm w (c2Grad f z), ← hg, ← hg, hsub]
  ring

lemma nrm_scale (f : (Fin 3 → ℝ) → ℝ) (z w : Fin 3 → ℝ) :
    w ⬝ᵥ c2Nrm f z =
      (Real.sqrt (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T
        f z ⬝ᵥ SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T
        f z))⁻¹ *
      (w ⬝ᵥ SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z) := by
  rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.c2Nrm_eq,
    dotProduct_smul, smul_eq_mul]

lemma pair_bound (f : (Fin 3 → ℝ) → ℝ) (B M : ℝ) (hf : ContDiff ℝ 2 f) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1),
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (hB : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 →
      |fderiv ℝ f x v| ≤ B)
    (z w : Fin 3 → ℝ) (hz : z ⬝ᵥ z = 1 ∧ f z = 0) (hw : w ⬝ᵥ w = 1 ∧ f w = 0) :
    |w ⬝ᵥ SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z|
      ≤ (2 * M + |B|) * (c2gd z w) ^ 2 := by
  have hT : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z
      = c2Grad f z - (c2Grad f z ⬝ᵥ z) • z := rfl
  rw [hT, grad_split f z w]
  have hBz : |fderiv ℝ f z z| ≤ |B| := le_trans (hB z hz.1 z hz.1) (le_abs_self B)
  have ht : |fderiv ℝ f z (w - z)| ≤ M * ((w - z) ⬝ᵥ (w - z)) :=
    taylor2' f hf M hM0 hM z w hz.1 hw.1 hz.2 hw.2
  have hch : (w - z) ⬝ᵥ (w - z) = 2 * (1 - w ⬝ᵥ z) := by
    rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.sub_dot_sub,
      hz.1, hw.1, dotProduct_comm w z]
    ring
  have hzw : w ⬝ᵥ z ≤ 1 :=
    (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.dot_bounds
      w z hw.1 hz.1).2
  have htp : 0 ≤ 1 - w ⬝ᵥ z := sub_nonneg.mpr hzw
  have hone : |1 - w ⬝ᵥ z| = 1 - w ⬝ᵥ z := abs_of_nonneg htp
  have hcos : 1 - w ⬝ᵥ z ≤ (c2gd z w) ^ 2 / 2 := by
    have h := (chordBnd z w hz.1 hw.1).2
    rwa [dotProduct_comm z w] at h
  have hA : |fderiv ℝ f z (w - z)| ≤ 2 * M * (1 - w ⬝ᵥ z) := by
    have h1 : M * ((w - z) ⬝ᵥ (w - z)) = 2 * M * (1 - w ⬝ᵥ z) := by rw [hch]; ring
    exact le_trans ht (le_of_eq h1)
  have hB2 : |fderiv ℝ f z z| * (1 - w ⬝ᵥ z) ≤ |B| * (1 - w ⬝ᵥ z) :=
    mul_le_mul_of_nonneg_right hBz htp
  have hsum : |fderiv ℝ f z (w - z)| + |fderiv ℝ f z z| * (1 - w ⬝ᵥ z)
      ≤ 2 * M * (1 - w ⬝ᵥ z) + |B| * (1 - w ⬝ᵥ z) := add_le_add hA hB2
  have hC : 0 ≤ 2 * M + |B| :=
    add_nonneg (mul_nonneg (by norm_num) hM0) (abs_nonneg B)
  have hsum2 : 2 * M * (1 - w ⬝ᵥ z) + |B| * (1 - w ⬝ᵥ z)
      = (2 * M + |B|) * (1 - w ⬝ᵥ z) := by ring
  have hsum3 : (2 * M + |B|) * (1 - w ⬝ᵥ z) ≤ (2 * M + |B|) * ((c2gd z w) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hcos hC
  have hsum4 : (2 * M + |B|) * ((c2gd z w) ^ 2 / 2) ≤ (2 * M + |B|) * (c2gd z w) ^ 2 := by
    have h4 : (c2gd z w) ^ 2 / 2 ≤ (c2gd z w) ^ 2 :=
      div_le_self (sq_nonneg (c2gd z w)) (by norm_num)
    exact mul_le_mul_of_nonneg_left h4 hC
  have hfin : |fderiv ℝ f z (w - z)| + |fderiv ℝ f z z * (1 - w ⬝ᵥ z)|
      ≤ (2 * M + |B|) * (c2gd z w) ^ 2 := by
    rw [abs_mul, hone]
    exact le_trans hsum (le_trans (le_of_eq hsum2) (le_trans hsum3 hsum4))
  exact le_trans (abs_add_le _ _) hfin

theorem main (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ) (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hbdd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) :
    ∃ κ₂ r₂ : ℝ, 0 ≤ κ₂ ∧ 0 < r₂ ∧
      ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0},
        ∀ w ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, c2gd z w ≤ r₂ →
          |∑ i, w i * c2Frame f z i 2| ≤ κ₂ * c2gd z w ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := secBound f hf
  have hB : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 →
      |fderiv ℝ f x v| ≤ B := fun x hx v hv => (hbdd x hx v v hv hv).1
  refine ⟨(2 * M + |B|) / l, 1, ?_, by norm_num, ?_⟩
  · exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) hM0) (abs_nonneg B)) (le_of_lt hl)
  · intro z hz0 w hw0 hgd
    have hz : z ⬝ᵥ z = 1 ∧ f z = 0 := hz0
    have hw : w ⬝ᵥ w = 1 ∧ f w = 0 := hw0
    obtain ⟨v, hv1, hv2, hvl⟩ := htr z hz.1 hz.2
    have hs : l ≤ Real.sqrt
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z ⬝ᵥ
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z) :=
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.tang_grad_bound
        f z v l hv1 hv2 hvl
    have hs0 : 0 < Real.sqrt
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z ⬝ᵥ
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z) :=
      lt_of_lt_of_le hl hs
    have hnum : |w ⬝ᵥ SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T
        f z| ≤ (2 * M + |B|) * (c2gd z w) ^ 2 := pair_bound f B M hf hM0 hM hB z w hz hw
    rw [frame_col2, nrm_scale, abs_mul, abs_of_pos (inv_pos.mpr hs0)]
    have hnn : 0 ≤ (2 * M + |B|) * (c2gd z w) ^ 2 :=
      mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hM0) (abs_nonneg B))
        (sq_nonneg (c2gd z w))
    have step1 : (Real.sqrt
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z ⬝ᵥ
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z))⁻¹ *
        |w ⬝ᵥ SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z|
        ≤ (Real.sqrt
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z ⬝ᵥ
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z))⁻¹ *
        ((2 * M + |B|) * (c2gd z w) ^ 2) :=
      mul_le_mul_of_nonneg_left hnum (le_of_lt (inv_pos.mpr hs0))
    have step2 : (Real.sqrt
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z ⬝ᵥ
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs.c2T f z))⁻¹ *
        ((2 * M + |B|) * (c2gd z w) ^ 2) ≤ l⁻¹ * ((2 * M + |B|) * (c2gd z w) ^ 2) :=
      mul_le_mul_of_nonneg_right
        (inv_anti₀ hl hs) hnn
    have step3 : l⁻¹ * ((2 * M + |B|) * (c2gd z w) ^ 2) = ((2 * M + |B|) / l) * (c2gd z w) ^ 2 := by
      rw [div_eq_mul_inv]
      ring
    exact le_trans step1 (le_trans step2 (le_of_eq step3))


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_fr_flat
