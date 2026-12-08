import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_flow -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics

abbrev FMV := Fin 3 → ℝ
abbrev FME := EuclideanSpace ℝ (Fin 3)
abbrev fmZ (f : FMV → ℝ) : Set FMV := {x | x ⬝ᵥ x = 1 ∧ f x = 0}
abbrev fmTrans (f : FMV → ℝ) (l : ℝ) :=
  ∀ x ∈ fmZ f, ∃ v : FMV, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v

noncomputable def fmE : FMV ≃L[ℝ] FME :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

theorem fm_inner (x y : FMV) : inner ℝ (fmE x) (fmE y) = x ⬝ᵥ y := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem fm_enorm (x : FMV) : ‖fmE x‖ = Real.sqrt (x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by
    change ‖x i‖ ^ 2 = x i * x i
    rw [Real.norm_eq_abs, sq_abs, pow_two])

theorem fm_unit_norm (x : FMV) (hx : x ⬝ᵥ x = 1) : ‖fmE x‖ = 1 := by
  rw [fm_enorm, hx, Real.sqrt_one]

theorem fm_sup_le (x : FMV) : ‖x‖ ≤ ‖fmE x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  exact PiLp.norm_apply_le (fmE x) i

noncomputable def fmDot (x : FMV) : FMV →L[ℝ] ℝ :=
  (innerSL ℝ (fmE x)).comp fmE.toContinuousLinearMap

theorem fm_dot_apply (x y : FMV) : fmDot x y = x ⬝ᵥ y := fm_inner x y

theorem fm_hasDeriv_dot (x : FMV) {γ : ℝ → FMV} {v : FMV} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun u => x ⬝ᵥ γ u) (x ⬝ᵥ v) t := by
  simpa only [Function.comp_def, fm_dot_apply] using
    (fmDot x).hasFDerivAt.comp_hasDerivAt t h

theorem fm_tpos {f : FMV → ℝ} {l : ℝ} (hl : 0 < l) (ht : fmTrans f l)
    {x : FMV} (hx : x ∈ fmZ f) : 0 < c2T f x ⬝ᵥ c2T f x := by
  obtain ⟨v, hv, hvx, hd⟩ := ht x hx
  exact Real.sqrt_pos.mp (hl.trans_le
    (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.tang_grad_bound f x v l hv hvx hd))

theorem fm_nx (f : FMV → ℝ) {x : FMV} (hx : x ⬝ᵥ x = 1) :
    c2Nrm f x ⬝ᵥ x = 0 := by
  rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.c2Nrm_eq]
  simp [c2T, smul_dotProduct, sub_dotProduct, hx]

theorem fm_nn (f : FMV → ℝ) {x : FMV} (ht : 0 < c2T f x ⬝ᵥ c2T f x) :
    c2Nrm f x ⬝ᵥ c2Nrm f x = 1 := by
  rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.c2Nrm_eq,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hs := Real.sq_sqrt ht.le
  have hn := (Real.sqrt_pos.mpr ht).ne'
  generalize he : c2T f x ⬝ᵥ c2T f x = q at hs hn ⊢
  field_simp [hn]
  nlinarith only [hs]

theorem fm_unit {f : FMV → ℝ} {l : ℝ} (hl : 0 < l) (ht : fmTrans f l)
    {x : FMV} (hx : x ∈ fmZ f) : c2X f x ⬝ᵥ c2X f x = 1 := by
  change (c2Nrm f x ⨯₃ x) ⬝ᵥ (c2Nrm f x ⨯₃ x) = 1
  rw [cross_dot_cross, fm_nn f (fm_tpos hl ht hx), hx.1, dotProduct_comm x, fm_nx f hx.1]
  norm_num

theorem fm_contDiff {f : FMV → ℝ} {l : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (ht : fmTrans f l) {x : FMV} (hx : x ∈ fmZ f) : ContDiffAt ℝ 1 (c2X f) x :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.c2X_contDiffAt_on_Z
    f l hf hl (fun y hy hfy => ht y ⟨hy, hfy⟩) x hx.1 hx.2

theorem fm_compact {f : FMV → ℝ} (hf : ContDiff ℝ 2 f) : IsCompact (fmZ f) :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.z_compact f hf.continuous

theorem fm_chord (x y : FMV) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ‖fmE (x - y)‖ ≤ c2gd x y := by
  have hb := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_le_one x y hx hy
  have hc : Real.cos (c2gd x y) = x ⬝ᵥ y := Real.cos_arccos hb.1 hb.2
  have hg : 0 ≤ c2gd x y := Real.arccos_nonneg _
  have hp : c2gd x y ≤ Real.pi := Real.arccos_le_pi _
  have hsin := Real.sin_half_eq_sqrt (x := c2gd x y) hg (by linarith [Real.pi_pos])
  have hsq : (x - y) ⬝ᵥ (x - y) = 2 - 2 * (x ⬝ᵥ y) := by
    simp only [sub_dotProduct, dotProduct_sub, hx, hy, dotProduct_comm y x]
    ring
  rw [fm_enorm, hsq, ← hc, show 2 - 2 * Real.cos (c2gd x y) = 4 * ((1 - Real.cos (c2gd x y)) / 2) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num, ← hsin]
  linarith [Real.sin_le (show 0 ≤ c2gd x y / 2 by linarith)]

theorem checkstage : True := True.intro
theorem fm_mvt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ v : ℝ → E} (h : ∀ t, HasDerivAt γ (v t) t) (a b C : ℝ)
    (hC : ∀ t ∈ Set.Icc (min a b) (max a b), ‖v t‖ ≤ C) :
    ‖γ b - γ a‖ ≤ C * |b - a| := by
  rw [← Real.norm_eq_abs]
  exact (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (h t).differentiableAt) (fun t ht => by rw [(h t).deriv]; exact hC t ht)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

theorem fm_arc_deriv_bound {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {x y v : FMV} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hv : v ⬝ᵥ v = 1)
    (hyv : y ⬝ᵥ v = 0) :
    |a * (x ⬝ᵥ y)| < 1 ∧
    |-(1 / Real.sqrt (1 - (a * (x ⬝ᵥ y)) ^ 2)) * (a * (x ⬝ᵥ v))| ≤ 1 := by
  have hb := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_le_one x y hx hy
  have hab : |a * (x ⬝ᵥ y)| < 1 := by
    rw [abs_mul, abs_of_pos ha.1]
    exact (mul_le_of_le_one_right ha.1.le (abs_le.mpr hb)).trans_lt ha.2
  refine ⟨hab, ?_⟩
  have hs : 0 < 1 - (a * (x ⬝ᵥ y)) ^ 2 := by
    apply sub_pos.mpr
    simpa only [one_pow] using (sq_lt_sq).2 (show |a * (x ⬝ᵥ y)| < |(1:ℝ)| by rwa [abs_one])
  have hp : (x - (x ⬝ᵥ y) • y) ⬝ᵥ v = x ⬝ᵥ v := by
    simp [sub_dotProduct, smul_dotProduct, hyv]
  have hc := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.cs_dot_le_sqrt
    (x - (x ⬝ᵥ y) • y) v hv
  rw [hp, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.dot_sq_sub x y hy, hx] at hc
  have hroot : |a * (x ⬝ᵥ v)| ≤ Real.sqrt (1 - (a * (x ⬝ᵥ y)) ^ 2) := by
    rw [abs_mul, abs_of_pos ha.1]
    calc a * |x ⬝ᵥ v| ≤ |x ⬝ᵥ v| := mul_le_of_le_one_left (abs_nonneg _) ha.2.le
      _ ≤ Real.sqrt (1 - (x ⬝ᵥ y) ^ 2) := hc
      _ ≤ Real.sqrt (1 - (a * (x ⬝ᵥ y)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hsq : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2, mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le)]
        have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (x ⬝ᵥ y))
        rw [mul_pow]
        linarith
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hs)).2 (by simpa using hroot)

theorem fm_arc_upper {γ v : ℝ → FMV} (h : ∀ t, HasDerivAt γ (v t) t)
    (hu : ∀ t, γ t ⬝ᵥ γ t = 1) (hv : ∀ t, v t ⬝ᵥ v t = 1)
    (ht : ∀ t, γ t ⬝ᵥ v t = 0) (s : ℝ) : c2gd (γ 0) (γ s) ≤ |s| := by
  let H := fun a : ℝ => |Real.arccos (a * (γ 0 ⬝ᵥ γ s)) - Real.arccos (a * (γ 0 ⬝ᵥ γ 0))|
  have hc : Continuous H := by dsimp [H]; fun_prop
  have hclosed : IsClosed {a | H a ≤ |s|} := isClosed_le hc continuous_const
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {a | H a ≤ |s|} := by
    intro a ha
    let g := fun t => Real.arccos (a * (γ 0 ⬝ᵥ γ t))
    let D := fun t => -(1 / Real.sqrt (1 - (a * (γ 0 ⬝ᵥ γ t)) ^ 2)) * (a * (γ 0 ⬝ᵥ v t))
    have hb t := fm_arc_deriv_bound ha (hu 0) (hu t) (hv t) (ht t)
    have hd t : HasDerivAt g (D t) t := by
      have hi := abs_lt.mp (hb t).1
      refine HasDerivAt.comp (h₂ := Real.arccos) t (h := fun u => a * (γ 0 ⬝ᵥ γ u))
        (Real.hasDerivAt_arccos hi.1.ne' hi.2.ne) ?_
      exact (fm_hasDeriv_dot (γ 0) (h t)).const_mul a
    simpa only [Set.mem_ofPred_eq, H, g, Real.norm_eq_abs, sub_zero, one_mul] using
      fm_mvt hd 0 s 1 (fun t _ => by rw [Real.norm_eq_abs]; exact (hb t).2)
  have h1 : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  have hle := (closure_minimal hsub hclosed) h1
  simpa only [Set.mem_ofPred_eq, H, one_mul, hu 0, Real.arccos_one, sub_zero,
    c2gd, abs_of_nonneg (Real.arccos_nonneg _)] using hle

theorem fm_curve_mvt {γ v : ℝ → FMV} (h : ∀ t, HasDerivAt γ (v t) t)
    (hv : ∀ t, v t ⬝ᵥ v t = 1) (a b : ℝ) :
    ‖fmE (γ b - γ a)‖ ≤ |b - a| := by
  have hd t : HasDerivAt (fun t => fmE (γ t)) (fmE (v t)) t :=
    fmE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h t)
  simpa only [map_sub, one_mul] using fm_mvt hd a b 1
    (fun t _ => (fm_unit_norm _ (hv t)).le)

theorem fm_arc_lower {γ v : ℝ → FMV} (h : ∀ t, HasDerivAt γ (v t) t)
    (hu : ∀ t, γ t ⬝ᵥ γ t = 1) (hv : v 0 ⬝ᵥ v 0 = 1) {K : ℝ} (hK : 0 ≤ K)
    (hvar : ∀ t, ‖fmE (v t - v 0)‖ ≤ K * |t|) (s : ℝ) :
    |s| ≤ c2gd (γ 0) (γ s) + K * s ^ 2 := by
  let g := fun t => fmE (γ t) - t • fmE (v 0)
  have hd t : HasDerivAt g (fmE (v t - v 0)) t := by
    rw [map_sub]
    exact (fmE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h t)).sub
      (by simpa using (hasDerivAt_id t).smul_const (fmE (v 0)))
  have hB t (ht : t ∈ Set.Icc (min 0 s) (max 0 s)) : ‖fmE (v t - v 0)‖ ≤ K * |s| := by
    have hb : |t| ≤ |s| := abs_le.mpr
      ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans ht.1,
        ht.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    exact (hvar t).trans (mul_le_mul_of_nonneg_left hb hK)
  have hr := fm_mvt hd 0 s (K * |s|) hB
  rw [sub_zero, mul_assoc, ← pow_two, sq_abs] at hr
  have hh : s • fmE (v 0) = (fmE (γ s) - fmE (γ 0)) - (g s - g 0) := by
    dsimp [g]
    simp only [zero_smul, sub_zero]
    abel
  calc |s| = ‖s • fmE (v 0)‖ := by rw [norm_smul, fm_unit_norm _ hv, mul_one, Real.norm_eq_abs]
    _ ≤ ‖fmE (γ s) - fmE (γ 0)‖ + ‖g s - g 0‖ := by rw [hh]; exact norm_sub_le _ _
    _ ≤ c2gd (γ 0) (γ s) + K * s ^ 2 := by
      rw [norm_sub_rev, ← map_sub]
      exact add_le_add (fm_chord _ _ (hu 0) (hu s)) hr

theorem fm_eLip {f : FMV → ℝ} {l : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (ht : fmTrans f l) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ fmZ f, ∀ y ∈ fmZ f,
    ‖fmE (c2X f x - c2X f y)‖ ≤ K * ‖fmE (x - y)‖ := by
  have hloc : LocallyLipschitzOn (fmZ f) (fun x => fmE (c2X f x)) := by
    intro x hx
    have hd := fmE.toContinuousLinearMap.contDiff.contDiffAt.comp x (fm_contDiff hf hl ht hx)
    obtain ⟨K, U, hU, hKU⟩ := hd.exists_lipschitzOnWith
    exact ⟨K, U, nhdsWithin_le_nhds hU, hKU⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact (fm_compact hf)
  refine ⟨K, K.2, fun x hx y hy => ?_⟩
  rw [map_sub, ← dist_eq_norm]
  exact (hK.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_left (by
    rw [dist_eq_norm]; exact fm_sup_le _) K.2)
theorem fm_normal_kernel (f : FMV → ℝ) (x u : FMV) (hx : x ⬝ᵥ u = 0)
    (hf : fderiv ℝ f x u = 0) : c2Nrm f x ⬝ᵥ u = 0 := by
  rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.c2Nrm_eq]
  rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.fderiv_dot_grad] at hf
  simp [c2T, smul_dotProduct, sub_dotProduct, hx, hf]

theorem fm_frame_kernel {f : FMV → ℝ} {l : ℝ} (hl : 0 < l) (ht : fmTrans f l)
    {x : FMV} (hx : x ∈ fmZ f) (u : FMV) (h₁ : c2X f x ⬝ᵥ u = 0)
    (h₂ : x ⬝ᵥ u = 0) (h₃ : fderiv ℝ f x u = 0) : u = 0 := by
  have hn := fm_normal_kernel f x u h₂ h₃
  have hc : c2X f x ⨯₃ u = 0 := by
    change (c2Nrm f x ⨯₃ x) ⨯₃ u = 0
    rw [cross_cross_eq_smul_sub_smul, hn, h₂, zero_smul, zero_smul, sub_zero]
  have hq := cross_dot_cross (c2X f x) u (c2X f x) u
  rw [hc, zero_dotProduct, fm_unit hl ht hx, dotProduct_comm u (c2X f x), h₁] at hq
  apply dotProduct_self_eq_zero.mp
  simpa using hq.symm

theorem fm_self_deriv (x : FMV) :
    HasFDerivAt (fun u : FMV => u ⬝ᵥ u) ((2 : ℝ) • fmDot x) x := by
  have h := fmE.toContinuousLinearMap.hasFDerivAt (x := x)
  convert h.inner ℝ h using 1
  · funext u
    exact (fm_inner u u).symm
  · ext u
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, fm_dot_apply]
    change (2 : ℝ) * (x ⬝ᵥ u) = inner ℝ (fmE x) (fmE u) + inner ℝ (fmE u) (fmE x)
    rw [fm_inner, fm_inner, dotProduct_comm u x]
    ring

theorem fm_local_chart {f : FMV → ℝ} {l : ℝ} (hf : ContDiff ℝ 2 f)
    (hl : 0 < l) (ht : fmTrans f l) {x : FMV} (hx : x ∈ fmZ f) :
    ∃ ε > 0, Set.InjOn (fun u : FMV => (c2X f x ⬝ᵥ u, u ⬝ᵥ u, f u)) (Metric.ball x ε) := by
  let F := fun u : FMV => (c2X f x ⬝ᵥ u, u ⬝ᵥ u, f u)
  let L := (fmDot (c2X f x)).prod (((2 : ℝ) • fmDot x).prod (fderiv ℝ f x))
  have heq : (fun u : FMV => c2X f x ⬝ᵥ u) = fmDot (c2X f x) :=
    funext fun u => (fm_dot_apply _ u).symm
  have h₁ : ContDiff ℝ 1 (fun u : FMV => c2X f x ⬝ᵥ u) := by
    rw [heq]
    exact (fmDot (c2X f x)).contDiff
  have h₂ : ContDiff ℝ 1 (fun u : FMV => u ⬝ᵥ u) := by
    have hc := fmE.toContinuousLinearMap.contDiff (n := 1)
    rw [show (fun u : FMV => u ⬝ᵥ u) = (fun u : FMV => inner ℝ (fmE u) (fmE u)) from
      funext fun u => (fm_inner u u).symm]
    exact ContDiff.inner ℝ hc hc
  have hF : ContDiff ℝ 1 F := h₁.prodMk (h₂.prodMk (hf.of_le (by norm_num)))
  have hD : HasFDerivAt F L x := by
    change HasFDerivAt (fun u : FMV => ((fun v => c2X f x ⬝ᵥ v) u, u ⬝ᵥ u, f u)) L x
    rw [heq]
    exact (fmDot (c2X f x)).hasFDerivAt.prodMk ((fm_self_deriv x).prodMk
      ((hf.differentiable (by norm_num)) x).hasFDerivAt)
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero L.toLinearMap).2
    intro u hu
    have hproj : c2X f x ⬝ᵥ u = 0 := by
      rw [← fm_dot_apply]
      exact congrArg Prod.fst hu
    have hr : (2 : ℝ) * (x ⬝ᵥ u) = 0 := by
      rw [← fm_dot_apply]
      exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hu
    have hfr : fderiv ℝ f x u = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hu
    exact fm_frame_kernel hl ht hx u hproj ((mul_eq_zero.mp hr).resolve_left (by norm_num)) hfr
  have hdims : Module.finrank ℝ FMV = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    simp [FMV, Module.finrank_prod]
  have hs : Function.Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdims).mp hi
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt F e.toContinuousLinearMap x :=
    hF.contDiffAt.hasStrictFDerivAt' hD (by norm_num)
  let P := hStrict.toOpenPartialHomeomorph F
  have hxP : x ∈ P.source := hStrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (P.open_source.mem_nhds hxP)
  exact ⟨ε, hε, fun y hy z hz hyz => P.injOn (hb hy) (hb hz) hyz⟩

theorem fm_projection_hits {γ v : ℝ → FMV} (h : ∀ t, HasDerivAt γ (v t) t)
    (hv : ContinuousAt v 0) (a : FMV) (h0 : a ⬝ᵥ v 0 = 1)
    {U : Set FMV} (hU : U ∈ nhds (γ 0)) {T : ℝ} (hT : 0 < T) :
    ∃ δ > 0, ∀ b : ℝ, |b - a ⬝ᵥ γ 0| < δ →
      ∃ t, |t| < T ∧ γ t ∈ U ∧ a ⬝ᵥ γ t = b := by
  let g := fun t => a ⬝ᵥ γ t
  let D := fun t => a ⬝ᵥ v t
  have hg t : HasDerivAt g (D t) t := fm_hasDeriv_dot a (h t)
  have hd : ContinuousAt D 0 := by
    simpa only [D, Function.comp_def, fm_dot_apply] using
      (fmDot a).continuous.continuousAt.comp hv
  have hn₁ : {t | 1 / 2 < D t} ∈ nhds (0 : ℝ) := hd.preimage_mem_nhds
    (Ioi_mem_nhds (show 1 / 2 < D 0 by change 1 / 2 < a ⬝ᵥ v 0; rw [h0]; norm_num))
  have hn₂ : γ ⁻¹' U ∈ nhds (0 : ℝ) := (h 0).continuousAt.preimage_mem_nhds hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hn₁ hn₂)
  let d := min ε T / 2
  have hd0 : 0 < d := half_pos (lt_min hε hT)
  have hdε : d < ε := (half_lt_self (lt_min hε hT)).trans_le (min_le_left ..)
  have hdT : d < T := (half_lt_self (lt_min hε hT)).trans_le (min_le_right ..)
  have hgood t (hmem : t ∈ Set.Icc (-d) d) : 1 / 2 < D t ∧ γ t ∈ U := by
    apply hsub
    simpa [Metric.mem_ball, Real.dist_eq] using (abs_le.mpr hmem).trans_lt hdε
  have hcont : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hchange (x y : ℝ) (hx : x ∈ Set.Icc (-d) d) (hy : y ∈ Set.Icc (-d) d) (hxy : x ≤ y) :
      1 / 2 * (y - x) ≤ g y - g x :=
    (convex_Icc (-d) d).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
      (fun t hmem => by rw [(hg t).deriv]; exact (hgood t (interior_subset hmem)).1.le)
      x hx y hy hxy
  have hneg := hchange (-d) 0 ⟨le_rfl, by linarith⟩ ⟨by linarith, hd0.le⟩ (by linarith)
  have hpos := hchange 0 d ⟨by linarith, hd0.le⟩ ⟨by linarith, le_rfl⟩ hd0.le
  refine ⟨d / 2, half_pos hd0, fun b hb => ?_⟩
  change |b - g 0| < d / 2 at hb
  have hb' := abs_lt.mp hb
  have hmem : b ∈ Set.Icc (g (-d)) (g d) := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, htb⟩ := intermediate_value_Icc (show -d ≤ d by linarith) hcont.continuousOn hmem
  exact ⟨t, (abs_le.mpr ht).trans_lt hdT, (hgood t ht).2, htb⟩

theorem fm_orbit_near {f : FMV → ℝ} {l : ℝ} (hf : ContDiff ℝ 2 f)
    (hl : 0 < l) (ht : fmTrans f l) {x : FMV} (hx : x ∈ fmZ f)
    {γ : ℝ → FMV} (hγ : ∀ t, γ t ∈ fmZ f) (h0 : γ 0 = x)
    (hode : ∀ t, HasDerivAt γ (c2X f (γ t)) t) {T : ℝ} (hT : 0 < T) :
    ∃ U : Set FMV, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ fmZ f, y ∈ U → ∃ t, |t| < T ∧ γ t = y := by
  obtain ⟨ε, hε, hεinj⟩ := fm_local_chart hf hl ht hx
  have hc : ContinuousAt (fun t => c2X f (γ t)) 0 :=
    (fm_contDiff hf hl ht (hγ 0)).continuousAt.comp (hode 0).continuousAt
  have hvel : c2X f x ⬝ᵥ c2X f (γ 0) = 1 := by rw [h0]; exact fm_unit hl ht hx
  have hU : Metric.ball x ε ∈ nhds (γ 0) := by rw [h0]; exact Metric.ball_mem_nhds _ hε
  obtain ⟨δ, hδ, hhit⟩ := fm_projection_hits hode hc (c2X f x) hvel hU hT
  let V := {y : FMV | |c2X f x ⬝ᵥ y - c2X f x ⬝ᵥ x| < δ}
  have hV : IsOpen V := isOpen_lt (by
    have hC : Continuous (fun y : FMV => c2X f x ⬝ᵥ y) := by
      rw [show (fun y : FMV => c2X f x ⬝ᵥ y) = fmDot (c2X f x) from
        funext fun y => (fm_dot_apply _ y).symm]
      exact (fmDot (c2X f x)).continuous
    exact (hC.sub continuous_const).abs) continuous_const
  refine ⟨Metric.ball x ε ∩ V, Metric.isOpen_ball.inter hV,
    ⟨Metric.mem_ball_self hε, ?_⟩, ?_⟩
  · change |c2X f x ⬝ᵥ x - c2X f x ⬝ᵥ x| < δ
    simpa using hδ
  · intro y hy hyU
    have hb : |c2X f x ⬝ᵥ y - c2X f x ⬝ᵥ γ 0| < δ := by rw [h0]; exact hyU.2
    obtain ⟨t, htT, htU, hty⟩ := hhit _ hb
    have htZ := hγ t
    refine ⟨t, htT, hεinj htU hyU.1 ?_⟩
    change (c2X f x ⬝ᵥ γ t, γ t ⬝ᵥ γ t, f (γ t)) = (c2X f x ⬝ᵥ y, y ⬝ᵥ y, f y)
    rw [hty, htZ.1, htZ.2, hy.1, hy.2]
theorem fm_time_bound (K d s : ℝ) (hsmall : K * |s| ≤ 1 / 2)
    (hlo : |s| ≤ d + K * s ^ 2) : |s| ≤ 2 * d := by
  have hm := mul_le_mul_of_nonneg_right hsmall (abs_nonneg s)
  rw [mul_assoc, ← pow_two, sq_abs] at hm
  linarith

theorem fm_uniform_reach {f : FMV → ℝ} {l K T : ℝ}
    (hf : ContDiff ℝ 2 f) (hl : 0 < l) (ht : fmTrans f l)
    (hK : 0 ≤ K) (hT : 0 < T) (hsize : K * (2 * T) ≤ 1 / 2)
    (Φ : FMV → ℝ → FMV)
    (hinv : ∀ z ∈ fmZ f, ∀ t, Φ z t ∈ fmZ f)
    (hid : ∀ z ∈ fmZ f, Φ z 0 = z)
    (hgrp : ∀ z ∈ fmZ f, ∀ s t, Φ (Φ z s) t = Φ z (s + t))
    (hode : ∀ z ∈ fmZ f, ∀ t, HasDerivAt (Φ z) (c2X f (Φ z t)) t)
    (hlo : ∀ z ∈ fmZ f, ∀ s, |s| ≤ c2gd z (Φ z s) + K * s ^ 2) :
    ∃ R > 0, ∀ z ∈ fmZ f, ∀ w ∈ fmZ f, c2gd z w < R →
      ∃ s, |s| ≤ 2 * c2gd z w ∧ Φ z s = w := by
  classical
  have hlocal (x : fmZ f) : ∃ U : Set FMV, IsOpen U ∧ (x : FMV) ∈ U ∧
      ∀ y ∈ fmZ f, y ∈ U → ∃ t, |t| < T ∧ Φ x t = y :=
    fm_orbit_near hf hl ht x.2 (hinv x x.2) (hid x x.2) (hode x x.2) hT
  choose U hU hxU hparam using hlocal
  have hcover : fmZ f ⊆ ⋃ x, U x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨R, hR, hLeb⟩ := lebesgue_number_lemma_of_metric (fm_compact hf) hU hcover
  refine ⟨R, hR, fun z hz w hw hd => ?_⟩
  obtain ⟨x, hball⟩ := hLeb z hz
  have hwz : w ∈ Metric.ball z R := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact ((fm_sup_le _).trans (fm_chord z w hz.1 hw.1)).trans_lt hd
  obtain ⟨u, hu, hzu⟩ := hparam x z hz (hball (Metric.mem_ball_self hR))
  obtain ⟨v, hv, hwv⟩ := hparam x w hw (hball hwz)
  have heq : Φ z (v - u) = w := by
    rw [← hzu, hgrp x x.2, add_sub_cancel, hwv]
  have htime : |v - u| ≤ 2 * T := by linarith [abs_sub v u]
  have hmul : K * |v - u| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left htime hK).trans hsize
  have hlow := hlo z hz (v - u)
  rw [heq] at hlow
  exact ⟨v - u, fm_time_bound K (c2gd z w) (v - u) hmul hlow, heq⟩

theorem fm_both_bounds {f : FMV → ℝ} {l K : ℝ} (hl : 0 < l)
    (ht : fmTrans f l) (hK : 0 ≤ K) (hLip : ∀ x ∈ fmZ f, ∀ y ∈ fmZ f,
      ‖fmE (c2X f x - c2X f y)‖ ≤ K * ‖fmE (x - y)‖)
    (Φ : FMV → ℝ → FMV) (hinv : ∀ z ∈ fmZ f, ∀ t, Φ z t ∈ fmZ f)
    (hid : ∀ z ∈ fmZ f, Φ z 0 = z)
    (hode : ∀ z ∈ fmZ f, ∀ t, HasDerivAt (Φ z) (c2X f (Φ z t)) t) :
    ∀ z ∈ fmZ f, ∀ s, c2gd z (Φ z s) ≤ |s| ∧ |s| ≤ c2gd z (Φ z s) + K * s ^ 2 := by
  intro z hz s
  have hu t := (hinv z hz t).1
  have hv t := fm_unit hl ht (hinv z hz t)
  have htang t :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.X_dot_x f (Φ z t)
  have hvar (t : ℝ) : ‖fmE (c2X f (Φ z t) - c2X f (Φ z 0))‖ ≤ K * |t| := by
    apply (hLip _ (hinv z hz t) _ (hinv z hz 0)).trans
    refine mul_le_mul_of_nonneg_left ?_ hK
    simpa only [sub_zero] using fm_curve_mvt (hode z hz) hv 0 t
  simpa only [hid z hz] using And.intro (fm_arc_upper (hode z hz) hu hv htang s)
    (fm_arc_lower (hode z hz) hu (hv 0) hK hvar s)

theorem main (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ) (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (_hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ,
      v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (_r : ℝ)
    (hinv : ∀ z ∈ fmZ f, ∀ t, Φ z t ∈ fmZ f)
    (hid : ∀ z ∈ fmZ f, Φ z 0 = z)
    (hgrp : ∀ z ∈ fmZ f, ∀ s t, Φ (Φ z s) t = Φ z (s + t))
    (hode : ∀ z ∈ fmZ f, ∀ s, HasDerivAt (fun t => Φ z t) (c2X f (Φ z s)) s) :
    ∃ (κ r' : ℝ), 0 ≤ κ ∧ 0 < r' ∧
    (∀ z ∈ fmZ f, ∀ s, |s| ≤ r' →
      c2gd z (Φ z s) ≤ |s| ∧ |s| ≤ c2gd z (Φ z s) + κ * s ^ 2) ∧
    (∀ z ∈ fmZ f, ∀ w ∈ fmZ f, c2gd z w < r' →
      ∃ s, |s| ≤ 2 * c2gd z w ∧ Φ z s = w) := by
  have ht : fmTrans f l := fun z hz => htr z hz.1 hz.2
  obtain ⟨K, hK, hLip⟩ := fm_eLip hf hl ht
  have hmetrics := fm_both_bounds hl ht hK hLip Φ hinv hid hode
  let T := 1 / (4 * (K + 1))
  have hp : 0 < 4 * (K + 1) := by positivity
  have hT : 0 < T := one_div_pos.mpr hp
  have hsize : K * (2 * T) ≤ 1 / 2 := by
    change K * (2 * (1 / (4 * (K + 1)))) ≤ 1 / 2
    rw [mul_one_div, ← mul_div_assoc]
    exact (div_le_iff₀ hp).2 (by linarith)
  obtain ⟨R, hR, hreach⟩ := fm_uniform_reach hf hl ht hK hT hsize Φ hinv hid hgrp hode
    (fun z hz s => (hmetrics z hz s).2)
  exact ⟨K, R, hK, hR, fun z hz s _ => hmetrics z hz s, hreach⟩


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics
