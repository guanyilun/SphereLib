import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs
import SphereLib.Internal.Service.lean_service.C2CROSS2_c2p_assembly
import SphereLib.Internal.Service.lean_service.C2CROSS2_c2_limit
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc

abbrev zE := EuclideanSpace ℝ (Fin 3)

def zE' (x : Fin 3 → ℝ) : zE := WithLp.toLp 2 x

theorem z_sq (x : Fin 3 → ℝ) : ‖zE' x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [zE', dotProduct, sq]

theorem z_chord_sq {x y : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    dist (zE' x) (zE' y) ^ 2 = 2 - 2 * (x ⬝ᵥ y) := by
  rw [dist_eq_norm, show zE' x - zE' y = zE' (x - y) from rfl, z_sq]
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hx hy ⊢
  nlinarith only [hx, hy]

theorem z_chord {x y : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    dist (zE' x) (zE' y) = 2 * Real.sin (c2gd x y / 2) := by
  have hs := z_chord_sq hx hy
  have ht : dist (zE' x) (zE' y) ≤ 2 := by
    calc
      _ ≤ dist (zE' x) 0 + dist 0 (zE' y) := dist_triangle ..
      _ = 2 := by
        have h1 := z_sq x
        have h2 := z_sq y
        rw [hx] at h1
        rw [hy] at h2
        rw [dist_zero_right, dist_zero_left]
        rw [(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h1),
          (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h2)]
        norm_num
  have hdot : x ⬝ᵥ y ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · nlinarith [dist_nonneg (x := zE' x) (y := zE' y)]
    · nlinarith [sq_nonneg (dist (zE' x) (zE' y))]
  have hc := Real.cos_arccos hdot.1 hdot.2
  change Real.cos (c2gd x y) = x ⬝ᵥ y at hc
  have h := Real.cos_two_mul (c2gd x y / 2)
  rw [show 2 * (c2gd x y / 2) = c2gd x y by ring, hc] at h
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ c2gd x y / 2 from div_nonneg (Real.arccos_nonneg _) (by norm_num))
    (show c2gd x y / 2 ≤ Real.pi from by
      have := Real.arccos_le_pi (x ⬝ᵥ y)
      change Real.arccos (x ⬝ᵥ y) / 2 ≤ Real.pi
      linarith [Real.pi_pos])
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  nlinarith [Real.sin_sq_add_cos_sq (c2gd x y / 2)]

theorem z_chord_le {x y : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    dist (zE' x) (zE' y) ≤ c2gd x y := by
  rw [z_chord hx hy]
  linarith [Real.sin_le (show 0 ≤ c2gd x y / 2 from div_nonneg (Real.arccos_nonneg _) (by norm_num))]

theorem z_arcs_cont {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ}
    (h : c2ArcSystem Z P κ r n γ len) (hZ : ∀ x ∈ Z, x ⬝ᵥ x = 1) (j : Fin n) :
    ContinuousOn (fun t => zE' (γ j t)) (Set.Icc 0 (len j)) := by
  refine LipschitzOnWith.continuousOn (K := 1) ?_
  refine (lipschitzOnWith_iff_dist_le_mul).2 ?_
  intro s hs t ht
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  exact (z_chord_le (hZ _ (h.2.2.2.1 j s hs.1 hs.2)) (hZ _ (h.2.2.2.1 j t ht.1 ht.2))).trans
    ((h.2.2.2.2.2.1 j s t hs.1 hs.2 ht.1 ht.2).1.trans (min_le_left ..))

theorem z_cyclic_inj {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ}
    (h : c2ArcSystem Z P κ r n γ len) (hZ : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r)
    {j k : Fin n} {s t : ℝ} (hs : s ∈ Set.Icc 0 (len j)) (ht : t ∈ Set.Icc 0 (len k))
    (eq : γ j s = γ k t) : j = k ∧ (s = t ∨ |s - t| = len j) := by
  have hd : c2gd (γ j s) (γ k t) = 0 := by
    rw [← eq, c2gd, hZ _ (h.2.2.2.1 j s hs.1 hs.2), Real.arccos_one]
  have hi := h.2.2.2.2.2.2 j k s t hs.1 hs.2 ht.1 ht.2 (hd ▸ hr)
  refine ⟨hi.1, ?_⟩
  have hh := hi.2
  rw [hd, mul_zero, c2cd, min_le_iff] at hh
  rcases hh with hh | hh
  · exact Or.inl (sub_eq_zero.mp (abs_nonpos_iff.mp hh))
  · right
    rw [← hi.1] at ht
    have hle : |s - t| ≤ len j := abs_le.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩
    linarith

noncomputable abbrev zSphere := SphereLib.Slepian.toSphere

theorem z_econt : Continuous (WithLp.ofLp : zE → Fin 3 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous

theorem z_toEcont : Continuous zE' :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous

theorem z_eq_of_E {x y : Fin 3 → ℝ} (h : zE' x = zE' y) : x = y :=
  congrArg WithLp.ofLp h

noncomputable def zH (g : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ := zSphere t (g t)

noncomputable def zV (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sin t ^ 2 * deriv g t ^ 2)

theorem z_unit (t p : ℝ) : zSphere t p ⬝ᵥ zSphere t p = 1 :=
  SphereLib.Internal.Service.lean_service.C2CROSS2_c2p_assembly.toSphere_norm t p

theorem z_Hderiv {g : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ g t) :
    ∃ v : zE, HasDerivAt (fun s => zE' (zH g s)) v t ∧ ‖v‖ = zV g t := by
  let d := deriv g t
  let w : Fin 3 → ℝ := ![Real.cos t * Real.cos (g t) + Real.sin t * (-Real.sin (g t) * d),
    Real.cos t * Real.sin (g t) + Real.sin t * (Real.cos (g t) * d), -Real.sin t]
  refine ⟨zE' w, ?_, ?_⟩
  · have h : HasDerivAt (zH g) w t := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact (Real.hasDerivAt_sin t).mul ((Real.hasDerivAt_cos (g t)).comp t hd.hasDerivAt)
      · exact (Real.hasDerivAt_sin t).mul ((Real.hasDerivAt_sin (g t)).comp t hd.hasDerivAt)
      · exact Real.hasDerivAt_cos t
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  · apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    change ‖zE' w‖ ^ 2 = (Real.sqrt (1 + Real.sin t ^ 2 * deriv g t ^ 2)) ^ 2
    rw [z_sq, Real.sq_sqrt (by positivity)]
    simp only [w, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    change _ = 1 + Real.sin t ^ 2 * d ^ 2
    linear_combination (Real.cos t ^ 2 + Real.sin t ^ 2 * d ^ 2) *
      Real.sin_sq_add_cos_sq (g t) + Real.sin_sq_add_cos_sq t

theorem z_Fsmooth {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => lzF f p.1 p.2) :=
  SphereLib.Internal.Service.lean_service.C2CROSS2_c2_limit.F_smooth f hf

theorem z_graph_regular {f : (Fin 3 → ℝ) → ℝ} {l c η : ℝ} {g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hb : lzBox f l c η g) :
    let I := Set.Icc (Real.pi / 2 - c) (Real.pi / 2 + c)
    (∀ θ ∈ I, DifferentiableAt ℝ g θ) ∧ ContinuousOn (zH g) I ∧ ContinuousOn (zV g) I := by
  intro I
  have hd : ∀ θ ∈ I, DifferentiableAt ℝ g θ := fun θ hθ =>
    (hb.2.2.2.2.1 θ hθ).2.2.differentiableAt
  have hg : ContinuousOn g I := fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt
  refine ⟨hd, fun θ hθ => ?_, ?_⟩
  · obtain ⟨v, hv, _⟩ := z_Hderiv (hd θ hθ)
    exact (z_econt.continuousAt.comp hv.continuousAt).continuousWithinAt
  · have hpair : ContinuousOn (fun θ : ℝ => (θ, g θ)) I := continuousOn_id.prodMk hg
    have h1 := (SphereLib.Internal.Service.lean_service.C2CROSS2_c2_limit.cont_sec1 (z_Fsmooth hf)).comp_continuousOn hpair
    have h2 := (SphereLib.Internal.Service.lean_service.C2CROSS2_c2_limit.cont_sec2 (z_Fsmooth hf)).comp_continuousOn hpair
    have he : ContinuousOn (deriv g) I := by
      have hne : ∀ θ ∈ I, deriv (fun ψ => lzF f θ ψ) (g θ) ≠ 0 := fun θ hθ =>
        ne_of_gt (lt_of_lt_of_le (by linarith : 0 < l / 2)
          (hb.2.2.2.1 θ (g θ) hθ (Set.Ioo_subset_Icc_self (hb.2.2.2.2.1 θ hθ).1)))
      exact (h1.neg.div h2 hne).congr (fun θ hθ => (hb.2.2.2.2.1 θ hθ).2.2.deriv)
    exact continuousOn_const.add ((Real.continuous_sin.continuousOn.pow 2).mul (he.pow 2)) |>.sqrt

theorem z_colatitude {c t p : ℝ} (hc : c < 1 / 2)
    (ht : t ∈ Set.Icc (Real.pi / 2 - c) (Real.pi / 2 + c)) :
    Real.arccos (zSphere t p 2) = t := by
  change Real.arccos (Real.cos t) = t
  exact Real.arccos_cos (by linarith [ht.1, Real.pi_gt_three]) (by linarith [ht.2, Real.pi_gt_three])

theorem z_graph_inj {g : ℝ → ℝ} {c : ℝ} (hc : c < 1 / 2) :
    Set.InjOn (zH g) (Set.Icc (Real.pi / 2 - c) (Real.pi / 2 + c)) := by
  intro s hs t ht eq
  have h := congrArg (fun x : Fin 3 → ℝ => Real.arccos (x 2)) eq
  exact (z_colatitude hc hs).symm.trans (h.trans (z_colatitude hc ht))

theorem z_ball_graph {f : (Fin 3 → ℝ) → ℝ} {l c η : ℝ} {g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hb : lzBox f l c η g)
    {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hz : f x = 0)
    (hd : (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) < η ^ 2) :
    x ∈ zH g '' Set.Ioo (Real.pi / 2 - c) (Real.pi / 2 + c) := by
  obtain ⟨θ, φ, hθ, hφ, rfl⟩ := hb.2.2.2.2.2.1 x hx hd
  have hθ' := Set.Ioo_subset_Icc_self hθ
  obtain ⟨hg, hgz, _⟩ := hb.2.2.2.2.1 θ hθ'
  have hs : StrictMonoOn (lzF f θ) (Set.Icc (Real.pi - c) (Real.pi + c)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · exact ((z_Fsmooth hf).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    · intro p hp
      exact (by linarith : 0 < l / 2).trans_le
        (hb.2.2.2.1 θ p hθ' (interior_subset hp))
  have eq := hs.injOn (Set.Ioo_subset_Icc_self hφ) (Set.Ioo_subset_Icc_self hg) (hz.trans hgz.symm)
  exact ⟨θ, hθ, by simp [zH, eq]⟩

theorem z_chord_defect {x y : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    c2gd x y - (c2gd x y)^3 / 24 ≤ dist (zE' x) (zE' y) := by
  rw [z_chord hx hy]
  have h := Real.sin_ge_sub_cube (div_nonneg (Real.arccos_nonneg (x ⬝ᵥ y)) (by norm_num : (0:ℝ) ≤ 2))
  change c2gd x y / 2 - (c2gd x y / 2)^3 / 6 ≤ Real.sin (c2gd x y / 2) at h
  nlinarith only [h]

theorem z_secants {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} (h : c2ArcSystem Z P κ r n γ len)
    (hZ : ∀ x ∈ Z, x ⬝ᵥ x = 1) {j : Fin n} {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (len j)) (ht : t ∈ Set.Icc 0 (len j))
    (hh : |s-t| ≤ min (len j / 2) r) :
    |s-t| - κ * |s-t|^2 - |s-t|^3 / 24 ≤ dist (zE' (γ j s)) (zE' (γ j t)) ∧
      dist (zE' (γ j s)) (zE' (γ j t)) ≤ |s-t| := by
  have hmid := hh.trans (min_le_left _ _)
  have heq : c2cd (len j) s t = |s-t| := min_eq_left (by linarith)
  have h0 := h.2.2.2.2.2.1 j s t hs.1 hs.2 ht.1 ht.2
  rw [heq] at h0
  have h1 := h0.2 (hh.trans (min_le_right _ _))
  have hu := hZ _ (h.2.2.2.1 j s hs.1 hs.2)
  have hv := hZ _ (h.2.2.2.1 j t ht.1 ht.2)
  have hc := z_chord_defect hu hv
  have hp : c2gd (γ j s) (γ j t) ^ 3 ≤ |s-t| ^ 3 := by
    gcongr
    · exact Real.arccos_nonneg _
    · exact h0.1
  exact ⟨by linarith only [hc, hp, h1], (z_chord_le hu hv).trans h0.1⟩

theorem z_abs_slope {F : ℝ → zE} {T : ℝ → ℝ} {a b x κ δ : ℝ}
    (hx : x ∈ Set.Ioo a b) (hδ : 0 < δ)
    (hT : ContinuousOn T (Set.Icc a b)) (hi : Set.InjOn T (Set.Icc a b))
    (hc : ∀ y ∈ Set.Icc a b, |T y - T x| ≤ δ →
      |T y - T x| - κ * |T y - T x|^2 - |T y - T x|^3 / 24 ≤ dist (F y) (F x) ∧
      dist (F y) (F x) ≤ |T y - T x|)
    {v : zE} (hv : HasDerivAt F v x) :
    Filter.Tendsto (fun y => |slope T x y|) (nhdsWithin x ({x}ᶜ : Set ℝ)) (nhds ‖v‖) := by
  let L := nhdsWithin x ({x}ᶜ : Set ℝ)
  have hx' := Set.Ioo_subset_Icc_self hx
  have hT' : ContinuousAt T x := (hT x hx').continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Icc_self)
  have hΔ : Filter.Tendsto (fun y => |T y - T x|) L (nhds 0) := by
    simpa using ((hT'.tendsto.mono_left (show L ≤ nhds x from nhdsWithin_le_nhds)).sub (tendsto_const_nhds (x := T x))).abs
  have hh : Filter.Eventually (fun y => y ∈ Set.Icc a b ∧ x ≠ y ∧ |T y - T x| < δ) L := by
    have hmem : Set.Icc a b ∈ L := nhdsWithin_le_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Icc_self)
    filter_upwards [hmem, @self_mem_nhdsWithin _ _ x ({x}ᶜ : Set ℝ), hΔ.eventually_lt_const hδ] with y hy hxy hd
    exact ⟨hy, Ne.symm hxy, hd⟩
  let R := fun y => dist (F y) (F x) / |T y - T x|
  have hlo : Filter.Tendsto (fun y => 1 - κ * |T y - T x| - |T y - T x|^2 / 24) L (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hΔ.const_mul κ) |>.sub ((hΔ.pow 2).div_const 24)
  have hR : Filter.Tendsto R L (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hh] with y ⟨hy, hxy, hd⟩
      have hn : 0 < |T y - T x| := abs_pos.mpr (sub_ne_zero.mpr (fun he => hxy (hi hy hx' he).symm))
      apply (le_div_iff₀ hn).mpr
      convert (hc y hy hd.le).1 using 1 <;> ring
    · filter_upwards [hh] with y ⟨hy, hxy, hd⟩
      have hn : 0 < |T y - T x| := abs_pos.mpr (sub_ne_zero.mpr (fun he => hxy (hi hy hx' he).symm))
      exact (div_le_iff₀ hn).mpr (by simpa using (hc y hy hd.le).2)
  have hF := hv.tendsto_slope.norm
  have hQ : Filter.Tendsto (fun y => dist (F y) (F x) / |y - x|) L (nhds ‖v‖) := by
    simpa [L, slope, norm_smul, norm_inv, Real.norm_eq_abs, dist_eq_norm, div_eq_mul_inv, mul_comm] using hF
  apply (show Filter.Tendsto (fun y => (dist (F y) (F x) / |y - x|) / R y) L (nhds ‖v‖) from by
    change Filter.Tendsto ((fun y => dist (F y) (F x) / |y - x|) / R) L (nhds ‖v‖)
    simpa only [div_one] using hQ.div hR one_ne_zero).congr'
  filter_upwards [hh, hR.eventually_ne (show (1:ℝ) ≠ 0 by norm_num)] with y ⟨hy, hxy, _⟩ hn
  have hs : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxy.symm)
  have ht : |T y - T x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (fun he => hxy (hi hy hx' he).symm))
  have hz : dist (F y) (F x) ≠ 0 := fun eq => hn (by simp [R, eq])
  simp only [R, slope_def_field, abs_div]
  field_simp

theorem z_signed_slope {T : ℝ → ℝ} {a b x D : ℝ} (hx : x ∈ Set.Ioo a b)
    (h : Filter.Tendsto (fun y => |slope T x y|) (nhdsWithin x ({x}ᶜ : Set ℝ)) (nhds D)) :
    (StrictMonoOn T (Set.Icc a b) → HasDerivAt T D x) ∧
      (StrictAntiOn T (Set.Icc a b) → HasDerivAt T (-D) x) := by
  have he : Filter.Eventually (fun y => y ∈ Set.Icc a b) (nhdsWithin x ({x}ᶜ : Set ℝ)) :=
    nhdsWithin_le_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Icc_self)
  constructor
  · intro hm
    apply hasDerivAt_iff_tendsto_slope.mpr (h.congr' ?_)
    filter_upwards [he] with y hy
    rw [abs_of_nonneg]
    rw [slope_def_field]
    rcases le_total y x with hle | hle
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm.monotoneOn hy (Set.Ioo_subset_Icc_self hx) hle))
        (sub_nonpos.mpr hle)
    · exact div_nonneg (sub_nonneg.mpr (hm.monotoneOn (Set.Ioo_subset_Icc_self hx) hy hle)) (sub_nonneg.mpr hle)
  · intro hm
    apply hasDerivAt_iff_tendsto_slope.mpr (h.neg.congr' ?_)
    filter_upwards [he] with y hy
    rw [abs_of_nonpos, neg_neg]
    rw [slope_def_field]
    rcases le_total y x with hle | hle
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm.antitoneOn hy (Set.Ioo_subset_Icc_self hx) hle))
        (sub_nonpos.mpr hle)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm.antitoneOn (Set.Ioo_subset_Icc_self hx) hy hle))
        (sub_nonneg.mpr hle)

noncomputable def zRot (L q t : ℝ) : ℝ := if t + q ≤ L then t + q else t + q - L

theorem z_rot_mem {L q t : ℝ} (hq : q ∈ Set.Icc 0 L) (ht : t ∈ Set.Icc 0 L) :
    zRot L q t ∈ Set.Icc 0 L := by
  unfold zRot
  split <;> constructor <;> linarith [hq.1, hq.2, ht.1, ht.2]

theorem z_rot_cd {L q s t : ℝ} (hs : s ∈ Set.Icc 0 L) (ht : t ∈ Set.Icc 0 L) :
    c2cd L (zRot L q s) (zRot L q t) = c2cd L s t := by
  unfold zRot
  split <;> rename_i h1 <;> split <;> rename_i h2
  · simp only [c2cd]; congr 1 <;> congr 1 <;> ring
  · have hab : |s - t| = t - s := by rw [abs_of_nonpos (by linarith)]; ring
    have hc : |s + q - (t + q - L)| = L - (t - s) := by
      rw [abs_of_nonneg (by linarith [hs.1, ht.2])]; ring
    rw [c2cd, c2cd, hab, hc, sub_sub_cancel, min_comm]
  · have hab : |s - t| = s - t := abs_of_nonneg (by linarith)
    have hc : |s + q - L - (t + q)| = L - (s - t) := by
      rw [abs_of_nonpos (by linarith [ht.1, hs.2])]; ring
    rw [c2cd, c2cd, hab, hc, sub_sub_cancel, min_comm]
  · simp only [c2cd]; congr 1 <;> congr 1 <;> ring

theorem z_rot_zero {L q : ℝ} (hq : q ∈ Set.Icc 0 L) : zRot L q 0 = q := by
  simp [zRot, hq.2]

theorem z_rot_cover {L q : ℝ} {F : ℝ → Fin 3 → ℝ} (hq : q ∈ Set.Icc 0 L)
    (hF : F L = F 0) {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    ∃ s ∈ Set.Icc 0 L, F (zRot L q s) = F t := by
  rcases le_or_gt q t with h | h
  · refine ⟨t-q, ⟨by linarith, by linarith [ht.2, hq.1]⟩, ?_⟩
    rw [zRot, sub_add_cancel, if_pos ht.2]
  · refine ⟨t+L-q, ⟨by linarith [ht.1, hq.2], by linarith⟩, ?_⟩
    rw [zRot, sub_add_cancel]
    rcases eq_or_lt_of_le ht.1 with he | he
    · subst t
      simpa using hF
    · rw [if_neg (by linarith), add_sub_cancel_right]

theorem z_rotate {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} (h : c2ArcSystem Z P κ r n γ len)
    {q : Fin n → ℝ} (hq : ∀ j, q j ∈ Set.Icc 0 (len j)) :
    c2ArcSystem Z P κ r n (fun j t => γ j (zRot (len j) (q j) t)) len := by
  obtain ⟨hl, hP, hcl, hz, hcov, hpair, hsep⟩ := h
  refine ⟨hl, hP, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change γ j (zRot (len j) (q j) (len j)) = γ j (zRot (len j) (q j) 0)
    rw [z_rot_zero (hq j), zRot]
    rcases eq_or_lt_of_le (hq j).1 with hj | hj
    · simp [← hj, hcl j]
    · rw [if_neg (by linarith), add_sub_cancel_left]
  · intro j t ht1 ht2
    have ht := z_rot_mem (hq j) ⟨ht1, ht2⟩
    exact hz j _ ht.1 ht.2
  · intro x hx
    obtain ⟨j, t, ht1, ht2, he⟩ := hcov x hx
    obtain ⟨s, hs, he'⟩ := z_rot_cover (hq j) (hcl j) ⟨ht1, ht2⟩
    exact ⟨j, s, hs.1, hs.2, he'.trans he⟩
  · intro j s t hs1 hs2 ht1 ht2
    have hs := z_rot_mem (hq j) ⟨hs1, hs2⟩
    have ht := z_rot_mem (hq j) ⟨ht1, ht2⟩
    simpa only [z_rot_cd (q := q j) ⟨hs1, hs2⟩ ⟨ht1, ht2⟩] using
      hpair j _ _ hs.1 hs.2 ht.1 ht.2
  · intro j k s t hs1 hs2 ht1 ht2 hd
    have hs := z_rot_mem (hq j) ⟨hs1, hs2⟩
    have ht := z_rot_mem (hq k) ⟨ht1, ht2⟩
    obtain ⟨rfl, hp⟩ := hsep j k _ _ hs.1 hs.2 ht.1 ht.2 hd
    exact ⟨rfl, by rwa [z_rot_cd ⟨hs1, hs2⟩ ⟨ht1, ht2⟩] at hp⟩

theorem z_rotate_integral {L q : ℝ} {F : ℝ → ℝ} (hq : q ∈ Set.Icc 0 L)
    (hf : ContinuousOn F (Set.Icc 0 L)) (he : F L = F 0) :
    (∫ t in (0:ℝ)..L, F (zRot L q t)) = ∫ t in (0:ℝ)..L, F t := by
  have hL : 0 ≤ L := hq.1.trans hq.2
  have hm : 0 ≤ L - q := sub_nonneg.mpr hq.2
  have hm' : L - q ≤ L := by linarith [hq.1]
  have h1 : Set.EqOn (fun t => F (zRot L q t)) (fun t => F (t + q)) (Set.uIcc 0 (L-q)) := by
    rw [Set.uIcc_of_le hm]
    intro t ht
    change F (zRot L q t) = F (t + q)
    rw [zRot, if_pos (by linarith [ht.2])]
  have h2 : Set.EqOn (fun t => F (zRot L q t)) (fun t => F (t + (q-L))) (Set.uIcc (L-q) L) := by
    rw [Set.uIcc_of_le hm']
    intro t ht
    change F (zRot L q t) = F (t + (q-L))
    unfold zRot
    rcases eq_or_lt_of_le ht.1 with eq | lt
    · obtain rfl : t = L-q := eq.symm
      rw [sub_add_cancel, if_pos le_rfl, show L-q+(q-L) = 0 by ring, he]
    · rw [if_neg (by linarith), show t+q-L = t+(q-L) by ring]
  have hi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → IntervalIntegrable F MeasureTheory.volume a b := by
    intro a b ha hab hb
    exact (hf.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hi1 := (hi q L hq.1 hq.2 le_rfl).comp_add_right q
  have hi2 := (hi 0 q le_rfl hq.1 hq.2).comp_add_right (q-L)
  simp only [sub_self] at hi1
  rw [show q - (q-L) = L by ring, show 0 - (q-L) = L-q by ring] at hi2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.congr (h1.symm.mono Set.uIoc_subset_uIcc)) (hi2.congr (h2.symm.mono Set.uIoc_subset_uIcc)),
    intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
  simp only [zero_add, sub_add_cancel]
  rw [show L-q+(q-L) = 0 by ring, show L+(q-L) = q by ring, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hi 0 q le_rfl hq.1 hq.2) (hi q L hq.1 hq.2 le_rfl)]

theorem z_one_loop {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} (h : c2ArcSystem Z P κ r n γ len)
    (hZ : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r)
    {H : ℝ → Fin 3 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn H (Set.Icc a b)) (hz : Set.MapsTo H (Set.Icc a b) Z) :
    ∃ j : Fin n, ∀ t ∈ Set.Icc a b, H t ∈ γ j '' Set.Icc 0 (len j) := by
  let S := fun k : Fin n => γ k '' Set.Icc 0 (len k)
  let G := H '' Set.Icc a b
  have hclosed : ∀ j, IsClosed (S j) := fun j =>
    (isCompact_Icc.image_of_continuousOn (z_econt.comp_continuousOn (z_arcs_cont h hZ j))).isClosed
  have hcov : ∀ x ∈ G, ∃ j, x ∈ S j := by
    rintro x ⟨θ, hθ, rfl⟩
    obtain ⟨j, s, hs, hs', he⟩ := h.2.2.2.2.1 _ (hz hθ)
    exact ⟨j, s, ⟨hs, hs'⟩, he⟩
  have haleft : H a ∈ G := ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  obtain ⟨j, hj⟩ := hcov (H a) haleft
  let U := ⋃ k : { k : Fin n // k ≠ j }, S k
  have hd : Disjoint (S j) U := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨s, hs, he⟩ hx
    obtain ⟨k, t, ht, eq⟩ := Set.mem_iUnion.mp hx
    exact k.2 (z_cyclic_inj h hZ hr ht hs (eq.trans he.symm)).1
  refine ⟨j, fun t ht => ?_⟩
  have hp := (isPreconnected_Icc.image H hc : IsPreconnected G)
  have hsub : G ⊆ S j ∪ U := by
    intro x hx
    obtain ⟨k, hk⟩ := hcov x hx
    by_cases he : k = j
    · exact Or.inl (he ▸ hk)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,he⟩,hk⟩)
  by_contra hn
  have hother : H t ∈ U := (hsub ⟨t, ht, rfl⟩).resolve_left hn
  obtain ⟨_, _, h1, h2⟩ := isPreconnected_closed_iff.mp hp (S j) U (hclosed j)
    (isClosed_iUnion_of_finite (fun (k : { k : Fin n // k ≠ j }) => hclosed k)) hsub ⟨H a, haleft, hj⟩ ⟨H t, ⟨t,ht,rfl⟩, hother⟩
  exact Set.disjoint_left.mp hd h1 h2

theorem z_off_graph {F H : ℝ → Fin 3 → ℝ} {Θ : (Fin 3 → ℝ) → ℝ} {a b L : ℝ}
    (hL : 0 < L) (hf : ContinuousOn F (Set.Icc 0 L)) (he : F L = F 0) (hΘ : Continuous Θ)
    (hh : ∀ x ∈ Set.Icc a b, Θ (H x) = x)
    (hi : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, F s = F t → s = t ∨ |s-t| = L) :
    ∃ t ∈ Set.Icc 0 L, F t ∉ H '' Set.Icc a b := by
  by_contra! hc
  let V := Θ ∘ F
  have hV : ContinuousOn V (Set.Icc 0 L) := hΘ.comp_continuousOn hf
  have hE : V L = V 0 := congrArg Θ he
  have hmid : L/2 ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
  have hzero : (0:ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have hleft : ContinuousOn V (Set.Icc 0 (L/2)) := hV.mono (Set.Icc_subset_Icc le_rfl hmid.2)
  have hright : ContinuousOn V (Set.Icc (L/2) L) := hV.mono (Set.Icc_subset_Icc hmid.1 le_rfl)
  have hv : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, V s = V t → F s = F t := by
    intro s hs t ht eq
    obtain ⟨x, hx, ex⟩ := hc s hs
    obtain ⟨y, hy, ey⟩ := hc t ht
    change Θ (F s) = Θ (F t) at eq
    rw [← ex, ← ey, hh x hx, hh y hy] at eq
    rw [← ex, ← ey, eq]
  have hneq : V 0 ≠ V (L/2) := by
    intro eq
    rcases hi 0 hzero _ hmid (hv 0 hzero _ hmid eq) with h | h
    · linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg hmid.1] at h
      linarith
  let y := (V 0 + V (L/2)) / 2
  have hh' : y ∈ V '' Set.Ioo 0 (L/2) ∧ y ∈ V '' Set.Ioo (L/2) L := by
    rcases lt_or_gt_of_ne hneq with h | h
    · exact ⟨intermediate_value_Ioo hmid.1 hleft ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩,
        intermediate_value_Ioo' hmid.2 hright ⟨by rw [hE]; dsimp [y]; linarith, by dsimp [y]; linarith⟩⟩
    · exact ⟨intermediate_value_Ioo' hmid.1 hleft ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩,
        intermediate_value_Ioo hmid.2 hright ⟨by dsimp [y]; linarith, by rw [hE]; dsimp [y]; linarith⟩⟩
  obtain ⟨⟨s, hs, es⟩, ⟨t, ht, et⟩⟩ := hh'
  have hs' : s ∈ Set.Icc 0 L := ⟨hs.1.le, hs.2.le.trans hmid.2⟩
  have ht' : t ∈ Set.Icc 0 L := ⟨hmid.1.trans ht.1.le, ht.2.le⟩
  have hst : s < t := hs.2.trans ht.1
  rcases hi s hs' t ht' (hv s hs' t ht' (es.trans et.symm)) with eq | eq
  · exact hst.ne eq
  · rw [abs_of_nonpos (sub_nonpos.mpr hst.le)] at eq
    linarith [hs.1, ht.2]

theorem z_lift_cont {F H : ℝ → Fin 3 → ℝ} {T : ℝ → ℝ} {a b L : ℝ}
    (hf : ContinuousOn F (Set.Icc 0 L)) (hh : ContinuousOn H (Set.Icc a b))
    (hT : Set.MapsTo T (Set.Icc a b) (Set.Ioo 0 L))
    (he : ∀ x ∈ Set.Icc a b, F (T x) = H x)
    (hi : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Ioo 0 L, F s = F t → s = t) :
    ContinuousOn T (Set.Icc a b) := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := Set.Icc 0 L ∩ {s | ε ≤ dist s (T x)}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hkc : IsClosed (F '' K) := (hk.image_of_continuousOn (hf.mono Set.inter_subset_left)).isClosed
  have hnot : H x ∉ F '' K := by
    rintro ⟨s, ⟨hs, hd⟩, hsx⟩
    change ε ≤ dist s (T x) at hd
    rw [hi s hs (T x) (hT hx) (hsx.trans (he x hx).symm), dist_self] at hd
    exact hε.not_ge hd
  have hu : (F '' K)ᶜ ∈ nhds (H x) := hkc.isOpen_compl.mem_nhds hnot
  filter_upwards [(hh x hx) hu, @self_mem_nhdsWithin _ _ x (Set.Icc a b)] with y hy hy'
  by_contra! hn
  exact hy ⟨T y, ⟨Set.Ioo_subset_Icc_self (hT hy'), hn⟩, he y hy'⟩

theorem z_unique_time {F : ℝ → Fin 3 → ℝ} {L : ℝ}
    (hi : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, F s = F t → s = t ∨ |s-t| = L)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 L) (ht : t ∈ Set.Ioo 0 L) (eq : F s = F t) : s = t := by
  rcases hi s hs t (Set.Ioo_subset_Icc_self ht) eq with eq' | eq'
  · exact eq'
  · exfalso
    have hlt : |s-t| < L := abs_lt.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    exact hlt.ne eq'

theorem z_supported_interval {W : ℝ → ℝ} {p q L : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ L) (hw : ContinuousOn W (Set.Icc 0 L))
    (hsupp : ∀ t ∈ Set.Icc 0 L, W t ≠ 0 → t ∈ Set.Ioo p q) :
    (∫ t in p..q, W t) = ∫ t in (0:ℝ)..L, W t := by
  have hi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → IntervalIntegrable W MeasureTheory.volume a b := by
    intro a b ha hab hb
    exact (hw.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hleft : (∫ t in (0:ℝ)..p, W t) = 0 := by
    calc
      _ = ∫ t in (0:ℝ)..p, (0:ℝ) := ?_
      _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hp] at ht
    by_contra hn
    exact (hsupp t ⟨ht.1, ht.2.trans (hpq.trans hq)⟩ hn).1.not_ge ht.2
  have hright : (∫ t in q..L, W t) = 0 := by
    calc
      _ = ∫ t in q..L, (0:ℝ) := ?_
      _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hq] at ht
    by_contra hn
    exact (hsupp t ⟨hp.trans (hpq.trans ht.1), ht.2⟩ hn).2.not_ge ht.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 q le_rfl (hp.trans hpq) hq)
    (hi q L (hp.trans hpq) hq le_rfl), ← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 p le_rfl hp (hpq.trans hq)) (hi p q hp hpq hq), hleft, hright, zero_add, add_zero]

theorem z_substitution {T V W : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hT : ContinuousOn T (Set.Icc a b))
    (hmap : Set.MapsTo T (Set.Icc a b) (Set.Ioo 0 L))
    (hV : ContinuousOn V (Set.Icc a b)) (hW : ContinuousOn W (Set.Icc 0 L))
    (hD : ∀ x ∈ Set.Ioo a b,
      (StrictMonoOn T (Set.Icc a b) → HasDerivAt T (V x) x) ∧
      (StrictAntiOn T (Set.Icc a b) → HasDerivAt T (-V x) x))
    (hi : Set.InjOn T (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc 0 L, W t ≠ 0 → t ∈ T '' Set.Ioo a b) :
    (∫ x in a..b, W (T x) * V x) = ∫ t in (0:ℝ)..L, W t := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hw : ContinuousOn W (T '' Set.uIcc a b) := hW.mono (by
    rw [Set.uIcc_of_le hab]
    rintro _ ⟨t, ht, rfl⟩
    exact Set.Ioo_subset_Icc_self (hmap ht))
  have hT' : ContinuousOn T (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have hV' : ContinuousOn V (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  rcases hT.strictMonoOn_of_injOn_Icc' hab hi with hm | hm
  · have hh := intervalIntegral.integral_comp_mul_deriv'' hT' (f' := V) (fun x hx =>
      ((hD x (by simpa [min_eq_left hab, max_eq_right hab] using hx)).1 hm).hasDerivWithinAt) hV' hw
    have hs := z_supported_interval (hmap ha).1.le (hm.monotoneOn ha hb hab) (hmap hb).2.le hW (by
      intro t ht hn
      obtain ⟨x, hx, rfl⟩ := hsupp t ht hn
      have hx' := Set.Ioo_subset_Icc_self hx
      exact ⟨hm ha hx' hx.1, hm hx' hb hx.2⟩)
    exact hh.trans hs
  · have hh := intervalIntegral.integral_comp_mul_deriv'' hT' (f' := fun x => -V x) (fun x hx =>
      ((hD x (by simpa [min_eq_left hab, max_eq_right hab] using hx)).2 hm).hasDerivWithinAt) hV'.neg hw
    have hs := z_supported_interval (hmap hb).1.le (hm.antitoneOn ha hb hab) (hmap ha).2.le hW (by
      intro t ht hn
      obtain ⟨x, hx, rfl⟩ := hsupp t ht hn
      have hx' := Set.Ioo_subset_Icc_self hx
      exact ⟨hm hx' hb hx.2, hm ha hx' hx.1⟩)
    simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at hh
    rw [intervalIntegral.integral_symm (a := T b) (b := T a)] at hh
    exact (neg_injective hh).trans hs

theorem z_loop_graph_integral {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r a b : ℝ} {H : ℝ → Fin 3 → ℝ} {V : ℝ → ℝ}
    (h : c2ArcSystem Z P κ r n γ len) (hZ : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r)
    (hab : a ≤ b) (hH : ContinuousOn H (Set.Icc a b)) (hV : ContinuousOn V (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, ∃ v, HasDerivAt (fun y => zE' (H y)) v x ∧ ‖v‖ = V x)
    {j : Fin n} (hcov : ∀ x ∈ Set.Icc a b, H x ∈ γ j '' Set.Icc 0 (len j))
    (hcut : γ j 0 ∉ H '' Set.Icc a b)
    {χ : (Fin 3 → ℝ) → ℝ} (hχ : Continuous χ)
    (hsupp : ∀ t ∈ Set.Icc 0 (len j), χ (γ j t) ≠ 0 → γ j t ∈ H '' Set.Ioo a b)
    (hinj : Set.InjOn H (Set.Icc a b)) :
    (∫ θ in a..b, χ (H θ) * V θ) = ∫ t in (0:ℝ)..len j, χ (γ j t) := by
  classical
  have hex : ∀ x, x ∈ Set.Icc a b → ∃ t ∈ Set.Ioo 0 (len j), γ j t = H x := by
    intro x hx
    obtain ⟨t, ht, he⟩ := hcov x hx
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he⟩
    · intro eq
      exact hcut ⟨x,hx,he.symm.trans (congrArg (γ j) eq.symm)⟩
    · intro eq
      exact hcut ⟨x,hx,he.symm.trans ((congrArg (γ j) eq).trans (h.2.2.1 j))⟩
  have hex' : ∀ x : ℝ, ∃ t : ℝ, x ∈ Set.Icc a b → t ∈ Set.Ioo 0 (len j) ∧ γ j t = H x := by
    intro x
    by_cases hx : x ∈ Set.Icc a b
    · obtain ⟨t,ht,he⟩ := hex x hx
      exact ⟨t,fun _ => ⟨ht,he⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose T hT using hex'
  have hmap : Set.MapsTo T (Set.Icc a b) (Set.Ioo 0 (len j)) := fun _ hx => (hT _ hx).1
  have he : ∀ x ∈ Set.Icc a b, γ j (T x) = H x := fun x hx => (hT x hx).2
  have hcont := z_econt.comp_continuousOn (z_arcs_cont h hZ j)
  have hi {s t : ℝ} (hs : s ∈ Set.Icc 0 (len j)) (ht : t ∈ Set.Ioo 0 (len j))
      (eq : γ j s = γ j t) : s = t :=
    z_unique_time (fun _ hu _ hv e => (z_cyclic_inj h hZ hr hu hv e).2) hs ht eq
  have htcont := z_lift_cont hcont hH hmap he (fun _ hs _ ht eq => hi hs ht eq)
  have hTi : Set.InjOn T (Set.Icc a b) := by
    intro x hx y hy eq
    exact hinj hx hy ((he x hx).symm.trans ((congrArg (γ j) eq).trans (he y hy)))
  have hw : ContinuousOn (fun t => χ (γ j t)) (Set.Icc 0 (len j)) := hχ.comp_continuousOn hcont
  have hD : ∀ x ∈ Set.Ioo a b,
      (StrictMonoOn T (Set.Icc a b) → HasDerivAt T (V x) x) ∧
      (StrictAntiOn T (Set.Icc a b) → HasDerivAt T (-V x) x) := by
    intro x hx
    obtain ⟨v, hv, hnorm⟩ := hderiv x hx
    have hx' := Set.Ioo_subset_Icc_self hx
    have hh := z_abs_slope (T := T) (κ := κ) (δ := min (len j / 2) r) hx
      (lt_min (by linarith [h.1 j]) hr) htcont hTi (fun y hy hclose => by
        simpa only [he y hy, he x hx'] using z_secants h hZ
          (Set.Ioo_subset_Icc_self (hmap hy)) (Set.Ioo_subset_Icc_self (hmap hx')) hclose) hv
    exact z_signed_slope hx (hnorm ▸ hh)
  have hs := z_substitution hab htcont hmap hV hw hD hTi (by
    intro t ht hn
    obtain ⟨x, hx, eq⟩ := hsupp t ht hn
    have hx' := Set.Ioo_subset_Icc_self hx
    exact ⟨x, hx, (hi ht (hmap hx') (eq.symm.trans (he x hx').symm)).symm⟩)
  rw [← hs]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  change χ (H x) * V x = χ (γ j (T x)) * V x
  rw [he x hx]

theorem z_sum_graph {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r a b : ℝ} {H : ℝ → Fin 3 → ℝ} {χ : (Fin 3 → ℝ) → ℝ}
    (h : c2ArcSystem Z P κ r n γ len) (hZ : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r)
    {j : Fin n} (hcov : ∀ x ∈ Set.Icc a b, H x ∈ γ j '' Set.Icc 0 (len j))
    (hsupp : ∀ x ∈ Z, χ x ≠ 0 → x ∈ H '' Set.Ioo a b) :
    prL n γ len χ = ∫ t in (0:ℝ)..len j, χ (γ j t) := by
  classical
  unfold prL
  apply Finset.sum_eq_single j
  · intro k _ hkj
    calc
      _ = ∫ t in (0:ℝ)..len k, (0:ℝ) := ?_
      _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (h.1 k).le] at ht
    by_contra hn
    obtain ⟨x, hx, ex⟩ := hsupp _ (h.2.2.2.1 k t ht.1 ht.2) hn
    obtain ⟨u, hu, eu⟩ := hcov x (Set.Ioo_subset_Icc_self hx)
    exact hkj (z_cyclic_inj h hZ hr ht hu (ex.symm.trans eu.symm)).1
  · simp

theorem z_main_graph {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r a b : ℝ} {H : ℝ → Fin 3 → ℝ} {V : ℝ → ℝ}
    (h : c2ArcSystem Z P κ r n γ len) (hZ : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r)
    (hab : a ≤ b) (hH : ContinuousOn H (Set.Icc a b)) (hV : ContinuousOn V (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, ∃ v, HasDerivAt (fun y => zE' (H y)) v x ∧ ‖v‖ = V x)
    (hz : Set.MapsTo H (Set.Icc a b) Z)
    {Θ : (Fin 3 → ℝ) → ℝ} (hΘ : Continuous Θ) (hΘH : ∀ x ∈ Set.Icc a b, Θ (H x) = x)
    {χ : (Fin 3 → ℝ) → ℝ} (hχ : Continuous χ)
    (hsupp : ∀ x ∈ Z, χ x ≠ 0 → x ∈ H '' Set.Ioo a b) :
    (∫ θ in a..b, χ (H θ) * V θ) = prL n γ len χ := by
  classical
  obtain ⟨j, hj⟩ := z_one_loop h hZ hr hab hH hz
  have hcont (k : Fin n) : ContinuousOn (γ k) (Set.Icc 0 (len k)) :=
    z_econt.comp_continuousOn (z_arcs_cont h hZ k)
  obtain ⟨q, hq, hoff⟩ := z_off_graph (h.1 j) (hcont j) (h.2.2.1 j) hΘ hΘH
    (fun _ hs _ ht eq => (z_cyclic_inj h hZ hr hs ht eq).2)
  let cut := fun k : Fin n => if k = j then q else 0
  have hcut : ∀ k, cut k ∈ Set.Icc 0 (len k) := by
    intro k
    by_cases hk : k = j
    · subst k; simpa [cut] using hq
    · simpa [cut, hk] using (h.1 k).le
  let γ' := fun k t => γ k (zRot (len k) (cut k) t)
  have h' : c2ArcSystem Z P κ r n γ' len := z_rotate h hcut
  have hcov : ∀ x ∈ Set.Icc a b, H x ∈ γ' j '' Set.Icc 0 (len j) := by
    intro x hx
    obtain ⟨t, ht, eq⟩ := hj x hx
    obtain ⟨s, hs, es⟩ := z_rot_cover (hcut j) (h.2.2.1 j) ht
    exact ⟨s, hs, es.trans eq⟩
  have h0 : γ' j 0 ∉ H '' Set.Icc a b := by
    change γ j (zRot (len j) (cut j) 0) ∉ _
    rwa [z_rot_zero (hcut j), show cut j = q by simp [cut]]
  have hi : Set.InjOn H (Set.Icc a b) := by
    intro x hx y hy eq
    exact (hΘH x hx).symm.trans ((congrArg Θ eq).trans (hΘH y hy))
  have hfinal := z_loop_graph_integral h' hZ hr hab hH hV hderiv hcov h0 hχ
    (fun t ht hn => hsupp _ (h'.2.2.2.1 j t ht.1 ht.2) hn) hi
  rw [z_sum_graph h hZ hr hj hsupp]
  exact hfinal.trans (z_rotate_integral (hcut j) (hχ.comp_continuousOn (hcont j)) (congrArg χ (h.2.2.1 j)))

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l c η : ℝ) (g : ℝ → ℝ) (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ),
    prHyp f A B l → 0 ≤ κ → 0 < r → c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
    lzBox f l c η g → η ≤ r / 8 →
    ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ → (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) → χ x = 0) →
    ∫ θ in (Real.pi / 2 - c)..(Real.pi / 2 + c), χ (SphereLib.Slepian.toSphere θ (g θ)) * Real.sqrt (1 + Real.sin θ ^ 2 * deriv g θ ^ 2) = prL n γ len χ := by
  intro f A B l c η g κ r n γ len hp _ hr ha hb _ χ hχ hs
  obtain ⟨hd, hc, hv⟩ := z_graph_regular hp.1 hp.2.1 hb
  have he : Real.pi / 2 - c ≤ Real.pi / 2 + c := by linarith [hb.1]
  exact z_main_graph (H := zH g) (V := zV g) ha (fun _ hx => hx.1) hr he hc hv
    (fun x hx => z_Hderiv (hd x (Set.Ioo_subset_Icc_self hx)))
    (fun x hx => ⟨z_unit x (g x), (hb.2.2.2.2.1 x hx).2.1⟩)
    (Θ := fun x => Real.arccos (x 2)) (Real.continuous_arccos.comp (continuous_apply 2))
    (fun _ hx => z_colatitude hb.2.1 hx) hχ
    (fun x hx hn => z_ball_graph hp.1 hp.2.1 hb hx.1 hx.2 (lt_of_not_ge (fun h => hn (hs x h))))


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc
