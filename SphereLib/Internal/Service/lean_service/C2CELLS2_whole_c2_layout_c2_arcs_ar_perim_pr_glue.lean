import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc
import SphereLib.Internal.Service.lean_service.C2CROSS2
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_glue of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_glue

noncomputable def glPrIntegrand (f χ : (Fin 3 → ℝ) → ℝ) (ε θ φ : ℝ) : ℝ :=
  deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
      (SphereLib.Slepian.toSphere θ φ) * χ (SphereLib.Slepian.toSphere θ φ) * Real.sin θ

theorem gl_cont_prSg {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f) := by
  have happ : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (fderiv ℝ f p.1) p.2) := hf.continuous_fderiv_apply (by norm_num)
  have hsum : Continuous (fun x : Fin 3 → ℝ =>
      ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) := by
    exact continuous_finsetSum Finset.univ (fun i hi =>
      (happ.comp (continuous_id.prodMk continuous_const)).pow 2)
  have hxx : Continuous (fun x : Fin 3 → ℝ => fderiv ℝ f x x) :=
    happ.comp (continuous_id.prodMk continuous_id)
  change Continuous (fun x : Fin 3 → ℝ => Real.sqrt
    ((∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) -
      (fderiv ℝ f x x) ^ 2))
  exact Real.continuous_sqrt.comp (hsum.sub (hxx.pow 2))

theorem gl_cont_integrand {f χ : (Fin 3 → ℝ) → ℝ} {ε : ℝ}
    (hf : ContDiff ℝ 2 f) (hχ : Continuous χ) :
    Continuous (fun p : ℝ × ℝ => glPrIntegrand f χ ε p.1 p.2) := by
  have hto : Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) := by
    unfold SphereLib.Slepian.toSphere
    fun_prop
  have hdf : Continuous (fderiv ℝ Real.smoothTransition) := by
    have hs : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
    exact hs.continuous_fderiv (by norm_num)
  have htrans : Continuous (deriv Real.smoothTransition) := by
    simpa only [fderiv_apply_one_eq_deriv] using
      hdf.clm_apply (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
  have hfcont : Continuous (fun p : ℝ × ℝ => f (SphereLib.Slepian.toSphere p.1 p.2)) :=
    (ContDiff.continuous hf).comp hto
  have harg : Continuous (fun p : ℝ × ℝ =>
      f (SphereLib.Slepian.toSphere p.1 p.2) / ε + 1 / 2) :=
    (hfcont.div_const ε).add_const (1 / 2)
  have hsg : Continuous (fun p : ℝ × ℝ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
        (SphereLib.Slepian.toSphere p.1 p.2)) :=
    (gl_cont_prSg hf).comp hto
  have hchi : Continuous (fun p : ℝ × ℝ => χ (SphereLib.Slepian.toSphere p.1 p.2)) :=
    hχ.comp hto
  dsimp [glPrIntegrand]
  exact ((((htrans.comp harg).div_const ε).mul hsg).mul hchi).mul
    (Real.continuous_sin.comp continuous_fst)

theorem gl_outer_integrable {f χ : (Fin 3 → ℝ) → ℝ} {ε : ℝ}
    (hf : ContDiff ℝ 2 f) (hχ : Continuous χ) :
    IntervalIntegrable
      (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), glPrIntegrand f χ ε θ φ)
      MeasureTheory.volume 0 Real.pi := by
  have hcont := gl_cont_integrand (ε := ε) hf hχ
  let R : Set (ℝ × ℝ) := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)
  have hRcompact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRect : MeasureTheory.IntegrableOn
      (Function.uncurry (fun θ φ => glPrIntegrand f χ ε θ φ))
      R (MeasureTheory.volume.prod MeasureTheory.volume) := by
    exact hcont.continuousOn.integrableOn_compact hRcompact
  have hsub : Set.uIoc 0 Real.pi ×ˢ Set.uIoc 0 (2 * Real.pi) ⊆ R := by
    rintro ⟨θ, φ⟩ ⟨hθ, hφ⟩
    have hθ' := Set.uIoc_subset_uIcc hθ
    have hφ' := Set.uIoc_subset_uIcc hφ
    rw [Set.uIcc_of_le (le_of_lt Real.pi_pos)] at hθ'
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hφ'
    exact ⟨hθ', hφ'⟩
  have hRect' := hRect.mono_set hsub
  have hprod : MeasureTheory.Integrable
      (Function.uncurry (fun θ φ => glPrIntegrand f χ ε θ φ))
      ((MeasureTheory.volume.restrict (Set.uIoc 0 Real.pi)).prod
        (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hRect'
  have hout := hprod.integral_prod_left
  apply intervalIntegrable_iff.mpr
  change MeasureTheory.Integrable
    (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), glPrIntegrand f χ ε θ φ)
    (MeasureTheory.volume.restrict (Set.uIoc 0 Real.pi))
  simpa only [intervalIntegral.integral_of_le
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Function.uncurry] using hout

theorem gl_inner_integrable {f χ : (Fin 3 → ℝ) → ℝ} {ε θ : ℝ}
    (hf : ContDiff ℝ 2 f) (hχ : Continuous χ) :
    IntervalIntegrable (fun φ : ℝ => glPrIntegrand f χ ε θ φ)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  have hcont := gl_cont_integrand (ε := ε) hf hχ
  have hmap : Continuous (fun φ : ℝ => (θ, φ)) := by fun_prop
  have hc' := hcont.comp hmap
  have hc : Continuous (fun φ : ℝ => glPrIntegrand f χ ε θ φ) := by
    convert hc' using 1
    ext φ
    rfl
  exact Continuous.intervalIntegrable (μ := MeasureTheory.volume) hc 0 (2 * Real.pi)

theorem gl_prI_repr (f χ : (Fin 3 → ℝ) → ℝ) (ε : ℝ) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        glPrIntegrand f χ ε θ φ := rfl

theorem gl_iterated_sum {ι : Type*} (t : Finset ι)
    (F : ι → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (hpoint : ∀ θ φ, G θ φ = ∑ i ∈ t, F i θ φ)
    (hinner : ∀ i ∈ t, ∀ θ : ℝ,
      IntervalIntegrable (fun φ => F i θ φ) MeasureTheory.volume 0 (2 * Real.pi))
    (houter : ∀ i ∈ t,
      IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), F i θ φ)
        MeasureTheory.volume 0 Real.pi) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G θ φ) =
      ∑ i ∈ t, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F i θ φ := by
  calc
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G θ φ) =
      ∫ θ in (0 : ℝ)..Real.pi, ∑ i ∈ t,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), F i θ φ := by
          apply intervalIntegral.integral_congr
          intro θ _
          calc
            (∫ φ in (0 : ℝ)..(2 * Real.pi), G θ φ) =
                ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ t, F i θ φ := by
                  apply intervalIntegral.integral_congr
                  intro φ _
                  exact hpoint θ φ
            _ = ∑ i ∈ t, ∫ φ in (0 : ℝ)..(2 * Real.pi), F i θ φ :=
                  intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
                    (a := 0) (b := 2 * Real.pi) (fun i hi => hinner i hi θ)
    _ = ∑ i ∈ t, ∫ θ in (0 : ℝ)..Real.pi,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), F i θ φ :=
          intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
            (a := 0) (b := Real.pi) houter

theorem gl_prI_sum {ι : Type*} (t : Finset ι) {f : (Fin 3 → ℝ) → ℝ} {ε : ℝ}
    (hf : ContDiff ℝ 2 f) (χ : ι → (Fin 3 → ℝ) → ℝ)
    (hχ : ∀ i ∈ t, Continuous (χ i)) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f
        (fun x => ∑ i ∈ t, χ i x) ε =
      ∑ i ∈ t, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (χ i) ε := by
  classical
  have hpoint (θ φ : ℝ) :
      glPrIntegrand f (fun x => ∑ i ∈ t, χ i x) ε θ φ =
        ∑ i ∈ t, glPrIntegrand f (χ i) ε θ φ := by
    unfold glPrIntegrand
    simp only [Finset.mul_sum, Finset.sum_mul]
  have hinner : ∀ i ∈ t, ∀ θ : ℝ,
      IntervalIntegrable (fun φ : ℝ => glPrIntegrand f (χ i) ε θ φ)
        MeasureTheory.volume 0 (2 * Real.pi) := by
    intro i hi θ
    exact gl_inner_integrable (ε := ε) (θ := θ) hf (hχ i hi)
  have houter : ∀ i ∈ t,
      IntervalIntegrable (fun θ : ℝ =>
        ∫ φ in (0 : ℝ)..(2 * Real.pi), glPrIntegrand f (χ i) ε θ φ)
        MeasureTheory.volume 0 Real.pi := by
    intro i hi
    exact gl_outer_integrable (ε := ε) hf (hχ i hi)
  rw [gl_prI_repr]
  exact gl_iterated_sum t (fun i θ φ => glPrIntegrand f (χ i) ε θ φ)
    (fun θ φ => glPrIntegrand f (fun x => ∑ i ∈ t, χ i x) ε θ φ)
    hpoint hinner houter

theorem gl_eSphere_of_unit (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x ∈
      Metric.sphere (0 : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE) 1 := by
  have hn : ‖SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x‖ = 1 := by
    have hs := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_sq x
    nlinarith [norm_nonneg (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x)]
  rw [Metric.mem_sphere]
  simpa [dist_eq_norm] using hn

theorem gl_unit_of_eSphere
    (y : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE)
    (hy : y ∈ Metric.sphere (0 : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE) 1) :
    (WithLp.ofLp y) ⬝ᵥ (WithLp.ofLp y) = 1 := by
  have hn : ‖y‖ = 1 := by
    have hs : dist y (0 : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE) = 1 := Metric.mem_sphere.mp hy
    simpa [dist_eq_norm] using hs
  have hs := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_sq (WithLp.ofLp y)
  have hm : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' (WithLp.ofLp y) = y := by
    simp [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE']
  rw [hm, hn] at hs
  nlinarith

theorem gl_partition {Q : ((Fin 3 → ℝ) → ℝ) → Prop}
    (hlocal : ∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → ∃ η : ℝ, 0 < η ∧
      ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ →
        (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0) → Q χ) :
    ∃ n : ℕ, ∃ χ : Fin n → (Fin 3 → ℝ) → ℝ, ∃ c : Fin n → (Fin 3 → ℝ),
      ∃ η : Fin n → ℝ,
        (∀ i, c i ⬝ᵥ c i = 1 ∧ 0 < η i) ∧
        (∀ i, Continuous (χ i)) ∧
        (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∑ i, χ i x = 1) ∧
        (∀ i x, η i ^ 2 ≤ (x - c i) ⬝ᵥ (x - c i) → χ i x = 0) ∧
        (∀ i ψ, Continuous ψ →
          (∀ x : Fin 3 → ℝ, η i ^ 2 ≤ (x - c i) ⬝ᵥ (x - c i) → ψ x = 0) → Q ψ) := by
  classical
  let E := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE
  let S : Set E := Metric.sphere (0 : E) 1
  have hS : IsCompact S := by
    dsimp [S, E]
    exact isCompact_sphere _ _
  let eta : S → ℝ := fun y => Classical.choose
    (hlocal (WithLp.ofLp (y : E)) (gl_unit_of_eSphere y.1 y.2))
  have heta (y : S) : 0 < eta y :=
    (Classical.choose_spec (hlocal (WithLp.ofLp (y : E)) (gl_unit_of_eSphere y.1 y.2))).1
  let U : S → Set E := fun y => Metric.ball (y : E) (eta y / 2)
  have hcover : S ⊆ ⋃ y : S, U y := by
    intro y hy
    let q : S := ⟨y, hy⟩
    apply Set.mem_iUnion.mpr
    refine ⟨q, ?_⟩
    change dist y y < eta q / 2
    simpa [dist_self] using (half_pos (heta q))
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  let n : ℕ := Fintype.card (↥t)
  have htnon : t.Nonempty := by
    let q : Fin 3 → ℝ := ![1, 0, 0]
    have hq : q ⬝ᵥ q = 1 := by norm_num [q, dotProduct, Fin.sum_univ_three]
    rcases Set.mem_iUnion₂.mp (ht (gl_eSphere_of_unit q hq)) with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  rcases htnon with ⟨a, ha⟩
  letI : Nonempty (↥t) := ⟨⟨a, ha⟩⟩
  have hn : 0 < n := by
    dsimp [n]
    exact Nat.succ_le_iff.mp Fintype.card_pos
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e : Fin n ≃ ↥t := (Fintype.equivFin (↥t)).symm
  let y : Fin n → S := fun i => (e i).val
  let V : Fin n → Set E := fun i => Metric.ball (y i) (eta (y i) / 2)
  have hVopen : ∀ i, IsOpen (V i) := fun _ => Metric.isOpen_ball
  have hVcover : S ⊆ ⋃ i : Fin n, V i := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (ht hx) with ⟨a, ha, hax⟩
    let i : Fin n := e.symm ⟨a, ha⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    simpa [U, V, y, i] using hax
  obtain ⟨p, hsub, hsum, _, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hVopen hS hVcover
  let c : Fin n → (Fin 3 → ℝ) := fun i => WithLp.ofLp (y i : E)
  let radius : Fin n → ℝ := fun i => eta (y i)
  let χ : Fin n → (Fin 3 → ℝ) → ℝ := fun i x => p i
    (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x)
  have hmap : Continuous (fun x : Fin 3 → ℝ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x) := by
    unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE'
    exact PiLp.continuous_toLp (2 : ENNReal) (fun _ : Fin 3 => ℝ)
  have hc i : c i ⬝ᵥ c i = 1 := gl_unit_of_eSphere (y i) (y i).property
  have hη i : 0 < radius i := heta (y i)
  have hχ i : Continuous (χ i) := (p i).continuous.comp hmap
  have hsum' (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) : ∑ i, χ i x = 1 := by
    have h := hsum (gl_eSphere_of_unit x hx)
    simpa [χ, Finset.sum_apply] using h
  have hzero (i : Fin n) (x : Fin 3 → ℝ)
      (hd : radius i ^ 2 ≤ (x - c i) ⬝ᵥ (x - c i)) : χ i x = 0 := by
    have hcy : WithLp.toLp 2 (c i) = (y i : E) := by
      change WithLp.toLp 2 (WithLp.ofLp (y i : E)) = (y i : E)
      exact WithLp.toLp_ofLp 2 (y i : E)
    have hm : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' (x - c i) =
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x - y i := by
      change WithLp.toLp 2 (x - c i) = WithLp.toLp 2 x - y i
      calc
        _ = WithLp.toLp 2 x - WithLp.toLp 2 (c i) := by simp [WithLp.toLp_sub]
        _ = _ := by rw [hcy]
    have hdist : dist (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x) (y i) ^ 2 =
        (x - c i) ⬝ᵥ (x - c i) := by
      calc
        _ = ‖SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x - y i‖ ^ 2 := by rw [dist_eq_norm]
        _ = ‖SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' (x - c i)‖ ^ 2 := by rw [← hm]
        _ = _ := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_sq (x - c i)
    have hrad : radius i ≤ dist
        (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x) (y i) :=
      (sq_le_sq₀ (le_of_lt (hη i)) (dist_nonneg)).mp (by rw [hdist]; exact hd)
    have hnot : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x ∉ V i := by
      change ¬ dist _ _ < radius i / 2
      exact not_lt.mpr (by linarith [hη i])
    have hpzero : p i (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x) = 0 := by
      by_contra hne
      have hts : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE' x ∈ tsupport (p i) := by
        exact subset_tsupport (p i) hne
      exact hnot (hsub i hts)
    exact hpzero
  have hQ i : ∀ ψ, Continuous ψ →
      (∀ x : Fin 3 → ℝ, radius i ^ 2 ≤ (x - c i) ⬝ᵥ (x - c i) → ψ x = 0) → Q ψ := by
    intro ψ hψ hvan
    exact (Classical.choose_spec
      (hlocal (c i) (hc i))).2 ψ hψ hvan
  exact ⟨n, χ, c, radius, fun i => ⟨hc i, hη i⟩, hχ, hsum', hzero, hQ⟩

theorem gl_prI_congr {f χ ψ : (Fin 3 → ℝ) → ℝ} {ε : ℝ}
    (hEq : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → χ x = ψ x) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε =
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f ψ ε := by
  unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI
  apply intervalIntegral.integral_congr
  intro θ _
  apply intervalIntegral.integral_congr
  intro φ _
  change (deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
        (SphereLib.Slepian.toSphere θ φ) * χ (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) =
    (deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
        (SphereLib.Slepian.toSphere θ φ) * ψ (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
  rw [hEq _ (SphereLib.Internal.Service.lean_service.C2CROSS2.toSphere_norm θ φ)]

theorem gl_prL_congr {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len)
    (χ ψ : (Fin 3 → ℝ) → ℝ)
    (hEq : ∀ x : Fin 3 → ℝ, x ∈ Z → χ x = ψ x) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len χ =
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len ψ := by
  unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL
  apply Finset.sum_congr rfl
  intro j hj
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (hArc.1 j).le] at ht
  exact hEq (γ j t) (hArc.2.2.2.1 j t ht.1 ht.2)

theorem gl_prL_sum {ι : Type*} [Fintype ι] {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len)
    (hZ : ∀ x ∈ Z, x ⬝ᵥ x = 1)
    (χ : ι → (Fin 3 → ℝ) → ℝ) (hχ : ∀ i, Continuous (χ i)) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len
        (fun x => ∑ i, χ i x) =
      ∑ i, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len (χ i) := by
  classical
  unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL
  calc
    _ = ∑ j, ∑ i, ∫ t in (0 : ℝ)..len j, χ i (γ j t) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_finsetSum]
      intro i hi
      have hc : ContinuousOn (γ j) (Set.Icc 0 (len j)) :=
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_econt.comp_continuousOn
          (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_arcs_cont
            hArc hZ j)
      exact ((hχ i).comp_continuousOn hc).intervalIntegrable_of_Icc (hArc.1 j).le
    _ = ∑ i, ∑ j, ∫ t in (0 : ℝ)..len j, χ i (γ j t) := Finset.sum_comm

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∀ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ → 0 < r →
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
      (∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → ∃ η : ℝ, 0 < η ∧ ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ →
        (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0) →
        Filter.Tendsto (fun ε : ℝ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len χ))) →
      Filter.Tendsto (fun ε : ℝ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (fun _ => 1) ε)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len (fun _ => 1))) := by
  classical
  intro f A B l hf hl hbounds hregular κ r n γ len hκ hr hArc hlocal
  let Q : ((Fin 3 → ℝ) → ℝ) → Prop := fun ψ =>
    Filter.Tendsto
      (fun ε : ℝ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f ψ ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len ψ))
  have hweak : ∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → ∃ η : ℝ, 0 < η ∧
      ∀ ψ : (Fin 3 → ℝ) → ℝ, Continuous ψ →
        (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → ψ x = 0) → Q ψ := by
    intro z hz
    exact hlocal z hz
  obtain ⟨N, ψ, c, eta, hcη, hcont, hsum, hzero, hq⟩ :=
    gl_partition (Q := Q) hweak
  have hlim (i : Fin N) :
      Filter.Tendsto
        (fun ε : ℝ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (ψ i) ε)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len (ψ i))) :=
    hq i (ψ i) (hcont i) (hzero i)
  have hfinite : ∀ t : Finset (Fin N),
      Filter.Tendsto
        (fun ε : ℝ => ∑ i ∈ t,
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (ψ i) ε)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i ∈ t,
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len (ψ i))) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds :
        Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    | @insert i t hi ih =>
        simpa [Finset.sum_insert hi] using hlim i |>.add ih
  have hIsum (ε : ℝ) :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f
          (fun x => ∑ i, ψ i x) ε =
        ∑ i, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (ψ i) ε := by
    simpa using (gl_prI_sum (Finset.univ : Finset (Fin N)) hf ψ (fun i _ => hcont i))
  have hIconst (ε : ℝ) :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (fun _ => 1) ε =
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f
          (fun x => ∑ i, ψ i x) ε := by
    apply gl_prI_congr
    intro x hx
    exact (hsum x hx).symm
  have hZ (x : Fin 3 → ℝ) (hx : x ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}) : x ⬝ᵥ x = 1 := hx.1
  have hLconst :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len (fun _ => 1) =
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len
          (fun x => ∑ i, ψ i x) := by
    apply gl_prL_congr hArc (fun _ => 1) (fun x => ∑ i, ψ i x)
    intro x hx
    exact (hsum x (hZ x hx)).symm
  have hLsum :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len
          (fun x => ∑ i, ψ i x) =
        ∑ i, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len (ψ i) :=
    gl_prL_sum hArc hZ ψ hcont
  have hprI (ε : ℝ) :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (fun _ => 1) ε =
        ∑ i, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (ψ i) ε :=
    (hIconst ε).trans (hIsum ε)
  have hprL :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len (fun _ => 1) =
        ∑ i, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len (ψ i) :=
    hLconst.trans hLsum
  have hsumlim := hfinite Finset.univ
  have hfun :
      (fun ε : ℝ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (fun _ => 1) ε) =
        (fun ε : ℝ => ∑ i, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f (ψ i) ε) := by
    funext ε
    exact hprI ε
  rw [hfun, hprL]
  simpa using hsumlim


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_glue
