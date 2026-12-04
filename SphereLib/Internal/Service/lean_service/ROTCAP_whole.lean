import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.CapBlocks
import SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole
import SphereLib.Internal.Service.lean_service.GENVAR_whole
import SphereLib.Internal.Service.lean_service.TRACEFORM_whole

/-! leaf ROTCAP_whole of blueprint ROTCAP -/

namespace SphereLib.Internal.Service.lean_service.ROTCAP_whole

abbrev RcV := EuclideanSpace ℝ (Fin 3)

noncomputable def rcPoint (p : ℝ × ℝ) : RcV :=
  WithLp.toLp 2 ![Real.sin p.1 * Real.cos p.2, Real.sin p.1 * Real.sin p.2, Real.cos p.1]

noncomputable def rcDot (p q : ℝ × ℝ) : ℝ :=
  Real.sin p.1 * Real.sin q.1 * Real.cos (p.2 - q.2) + Real.cos p.1 * Real.cos q.1

lemma rcPoint_cont : Continuous rcPoint := by
  unfold rcPoint
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma rc_inner (p q : ℝ × ℝ) : inner ℝ (rcPoint p) (rcPoint q) = rcDot p q := by
  simp [PiLp.inner_apply, rcPoint, rcDot, Fin.sum_univ_three, Real.cos_sub, RCLike.inner_apply]
  ring

lemma rc_norm (p : ℝ × ℝ) : ‖rcPoint p‖ = 1 := by
  have h := rc_inner p p
  rw [real_inner_self_eq_norm_sq, rcDot, sub_self, Real.cos_zero, mul_one] at h
  nlinarith [Real.sin_sq_add_cos_sq p.1, norm_nonneg (rcPoint p)]

lemma rc_unit_angles (x : RcV) (hx : ‖x‖ = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ φ : ℝ, rcPoint (θ, φ) = x := by
  have hs := EuclideanSpace.real_norm_sq_eq x
  rw [hx, one_pow, Fin.sum_univ_three] at hs
  have hz : x 2 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
     by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  let θ := Real.arccos (x 2)
  let z : ℂ := ⟨x 0, x 1⟩
  have hcos : Real.cos θ = x 2 := Real.cos_arccos hz.1 hz.2
  have hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hn : ‖z‖ = Real.sin θ := by
    have h := Complex.sq_norm z
    change ‖z‖ ^ 2 = x 0 * x 0 + x 1 * x 1 at h
    have h' := Real.sin_sq_add_cos_sq θ
    rw [hcos] at h'
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)).mp
    nlinarith
  refine ⟨θ, hθ, z.arg, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa [rcPoint, ← hn, z] using Complex.norm_mul_cos_arg z
  · simpa [rcPoint, ← hn, z] using Complex.norm_mul_sin_arg z
  · simpa [rcPoint] using hcos

lemma rc_row (g : ℝ → ℝ) (hg : Continuous g) (θ φ : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∫ q, g (rcDot (θ, φ) q) * Real.sin q.1 ∂SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.sBox) =
      (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, g u := by
  let F := fun t : ℝ => ∫ q, g (rcDot (t, φ) q) * Real.sin q.1 ∂SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.sBox
  have hF : Continuous F := by
    have h0 (t : ℝ) : F t = ∫ a in (0 : ℝ)..Real.pi, ∫ b in (0 : ℝ)..(2 * Real.pi),
        g (rcDot (t, φ) (a,b)) * Real.sin a := by
      apply SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.s_box_eval
      apply SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.s_box_int
      unfold rcDot
      fun_prop
    rw [show F = _ from funext h0]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold rcDot
    fun_prop
  have hs : Set.EqOn F (fun _ => (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, g u) (Set.Ioo 0 Real.pi) := by
    intro t ht
    simpa only [F, rcDot, SphereLib.Internal.Service.lean_service.GENVAR_whole.myCosDist, add_comm] using
      SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.s_row g hg t φ ht
  have h := hs.closure hF continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at h
  exact h hθ

noncomputable def rcBox : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)

noncomputable def rcBase : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.restrict rcBox

noncomputable def rcDens (p : ℝ × ℝ) : ENNReal := ENNReal.ofReal (Real.sin p.1)

noncomputable def rcAng : MeasureTheory.Measure (ℝ × ℝ) := rcBase.withDensity rcDens

noncomputable def rcMu : MeasureTheory.Measure RcV := MeasureTheory.Measure.map rcPoint rcAng

lemma rc_base_eq : rcBase = SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.sBox := by
  rw [SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.s_box_restrict]
  apply MeasureTheory.Measure.restrict_congr_set
  exact MeasureTheory.Measure.set_prod_ae_eq MeasureTheory.Ioo_ae_eq_Ioc MeasureTheory.Ioo_ae_eq_Ioc

lemma rc_box_meas : MeasurableSet rcBox := measurableSet_Ioo.prod measurableSet_Ioo

lemma rc_sin_nonneg (p : ℝ × ℝ) (hp : p ∈ rcBox) : 0 ≤ Real.sin p.1 :=
  Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1.le hp.1.2.le

lemma rc_dens_meas : Measurable rcDens := by unfold rcDens; fun_prop

lemma rc_base_finite : MeasureTheory.IsFiniteMeasure rcBase := by
  have h := SphereLib.Slepian.Internal.VarianceAsCrossing.Proof.pg_volume_box
  refine ⟨?_⟩
  rw [rc_base_eq, SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.s_box_restrict,
    MeasureTheory.Measure.restrict_apply_univ]
  exact lt_top_iff_ne_top.mpr h

lemma rc_ang_finite : MeasureTheory.IsFiniteMeasure rcAng := by
  have := rc_base_finite
  apply MeasureTheory.isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    _ ≤ MeasureTheory.lintegral rcBase (fun _ => 1) :=
      MeasureTheory.lintegral_mono (fun p => ENNReal.ofReal_le_one.mpr (Real.sin_le_one p.1))
    _ < ⊤ := by simp

lemma rc_mu_finite : MeasureTheory.IsFiniteMeasure rcMu := by
  have := rc_ang_finite
  unfold rcMu
  infer_instance

lemma rc_ang_int (f : ℝ × ℝ → ℝ) :
    (∫ p, f p ∂rcAng) = ∫ p, f p * Real.sin p.1 ∂rcBase := by
  unfold rcAng
  rw [integral_withDensity_eq_integral_toReal_smul rc_dens_meas (Filter.Eventually.of_forall (fun p => ENNReal.ofReal_lt_top)) f]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem rc_box_meas] with p hp
  rw [rcDens, ENNReal.toReal_ofReal (rc_sin_nonneg p hp), smul_eq_mul, mul_comm]

lemma rc_projection (x : RcV) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ p, g (inner ℝ (rcPoint p) x) ∂rcAng) =
      (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, g (‖x‖ * u) := by
  have core (v : RcV) (hv : ‖v‖ = 1) (r : ℝ) :
      (∫ p, g (inner ℝ (rcPoint p) (r • v)) ∂rcAng) =
        (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, g (r * u) := by
    obtain ⟨θ, hθ, φ, rfl⟩ := rc_unit_angles v hv
    rw [rc_ang_int, rc_base_eq]
    refine Eq.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_)))
      (rc_row (fun u => g (r * u)) (by fun_prop) θ φ hθ)
    dsimp only
    rw [real_inner_smul_right, real_inner_comm (rcPoint (θ, φ)) (rcPoint p), rc_inner]
  by_cases hx : x = 0
  · have h := core (rcPoint (0,0)) (rc_norm _) 0
    rw [hx]
    exact (by simpa only [zero_smul, norm_zero] using h)
  · let v := ‖x‖⁻¹ • x
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hv : ‖v‖ = 1 := by
      simp [v, norm_smul, hn]
    have hh : ‖x‖ • v = x := by
      simp [v, smul_smul, hn]
    simpa only [hh] using core v hv ‖x‖

lemma rc_mu_invariant (R : RcV ≃ₗᵢ[ℝ] RcV) : rcMu.map R = rcMu := by
  have := rc_mu_finite
  have := rc_ang_finite
  have hR : Measurable (R : RcV → RcV) := R.continuous.measurable
  apply MeasureTheory.Measure.ext_of_charFun
  funext t
  simp only [MeasureTheory.charFun_apply]
  rw [MeasureTheory.integral_map hR.aemeasurable (by fun_prop), rcMu,
    MeasureTheory.integral_map rcPoint_cont.measurable.aemeasurable (by fun_prop),
    MeasureTheory.integral_map rcPoint_cont.measurable.aemeasurable (by fun_prop)]
  have hinner (p : ℝ × ℝ) : inner ℝ (R (rcPoint p)) t = inner ℝ (rcPoint p) (R.symm t) := by
    simpa using R.inner_map_map (rcPoint p) (R.symm t)
  simp_rw [hinner]
  have hi (x : RcV) : MeasureTheory.Integrable
      (fun p => Complex.exp ((inner ℝ (rcPoint p) x : ℂ) * Complex.I)) rcAng := by
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · exact Measurable.aestronglyMeasurable ((by unfold rcPoint; fun_prop) : Measurable _)
    · exact Filter.Eventually.of_forall (fun p => by rw [Complex.norm_exp_ofReal_mul_I])
  apply Complex.ext
  · change RCLike.re (∫ p, Complex.exp ((inner ℝ (rcPoint p) (R.symm t) : ℂ) * Complex.I) ∂rcAng) = RCLike.re (∫ p, Complex.exp ((inner ℝ (rcPoint p) t : ℂ) * Complex.I) ∂rcAng)
    rw [← integral_re (hi (R.symm t)), ← integral_re (hi t)]
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re]
    rw [rc_projection _ _ Real.continuous_cos, rc_projection _ _ Real.continuous_cos, R.symm.norm_map]
  · change RCLike.im (∫ p, Complex.exp ((inner ℝ (rcPoint p) (R.symm t) : ℂ) * Complex.I) ∂rcAng) = RCLike.im (∫ p, Complex.exp ((inner ℝ (rcPoint p) t : ℂ) * Complex.I) ∂rcAng)
    rw [← integral_im (hi (R.symm t)), ← integral_im (hi t)]
    simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im]
    rw [rc_projection _ _ Real.continuous_sin, rc_projection _ _ Real.continuous_sin, R.symm.norm_map]

noncomputable def rcBasePi (k : ℕ) : MeasureTheory.Measure (Fin k → ℝ × ℝ) :=
  MeasureTheory.Measure.pi (fun _ => rcBase)

noncomputable def rcAngPi (k : ℕ) : MeasureTheory.Measure (Fin k → ℝ × ℝ) :=
  MeasureTheory.Measure.pi (fun _ => rcAng)

noncomputable def rcMuPi (k : ℕ) : MeasureTheory.Measure (Fin k → RcV) :=
  MeasureTheory.Measure.pi (fun _ => rcMu)

lemma rc_base_pi_eq (k : ℕ) : rcBasePi k = MeasureTheory.volume.restrict
    (Set.pi Set.univ (fun _ : Fin k => rcBox)) := by
  unfold rcBasePi rcBase
  exact (MeasureTheory.Measure.restrict_pi_pi (fun _ : Fin k => MeasureTheory.volume) _).symm

lemma rc_ang_pi_eq (k : ℕ) : rcAngPi k = (rcBasePi k).withDensity
    (fun p => ∏ i : Fin k, rcDens (p i)) := by
  have := rc_base_finite
  have := rc_ang_finite
  unfold rcAngPi
  apply MeasureTheory.Measure.pi_eq
  intro s hs
  rw [MeasureTheory.withDensity_apply _ (MeasurableSet.univ_pi hs), rcBasePi,
    MeasureTheory.Measure.restrict_pi_pi]
  simp only [rcAng, MeasureTheory.withDensity_apply _ (hs _)]
  let f : ℝ × ℝ → ℝ := fun p => max 0 (Real.sin p.1)
  have hn (p : ℝ × ℝ) : 0 ≤ f p := le_max_left _ _
  have hD (p : ℝ × ℝ) : rcDens p = ENNReal.ofReal (f p) := by
    simp [rcDens, f, ENNReal.ofReal_max]
  have hf (i : Fin k) : MeasureTheory.Integrable f (rcBase.restrict (s i)) := by
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · exact Measurable.aestronglyMeasurable (by unfold f; fun_prop)
    · exact Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hn p)]
        exact max_le zero_le_one (Real.sin_le_one _)
  simp_rw [hD, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hf _) (Filter.Eventually.of_forall hn)]
  rw [← ENNReal.ofReal_prod_of_nonneg
    (fun i _ => MeasureTheory.integral_nonneg hn), ← MeasureTheory.integral_fintype_prod_eq_prod]
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (MeasureTheory.Integrable.fintype_prod hf)
    (Filter.Eventually.of_forall (fun p => Finset.prod_nonneg fun i _ => hn (p i)))]
  apply congrArg (MeasureTheory.lintegral _)
  funext p
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => hn (p i))).symm

lemma rc_ang_pi_int (k : ℕ) (F : (Fin k → ℝ × ℝ) → ℝ) :
    (∫ p, F p ∂rcAngPi k) = ∫ p, (∏ i : Fin k, Real.sin (p i).1) * F p ∂rcBasePi k := by
  rw [rc_ang_pi_eq, integral_withDensity_eq_integral_toReal_smul]
  · apply MeasureTheory.integral_congr_ae
    rw [rc_base_pi_eq]
    filter_upwards [MeasureTheory.ae_restrict_mem (MeasurableSet.univ_pi (fun _ => rc_box_meas))]
      with p hp
    have hpi (i : Fin k) : p i ∈ rcBox := hp i (Set.mem_univ i)
    simp only [ENNReal.toReal_prod, rcDens, ENNReal.toReal_ofReal (rc_sin_nonneg _ (hpi _)), smul_eq_mul]
  · exact Finset.measurable_prod _ (fun i _ => rc_dens_meas.comp (measurable_pi_apply i))
  · exact Filter.Eventually.of_forall fun p => ENNReal.prod_lt_top (fun i _ => ENNReal.ofReal_lt_top)

lemma rc_point_pi_map (k : ℕ) : (rcAngPi k).map (fun p i => rcPoint (p i)) = rcMuPi k := by
  have := rc_mu_finite
  have h (i : Fin k) : MeasureTheory.SigmaFinite (rcAng.map rcPoint) :=
    show MeasureTheory.SigmaFinite rcMu from inferInstance
  exact @MeasureTheory.Measure.pi_map_pi (Fin k) _ _ _ _ (fun _ => rcAng) _
    (fun _ => rcPoint) h (fun _ => rcPoint_cont.measurable.aemeasurable)

lemma rc_mu_pi_map (k : ℕ) (R : RcV ≃ₗᵢ[ℝ] RcV) :
    (rcMuPi k).map (fun p i => R (p i)) = rcMuPi k := by
  have := rc_mu_finite
  have h (i : Fin k) : MeasureTheory.SigmaFinite (rcMu.map R) := by
    rw [rc_mu_invariant]
    infer_instance
  haveI : ∀ i : Fin k, MeasureTheory.SigmaFinite (rcMu.map R) := h
  unfold rcMuPi
  rw [MeasureTheory.Measure.pi_map_pi (fun _ => R.continuous.measurable.aemeasurable)]
  simp only [rc_mu_invariant]

lemma rc_trace_algebra {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ j : ℕ, (A ^ j).trace.re = (B ^ j).trace.re) (n : ℕ) :
    ((A - A * A) ^ n).trace.re = ((B - B * B) ^ n).trace.re := by
  have expand (M : Matrix ι ι ℂ) : ((M - M * M) ^ n).trace.re =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (n.choose ij.1 : ℝ) * (-1 : ℝ) ^ ij.2 *
        (M ^ (ij.1 + 2 * ij.2)).trace.re := by
    have hc : Commute M (-(M * M)) := by
      change M * -(M * M) = -(M * M) * M
      simp only [mul_neg, neg_mul, mul_assoc]
    rw [sub_eq_add_neg, hc.add_pow', Matrix.trace_sum]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro ij _
    rw [show -(M * M) = (-1 : ℝ) • (M ^ 2) by simp [pow_two], smul_pow,
      mul_smul_comm, ← pow_mul, ← pow_add, Matrix.trace_smul, Matrix.trace_smul]
    change (n.choose ij.1 • ((-1 : ℝ) ^ ij.2 • (M ^ (ij.1 + 2 * ij.2)).trace)).re = _
    rw [show ∀ (m : ℕ) (z : ℂ), (m • z).re = (m : ℝ) * z.re by
      intro m z
      exact (map_nsmul Complex.reAddGroupHom m z).trans (nsmul_eq_mul m z.re)]
    rw [show ∀ (r : ℝ) (z : ℂ), (r • z).re = r * z.re from
      fun r z => RCLike.smul_re r z, mul_assoc]
  rw [expand, expand]
  simp only [h]

noncomputable def rcCap (t : ℝ) (c : RcV) : Set RcV :=
  {x | Real.cos t ≤ inner ℝ x c}

noncomputable def rcCycle (L k : ℕ) (t : ℝ) (c : RcV) (w : Fin k → RcV) : ℝ :=
  ∏ i : Fin k, (rcCap t c).indicator (fun _ => (1 : ℝ)) (w i) *
    SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfKz L (inner ℝ (w i) (w (finRotate k i)))

lemma rc_cap_meas (t : ℝ) (c : RcV) : MeasurableSet (rcCap t c) := by
  apply measurableSet_le <;> fun_prop

lemma rc_cycle_meas (L k : ℕ) (t : ℝ) (c : RcV) : Measurable (rcCycle L k t c) := by
  unfold rcCycle
  apply Finset.measurable_prod
  intro i _
  apply Measurable.mul
  · exact (measurable_const.indicator (rc_cap_meas t c)).comp (measurable_pi_apply i)
  · have hz : Continuous (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfKz L) := by
      unfold SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfKz
      fun_prop
    exact hz.measurable.comp (show Measurable (fun w : Fin k → RcV =>
      inner ℝ (w i) (w (finRotate k i))) by fun_prop)

lemma rc_cycle_invariant (L k : ℕ) (t : ℝ) (c : RcV) (R : RcV ≃ₗᵢ[ℝ] RcV) :
    (∫ w, rcCycle L k t (R c) w ∂rcMuPi k) = ∫ w, rcCycle L k t c w ∂rcMuPi k := by
  have hm : Measurable (fun (p : Fin k → RcV) i => R (p i)) :=
    Measurable.of_eval (fun i => R.continuous.measurable.comp (measurable_pi_apply i))
  calc
    _ = ∫ w, rcCycle L k t (R c) w ∂((rcMuPi k).map (fun p i => R (p i))) := by
      rw [rc_mu_pi_map]
    _ = _ := by
      rw [MeasureTheory.integral_map hm.aemeasurable (rc_cycle_meas L k t (R c)).aestronglyMeasurable]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with w
      unfold rcCycle
      apply Finset.prod_congr rfl
      intro i _
      simp only [R.inner_map_map, Set.indicator_apply, rcCap, Set.mem_ofPred_eq]

lemma rc_trace_cycle (L k : ℕ) (t : ℝ) (c : RcV) (hk : 1 ≤ k) :
    ((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L (rcPoint ⁻¹' rcCap t c) ^ k).trace).re =
      ∫ w, rcCycle L k t c w ∂rcMuPi k := by
  have hm : Measurable (fun (p : Fin k → ℝ × ℝ) i => rcPoint (p i)) :=
    Measurable.of_eval (fun i => rcPoint_cont.measurable.comp (measurable_pi_apply i))
  rw [← rc_point_pi_map k,
    MeasureTheory.integral_map hm.aemeasurable
      (rc_cycle_meas L k t c).aestronglyMeasurable, rc_ang_pi_int, rc_base_pi_eq]
  refine (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.main L k (rcPoint ⁻¹' rcCap t c)
    (rcPoint_cont.measurable (rc_cap_meas t c)) hk).trans ?_
  apply MeasureTheory.integral_congr_ae
  filter_upwards with w
  simp only [rcCycle, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (rcPoint ⁻¹' rcCap t c).indicator (fun _ => (1 : ℝ)) (w i) * Real.sin (w i).1 *
      SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfKz L (rcDot (w i) (w (finRotate k i))) = _
  rw [rc_inner]
  have he : (rcPoint ⁻¹' rcCap t c).indicator (fun _ => (1 : ℝ)) (w i) =
      (rcCap t c).indicator (fun _ => (1 : ℝ)) (rcPoint (w i)) := by
    by_cases h : rcPoint (w i) ∈ rcCap t c <;> simp [h]
  rw [he]
  ring

lemma rc_north_gram (L : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ Real.pi) :
    SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L (rcPoint ⁻¹' rcCap t (rcPoint (0, 0))) =
      SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L {p | p.1 ≤ t} := by
  ext a b
  unfold SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have he (φ : ℝ) : ((θ, φ) ∈ rcPoint ⁻¹' rcCap t (rcPoint (0,0))) ↔ θ ≤ t := by
    change (Real.cos t ≤ inner ℝ (rcPoint (θ, φ)) (rcPoint (0,0))) ↔ θ ≤ t
    rw [rc_inner]
    simp only [rcDot, Real.sin_zero, Real.cos_zero, mul_zero, zero_mul, mul_one, zero_add]
    constructor
    · intro h
      by_contra! hh
      exact (not_lt_of_ge h) (Real.strictAntiOn_cos ⟨ht, ht'⟩ hθ hh)
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 ht'
  apply intervalIntegral.integral_congr
  intro φ _
  unfold SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA
    SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi
  by_cases h : θ ≤ t
  · rw [Set.indicator_of_mem ((he φ).2 h), Set.indicator_of_mem (show (θ, φ) ∈ {p : ℝ × ℝ | p.1 ≤ t} from h)]
  · rw [Set.indicator_of_notMem (fun h' => h ((he φ).1 h')),
      Set.indicator_of_notMem (show (θ, φ) ∉ {p : ℝ × ℝ | p.1 ≤ t} from h)]

lemma rc_cap_transport (L k : ℕ) (t : ℝ) (c d : RcV)
    (hcd : ‖c‖ = ‖d‖) (hk : 1 ≤ k) :
    ((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L (rcPoint ⁻¹' rcCap t c) ^ k).trace).re =
    ((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L (rcPoint ⁻¹' rcCap t d) ^ k).trace).re := by
  let R := (Submodule.orthogonal (Submodule.span ℝ {c - d})).reflection
  have hR : R c = d := Submodule.reflection_sub hcd
  rw [rc_trace_cycle L k t c hk, rc_trace_cycle L k t d hk, ← hR]
  exact (rc_cycle_invariant L k t c R).symm

noncomputable def rcMoment (L n : ℕ) (Ω : Set (ℝ × ℝ)) : ℝ :=
  let G := SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L Ω
  ((G - G * G) ^ n).trace.re

lemma rc_moment_geom (L n : ℕ) (t : ℝ) (c : ℝ × ℝ) (ht : 0 ≤ t) (ht' : t ≤ Real.pi) :
    rcMoment L n (rcPoint ⁻¹' rcCap t (rcPoint c)) = rcMoment L n {p | p.1 ≤ t} := by
  unfold rcMoment
  rw [← rc_north_gram L t ht ht']
  apply rc_trace_algebra
  intro k
  cases k with
  | zero => simp only [pow_zero]
  | succ k => exact rc_cap_transport L (k + 1) t _ _ (by rw [rc_norm, rc_norm]) (by omega)

lemma rc_cap_preimage (Θ : ℝ) (c : ℝ × ℝ) :
    {p | Real.cos Θ ≤ rcDot p c} = rcPoint ⁻¹' rcCap Θ (rcPoint c) := by
  ext p
  change (Real.cos Θ ≤ rcDot p c) ↔ (Real.cos Θ ≤ inner ℝ (rcPoint p) (rcPoint c))
  rw [rc_inner]

theorem main : ∀ (L n : ℕ) (Θ θc φc : ℝ), 0 < Θ → Θ < Real.pi → 1 ≤ n →
  let cd : ℝ × ℝ → ℝ × ℝ → ℝ := fun p q =>
    Real.sin p.1 * Real.sin q.1 * Real.cos (p.2 - q.2) + Real.cos p.1 * Real.cos q.1
  let T : ℕ → ℕ → Set (ℝ × ℝ) → ℝ := fun L n Ω =>
    let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
    let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
      let l : ℕ := a.1
      let m : ℤ := (a.2 : ℤ) - (l : ℤ)
      (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
    let G : Matrix ι ι ℂ := fun a b =>
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
    ((G - G * G) ^ n).trace.re
  T L n {p | Real.cos Θ ≤ cd p (θc, φc)} = T L n {p | p.1 ≤ Θ} := by
  intro L n Θ θc φc hΘ hΘπ _
  have h : rcMoment L n {p | Real.cos Θ ≤ rcDot p (θc, φc)} =
      rcMoment L n {p | p.1 ≤ Θ} :=
    (congrArg (rcMoment L n) (rc_cap_preimage Θ (θc, φc))).trans
      (rc_moment_geom L n Θ (θc, φc) hΘ.le hΘπ.le)
  exact h


end SphereLib.Internal.Service.lean_service.ROTCAP_whole
