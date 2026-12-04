import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.CapBlocks
import SphereLib.Internal.Service.lean_service.PATCHGRAM_whole
import SphereLib.Internal.Service.lean_service.GENVAR_whole
import SphereLib.Internal.Service.lean_service.MOMID_whole

/-! leaf SEPCOUPLE_whole of blueprint SEPCOUPLE -/

namespace SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole

abbrev SPoint := ℝ × ℝ
abbrev SIndex (L : ℕ) := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
noncomputable abbrev sBox := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox
noncomputable abbrev sBox4 := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4
noncomputable abbrev sG := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG
noncomputable abbrev sA := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA
noncomputable abbrev sChi := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi
noncomputable abbrev sDot := SphereLib.Internal.Service.lean_service.GENVAR_whole.myCosDist
noncomputable abbrev sK := SphereLib.Internal.Service.lean_service.GENVAR_whole.myK

theorem s_expand {ι : Type} [Fintype ι] (u v : ι → ℂ) (a b c d : ℝ) :
    (∑ i, ∑ j, ((a : ℂ) * u i * star (u j) * (c : ℂ)) *
      ((b : ℂ) * v j * star (v i) * (d : ℂ))) =
      ((a * b * ‖∑ i, u i * star (v i)‖ ^ 2 * c * d : ℝ) : ℂ) := by
  let k : ℂ := ∑ i, u i * star (v i)
  have hk : star k = ∑ j, v j * star (u j) := by
    simp only [k, star_sum, star_mul, star_star]
  have hn : ((‖k‖ ^ 2 : ℝ) : ℂ) = k * star k := by
    rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
  change _ = ((a * b * ‖k‖ ^ 2 * c * d : ℝ) : ℂ)
  simp only [Complex.ofReal_mul]
  rw [hn, hk]
  have hk2 : k * (∑ j, v j * star (u j)) =
      ∑ i, ∑ j, (u i * star (v i)) * (v j * star (u j)) :=
    Finset.sum_mul_sum _ _ _ _
  rw [mul_assoc (↑a * ↑b : ℂ), hk2]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

noncomputable def sF (L : ℕ) (A B : Set SPoint) (w : SPoint × SPoint) : ℝ :=
  sChi A w.1.1 w.1.2 * sChi B w.2.1 w.2.2 *
    ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgK L w.1.1 w.1.2 w.2.1 w.2.2‖ ^ 2 *
      Real.sin w.1.1 * Real.sin w.2.1

theorem s_trace (L : ℕ) (A B : Set SPoint) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((sG L A * sG L B).trace).re = ∫ w, sF L A B w ∂sBox4 := by
  haveI := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox_sfinite
  let F (i j : SIndex L) (w : SPoint × SPoint) :=
    sA L A i j w.1.1 w.1.2 * sA L B j i w.2.1 w.2.2
  have hI (i j : SIndex L) : MeasureTheory.Integrable (F i j) sBox4 :=
    (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L A hA i j).mul_prod
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L B hB j i)
  have hG (Ω : Set SPoint) (hΩ : MeasurableSet Ω) (i j : SIndex L) :
      sG L Ω i j = ∫ p : SPoint, sA L Ω i j p.1 p.2 ∂sBox :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L Ω hΩ i j)
  have hh (i j : SIndex L) : (∫ w, F i j w ∂sBox4) = sG L A i j * sG L B j i := by
    rw [hG A hA, hG B hB]
    exact MeasureTheory.integral_prod_mul (μ := sBox) (ν := sBox)
      (fun p => sA L A i j p.1 p.2) (fun q => sA L B j i q.1 q.2)
  have hex (w : SPoint × SPoint) : (∑ i, ∑ j, F i j w) = (sF L A B w : ℂ) :=
    s_expand (fun i => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i w.1.1 w.1.2)
      (fun i => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i w.2.1 w.2.2) _ _ _ _
  have htrace : (sG L A * sG L B).trace = (∫ w, (sF L A B w : ℂ) ∂sBox4) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← hh]
    simp_rw [← hex]
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ =>
      MeasureTheory.integrable_finsetSum Finset.univ (fun j _ => hI i j))]
    exact Finset.sum_congr rfl (fun i _ =>
      (MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hI i j)).symm)
  rw [htrace, integral_complex_ofReal, Complex.ofReal_re]

theorem s_F_integrable (L : ℕ) (A B : Set SPoint) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasureTheory.Integrable (sF L A B) sBox4 := by
  let F (i j : SIndex L) (w : SPoint × SPoint) :=
    sA L A i j w.1.1 w.1.2 * sA L B j i w.2.1 w.2.2
  have hI (i j : SIndex L) : MeasureTheory.Integrable (F i j) sBox4 :=
    (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L A hA i j).mul_prod
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L B hB j i)
  have hsum : MeasureTheory.Integrable (fun w => ∑ i, ∑ j, F i j w) sBox4 :=
    MeasureTheory.integrable_finsetSum _ (fun i _ =>
      MeasureTheory.integrable_finsetSum _ (fun j _ => hI i j))
  refine hsum.re.congr (Filter.Eventually.of_forall (fun w => ?_))
  have hex : (∑ i, ∑ j, F i j w) = (sF L A B w : ℂ) :=
    s_expand (fun i => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i w.1.1 w.1.2)
      (fun i => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i w.2.1 w.2.2) _ _ _ _
  exact congrArg Complex.re hex

noncomputable abbrev sAng : Set SPoint := Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)
noncomputable abbrev sClosed : Set SPoint := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)

theorem s_box_restrict : sBox = MeasureTheory.volume.restrict sAng := by
  change (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
    (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) = _
  rw [MeasureTheory.Measure.prod_restrict]
  rfl

theorem s_box4_restrict : sBox4 = MeasureTheory.volume.restrict (sAng ×ˢ sAng) := by
  change sBox.prod sBox = _
  rw [s_box_restrict, MeasureTheory.Measure.prod_restrict]
  rfl

theorem s_closed_sub : sAng ⊆ sClosed := by
  intro x hx
  exact ⟨⟨hx.1.1.le, hx.1.2⟩, ⟨hx.2.1.le, hx.2.2⟩⟩

theorem s_box_int (f : SPoint → ℝ) (hf : Continuous f) :
    MeasureTheory.Integrable f sBox := by
  rw [s_box_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    s_closed_sub

theorem s_box4_int (f : SPoint × SPoint → ℝ) (hf : Continuous f) :
    MeasureTheory.Integrable f sBox4 := by
  rw [s_box4_restrict]
  have hc : IsCompact sClosed := isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact (hc.prod hc)).mono_set
    (fun _ h => ⟨s_closed_sub h.1, s_closed_sub h.2⟩)

theorem s_box_eval (f : SPoint → ℝ) (hf : MeasureTheory.Integrable f sBox) :
    (∫ p, f p ∂sBox) = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (θ, φ) := by
  have := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq
    (fun θ φ => (f (θ, φ) : ℂ)) hf.ofReal
  simpa only [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2,
    intervalIntegral.integral_ofReal, integral_complex_ofReal, Complex.ofReal_inj] using this.symm

noncomputable abbrev sT2 := SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot

theorem s_cos_mem (θ : ℝ) : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

theorem s_cos_interior {θ : ℝ} (h : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨h.1.le, h.2.le⟩
  exact ⟨by simpa using Real.strictAntiOn_cos hθ ⟨Real.pi_pos.le, le_rfl⟩ h.2,
    by simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hθ h.1⟩

theorem s_rho_cos {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho (Real.cos θ) = Real.sin θ := by
  rw [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho,
    show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by nlinarith [Real.sin_sq_add_cos_sq θ],
    Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)]

theorem s_t2_cont (x : ℝ) : Continuous (fun p : SPoint => sT2 x p.1 p.2) := by
  unfold sT2 SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
  fun_prop

theorem s_dot_cont : Continuous (fun w : SPoint × SPoint =>
    sDot w.1.1 w.1.2 w.2.1 w.2.2) := by
  unfold sDot SphereLib.Internal.Service.lean_service.GENVAR_whole.myCosDist
  fun_prop

theorem s_azimuth (g : ℝ → ℝ) (a b φ : ℝ) :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), g (a + b * Real.cos (φ - ψ))) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (a + b * Real.cos ψ) := by
  let f : ℝ → ℝ := fun ψ => g (a + b * Real.cos ψ)
  have hf : Function.Periodic f (2 * Real.pi) := fun t => by
    dsimp [f]
    rw [Real.cos_add_two_pi]
  change (∫ ψ in (0 : ℝ)..(2 * Real.pi), f (φ - ψ)) = _
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  simpa only [sub_add_cancel, zero_add] using hf.intervalIntegral_add_eq (φ - 2 * Real.pi) 0

theorem s_height (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (∫ y in (-1 : ℝ)..1, ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (sT2 x y ψ)) =
      (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, g u := by
  classical
  let g' := (Set.Icc (-1 : ℝ) 1).indicator g
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hg.continuousOn
  have hg' : Measurable g' := hg.measurable.indicator measurableSet_Icc
  have hbd (u : ℝ) : |(1 : ℝ)| ≤ max 1 M ∧ |g' u| ≤ max 1 M := by
    refine ⟨by simp, ?_⟩
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [show g' u = g u from Set.indicator_of_mem hu _]
      exact (by simpa only [Real.norm_eq_abs] using hM u hu : |g u| ≤ M).trans (le_max_right ..)
    · rw [show g' u = 0 from Set.indicator_of_notMem hu _ , abs_zero]
      exact zero_le_one.trans (le_max_left ..)
  have hs := SphereLib.Slepian.Internal.TotalVariance.t2_slice_swap
    SphereLib.Slepian.Internal.TotalVariance.t2_arcsine x (fun _ => 1) g' hx
    measurable_const hg' ⟨max 1 M, hbd⟩
  simp only [one_mul] at hs
  calc
    _ = (∫ y in (-1 : ℝ)..1, ∫ ψ in (0 : ℝ)..(2 * Real.pi), g' (sT2 x y ψ)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      apply intervalIntegral.integral_congr
      intro ψ _
      have hd : |sT2 x y ψ| ≤ 1 :=
        SphereLib.Slepian.Internal.TotalVariance.Radialize.radz_dot_bound x y ψ
          ⟨hx.1.le, hx.2.le⟩ hy
      exact (Set.indicator_of_mem (abs_le.mp hd) g).symm
    _ = (∫ u in (-1 : ℝ)..1, ∫ ψ in (0 : ℝ)..(2 * Real.pi), g' u) := hs
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      change (∫ _ in (0 : ℝ)..(2 * Real.pi), g' u) = (2 * Real.pi) * g u
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        show g' u = g u from Set.indicator_of_mem hu _]

theorem s_row (g : ℝ → ℝ) (hg : Continuous g) (θ φ : ℝ)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    (∫ q : SPoint, g (sDot θ φ q.1 q.2) * Real.sin q.1 ∂sBox) =
      (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, g u := by
  have hc : Continuous (fun q : SPoint => g (sDot θ φ q.1 q.2) * Real.sin q.1) := by
    have hp : Continuous (fun q : SPoint => ((θ, φ), q)) := continuous_const.prodMk continuous_id
    have hd : Continuous (fun q : SPoint => sDot θ φ q.1 q.2) := s_dot_cont.comp hp
    exact (hg.comp hd).mul (Real.continuous_sin.comp continuous_fst)
  let H : ℝ → ℝ := fun y => ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (sT2 (Real.cos θ) y ψ)
  have hH : Continuous H :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y ψ => g (sT2 (Real.cos θ) y ψ)) (hg.comp (s_t2_cont (Real.cos θ))) 0 (2 * Real.pi)
  rw [s_box_eval _ (s_box_int _ hc)]
  calc
    _ = (∫ t in (0 : ℝ)..Real.pi, H (Real.cos t) * Real.sin t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le Real.pi_nonneg] at ht
      change (∫ ψ in (0 : ℝ)..(2 * Real.pi), g (sDot θ φ t ψ) * Real.sin t) =
        H (Real.cos t) * Real.sin t
      rw [intervalIntegral.integral_mul_const]
      congr 1
      have he (ψ : ℝ) : sDot θ φ t ψ = sT2 (Real.cos θ) (Real.cos t) (φ - ψ) := by
        unfold sDot SphereLib.Internal.Service.lean_service.GENVAR_whole.myCosDist sT2
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot
        rw [s_rho_cos ⟨hθ.1.le, hθ.2.le⟩, s_rho_cos ht]
      simp_rw [he]
      exact s_azimuth g _ _ φ
    _ = (∫ y in (-1 : ℝ)..1, H y) := by
      simpa only [Real.cos_pi] using
        SphereLib.Slepian.Internal.SphereOperator.Proof.sph_cos_subst H Real.pi hH
    _ = _ := s_height g hg _ (s_cos_interior hθ)

noncomputable def sWeight (g : ℝ → ℝ) (w : SPoint × SPoint) : ℝ :=
  g (sDot w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1

theorem s_weight_cont (g : ℝ → ℝ) (hg : Continuous g) : Continuous (sWeight g) :=
  ((hg.comp s_dot_cont).mul (Real.continuous_sin.comp (continuous_fst.comp continuous_fst))).mul
    (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))

theorem s_radial (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ w, sWeight g w ∂sBox4) = (8 * Real.pi ^ 2) * ∫ u in (-1 : ℝ)..1, g u := by
  haveI := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox_sfinite
  have hi : MeasureTheory.Integrable (sWeight g) (sBox.prod sBox) :=
    s_box4_int _ (s_weight_cont g hg)
  let c := (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, g u
  have hc : Continuous (fun p : SPoint => c * Real.sin p.1) :=
    continuous_const.mul (Real.continuous_sin.comp continuous_fst)
  change (∫ w, sWeight g w ∂(sBox.prod sBox)) = _
  rw [MeasureTheory.integral_prod _ hi]
  calc
    _ = ∫ p : SPoint, c * Real.sin p.1 ∂sBox := by
      apply MeasureTheory.integral_congr_ae
      have hp : ∀ᵐ p : SPoint ∂sBox, p.1 ∈ Set.Ioo (0 : ℝ) Real.pi := by
        unfold sBox SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox
          SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgM
        haveI := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgN_sfinite
        apply MeasureTheory.Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst) |>.mpr
        rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
          (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) Real.pi))] with t ht
        exact Filter.Eventually.of_forall (fun _ => ht)
      filter_upwards [hp] with p hp
      simp only [sWeight]
      have he (q : SPoint) : g (sDot p.1 p.2 q.1 q.2) * Real.sin p.1 * Real.sin q.1 =
          (g (sDot p.1 p.2 q.1 q.2) * Real.sin q.1) * Real.sin p.1 := by ring
      simp_rw [he]
      rw [MeasureTheory.integral_mul_const, s_row g hg p.1 p.2 hp]
    _ = _ := by
      rw [s_box_eval _ (s_box_int _ hc)]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      calc
        _ = (2 * Real.pi * c) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro θ _
          ring
        _ = _ := by rw [integral_sin, Real.cos_zero, Real.cos_pi]; dsimp [c]; ring

noncomputable def sDiff (L : ℕ) (t : ℝ) : ℝ :=
  (SphereLib.Slepian.legendrePoly L).eval t - (SphereLib.Slepian.legendrePoly (L + 1)).eval t

theorem s_diff_norm (L : ℕ) :
    (∫ t in (-1 : ℝ)..1, sDiff L t ^ 2) =
      2 / (2 * (L : ℝ) + 1) + 2 / (2 * (L : ℝ) + 3) := by
  let f := (SphereLib.Slepian.legendrePoly L).eval
  let g := (SphereLib.Slepian.legendrePoly (L + 1)).eval
  have hfc : Continuous f := by unfold f; fun_prop
  have hgc : Continuous g := by unfold g; fun_prop
  have hf : IntervalIntegrable (fun t => f t ^ 2) MeasureTheory.volume (-1) 1 :=
    (hfc.pow 2).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun t => g t ^ 2) MeasureTheory.volume (-1) 1 :=
    (hgc.pow 2).intervalIntegrable _ _
  have hfg : IntervalIntegrable (fun t => 2 * (f t * g t)) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (hfc.mul hgc)).intervalIntegrable _ _
  have hc : (∫ t in (-1 : ℝ)..1, f t * g t) = 0 := by
    have h := SphereLib.Internal.Service.lean_service.MOMID_whole.MOMID_cross L (L + 1)
    simpa only [Nat.ne_of_lt (Nat.lt_succ_self L), ite_false] using h
  calc
    _ = ∫ t in (-1 : ℝ)..1, (f t ^ 2 + g t ^ 2) - 2 * (f t * g t) := by
      apply intervalIntegral.integral_congr
      intro t _
      change (f t - g t) ^ 2 = _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (hf.add hg) hfg, intervalIntegral.integral_add hf hg,
        intervalIntegral.integral_const_mul, hc, mul_zero, sub_zero]
      have hn := SphereLib.Slepian.Internal.SpectrumInUnit.h0_ordinary_norm (L + 1)
      change (∫ t in (-1 : ℝ)..1, g t ^ 2) = _ at hn
      rw [show (∫ t in (-1 : ℝ)..1, f t ^ 2) = 2 / (2 * (L : ℝ) + 1) from
        SphereLib.Slepian.Internal.SpectrumInUnit.h0_ordinary_norm L, hn]
      push_cast
      ring

theorem s_k_mul (L : ℕ) (t : ℝ) :
    (1 - t) * sK L t = ((L : ℝ) + 1) / (4 * Real.pi) * sDiff L t := by
  have hK : sK L t = (1 / (4 * Real.pi)) *
      ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval t := by
    change (∑ l ∈ Finset.range (L + 1), _) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hK, mul_left_comm, SphereLib.Internal.Service.lean_service.MOMID_whole.MOMID_sum_recurrence]
  change _ = ((L : ℝ) + 1) / (4 * Real.pi) *
    ((SphereLib.Slepian.legendrePoly L).eval t - (SphereLib.Slepian.legendrePoly (L + 1)).eval t)
  ring

noncomputable def sC (L : ℕ) (d : ℝ) : ℝ :=
  (((L : ℝ) + 1) / (4 * Real.pi * d)) ^ 2

theorem s_k_bound (L : ℕ) (d t : ℝ) (hd : 0 < d) (h : d ≤ 1 - t) :
    sK L t ^ 2 ≤ sC L d * sDiff L t ^ 2 := by
  have ht : d ^ 2 ≤ (1 - t) ^ 2 := by gcongr
  have h1 := mul_le_mul_of_nonneg_right ht (sq_nonneg (sK L t))
  have h2 := congrArg (fun x : ℝ => x ^ 2) (s_k_mul L t)
  simp only [mul_pow] at h2
  rw [h2] at h1
  apply le_of_mul_le_mul_left _ (show 0 < d ^ 2 by positivity)
  have he : d ^ 2 * (sC L d * sDiff L t ^ 2) =
      (((L : ℝ) + 1) / (4 * Real.pi)) ^ 2 * sDiff L t ^ 2 := by
    unfold sC
    field_simp [hd.ne', Real.pi_ne_zero]
  rwa [he]

theorem s_majorize (L : ℕ) (A B : Set SPoint) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ p ∈ A, ∀ q ∈ B, d ≤ 1 - sDot p.1 p.2 q.1 q.2) :
    sF L A B ≤ᵐ[sBox4] (fun w => sC L d * sWeight (fun t => sDiff L t ^ 2) w) := by
  rw [s_box4_restrict]
  filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
    ((measurableSet_Ioc.prod measurableSet_Ioc).prod (measurableSet_Ioc.prod measurableSet_Ioc) :
      MeasurableSet (sAng ×ˢ sAng))] with w hw
  have hp : w.1.1 ∈ Set.Icc 0 Real.pi := ⟨hw.1.1.1.le, hw.1.1.2⟩
  have hq : w.2.1 ∈ Set.Icc 0 Real.pi := ⟨hw.2.1.1.le, hw.2.1.2⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hp.1 hp.2
  have hs' := Real.sin_nonneg_of_nonneg_of_le_pi hq.1 hq.2
  have hnn : 0 ≤ sC L d * sWeight (fun t => sDiff L t ^ 2) w := by
    unfold sC sWeight
    positivity
  have hn : ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgK L w.1.1 w.1.2 w.2.1 w.2.2‖ ^ 2 =
      sK L (sDot w.1.1 w.1.2 w.2.1 w.2.2) ^ 2 :=
    SphereLib.Internal.Service.lean_service.GENVAR_whole.my_sum_norm L _ _ _ _ hp.1 hp.2 hq.1 hq.2
  by_cases ha : w.1 ∈ A
  · by_cases hb : w.2 ∈ B
    · have hh := s_k_bound L d _ hd (hsep w.1 ha w.2 hb)
      change sF L A B w ≤ _
      simp only [sF, hn, sWeight, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi,
        Prod.mk.eta, Set.indicator_of_mem ha, Set.indicator_of_mem hb, one_mul]
      calc
        _ ≤ ((sC L d * sDiff L (sDot w.1.1 w.1.2 w.2.1 w.2.2) ^ 2) * Real.sin w.1.1) *
            Real.sin w.2.1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hs) hs'
        _ = _ := by ring
    · simpa only [sF, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi, Prod.mk.eta,
        Set.indicator_of_notMem hb, mul_zero, zero_mul] using hnn
  · simpa only [sF, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi, Prod.mk.eta,
      Set.indicator_of_notMem ha, zero_mul] using hnn

theorem s_constant_bound (L : ℕ) (hL : 1 ≤ L) (d : ℝ) (hd : 0 < d) :
    sC L d * ((8 * Real.pi ^ 2) *
      (2 / (2 * (L : ℝ) + 1) + 2 / (2 * (L : ℝ) + 3))) ≤
      ((L : ℝ) + 1) ^ 2 / ((L : ℝ) * d ^ 2) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h2 : 2 / (2 * (L : ℝ) + 1) ≤ 1 / (L : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hL').mpr
    linarith
  have h3 : 2 / (2 * (L : ℝ) + 3) ≤ 1 / (L : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hL').mpr
    linarith
  calc
    _ ≤ sC L d * ((8 * Real.pi ^ 2) * (1 / (L : ℝ) + 1 / (L : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity))
        (sq_nonneg _)
    _ = _ := by
      unfold sC
      field_simp [hd.ne', hL'.ne', Real.pi_ne_zero]
      <;> ring

theorem s_bound (L : ℕ) (hL : 1 ≤ L) (A B : Set SPoint) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ p ∈ A, ∀ q ∈ B, d ≤ 1 - sDot p.1 p.2 q.1 q.2) :
    ((sG L A * sG L B).trace).re ≤ ((L : ℝ) + 1) ^ 2 / ((L : ℝ) * d ^ 2) := by
  let g : ℝ → ℝ := fun t => sDiff L t ^ 2
  have hg : Continuous g := by
    unfold g sDiff
    fun_prop
  have hW : MeasureTheory.Integrable (sWeight g) sBox4 := s_box4_int _ (s_weight_cont g hg)
  rw [s_trace L A B hA hB]
  have hle := MeasureTheory.integral_mono_ae (s_F_integrable L A B hA hB)
    (hW.const_mul (sC L d)) (s_majorize L A B d hd hsep)
  rw [MeasureTheory.integral_const_mul, s_radial g hg] at hle
  change (∫ w, sF L A B w ∂sBox4) ≤ sC L d * ((8 * Real.pi ^ 2) *
    ∫ t in (-1 : ℝ)..1, sDiff L t ^ 2) at hle
  rw [s_diff_norm] at hle
  exact hle.trans (s_constant_bound L hL d hd)

theorem main :
  ∀ (L : ℕ), 1 ≤ L → ∀ (A B : Set (ℝ × ℝ)) (δ : ℝ), MeasurableSet A → MeasurableSet B → 0 < δ → δ < Real.pi →
    (∀ p ∈ A, ∀ q ∈ B,
      Real.sin p.1 * Real.sin q.1 * Real.cos (p.2 - q.2) + Real.cos p.1 * Real.cos q.1 ≤ Real.cos δ) →
    let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
    let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
      let l : ℕ := a.1
      let m : ℤ := (a.2 : ℤ) - (l : ℤ)
      (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
    let G : Set (ℝ × ℝ) → Matrix ι ι ℂ := fun Ω a b =>
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
    ((G A * G B).trace).re ≤ ((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2) := by
  intro L hL A B δ hA hB hδ hδπ hsep
  change ((sG L A * sG L B).trace).re ≤ _
  have hcos : Real.cos δ < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩ ⟨hδ.le, hδπ.le⟩ hδ
    simpa only [Real.cos_zero] using h
  apply s_bound L hL A B hA hB (1 - Real.cos δ) (sub_pos.mpr hcos)
  intro p hp q hq
  have h := hsep p hp q hq
  change 1 - Real.cos δ ≤
    1 - (Real.cos p.1 * Real.cos q.1 + Real.sin p.1 * Real.sin q.1 * Real.cos (p.2 - q.2))
  linarith


end SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole
