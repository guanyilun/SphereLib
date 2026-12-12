import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapBlocks

/-! leaf NTD1_whole of blueprint NTD1 -/

namespace SphereLib.Internal.Crossing.NorthPoleDiagonalLimit

lemma ntd_profile_zero (r : ℝ) (hr : 0 < r) (hpi : r < Real.pi) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2H r 0 = Real.sin (r / 2) / (Real.sqrt r * Real.sqrt (Real.sin r)) := by
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr hpi
  simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2H, mul_zero, zero_div, sub_zero, mul_one, Real.sinc_zero]
  have hsqrt : Real.sqrt (Real.sin r / r) * Real.sqrt r = Real.sqrt (Real.sin r) := by
    rw [← Real.sqrt_mul (div_nonneg hs.le hr.le)]
    congr 1
    field_simp
  have hrS : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hr)
  have hden : Real.sqrt (Real.sin r / r) = Real.sqrt (Real.sin r) / Real.sqrt r := by
    apply (eq_div_iff hrS).2
    nlinarith [hsqrt]
  rw [hden]
  have hsS : Real.sqrt (Real.sin r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

lemma ntd_profile_integral (n r : ℝ) (hr : 0 < r) (hpi : r < Real.pi) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2I n r = r * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc (SphereLib.Slepian.Internal.TotalVariance.Defs.t2H r) (n * r) := by
  let f : ℝ → ℝ := fun t => Real.sin (n * t) * Real.sin (t / 2) / Real.sqrt (Real.cos t - Real.cos r)
  have hchange : r * (∫ v in (0 : ℝ)..1, f (r - r * v)) = SphereLib.Slepian.Internal.TotalVariance.Defs.t2I n r := by
    have hh := intervalIntegral.smul_integral_comp_sub_mul (f := f) (a := (0 : ℝ)) (b := 1) r r
    simpa [f, SphereLib.Slepian.Internal.TotalVariance.Defs.t2I] using hh
  have hsinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx]
      field_simp
  have hpoint (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      f (r - r * v) = Real.sin (n * r * (1 - v)) * SphereLib.Slepian.Internal.TotalVariance.Defs.t2H r v / Real.sqrt v := by
    have hv0 : 0 ≤ v := hv.1
    have hratio : Real.sin (r * (1 - v / 2)) / r = (1 - v / 2) * Real.sinc (r * (1 - v / 2)) := by
      rw [hsinc]
      field_simp [ne_of_gt hr]
      <;> ring
    have hfac : 0 < 1 - v / 2 := by linarith [hv.2]
    have halpha : 0 < r * (1 - v / 2) := mul_pos hr hfac
    have halpha_le : r * (1 - v / 2) ≤ r := by nlinarith [hv0, hr.le]
    have halpha_pi : r * (1 - v / 2) < Real.pi := halpha_le.trans_lt hpi
    have hbeta0 : 0 ≤ r * v / 2 := by positivity
    have hprod := mul_le_mul_of_nonneg_left hv.2 hr.le
    have hbeta_pi : |r * v / 2| < Real.pi := by rw [abs_of_nonneg hbeta0]; nlinarith
    have hBpos : 0 < (Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2) :=
      mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi halpha halpha_pi) hr) (Real.sinc_pos hbeta_pi)
    have hcos : Real.cos (r * (1 - v)) - Real.cos r =
        r ^ 2 * (v * ((Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2))) := by
      have hc := Real.cos_sub_cos (r * (1 - v)) r
      have heq : (r * (1 - v) + r) / 2 = r * (1 - v / 2) := by ring
      have hdif : (r * (1 - v) - r) / 2 = -(r * v / 2) := by ring
      have hc' : Real.cos (r * (1 - v)) - Real.cos r = 2 * Real.sin (r * (1 - v / 2)) * Real.sin (r * v / 2) := by
        calc
          _ = -2 * Real.sin ((r * (1 - v) + r) / 2) * Real.sin ((r * (1 - v) - r) / 2) := hc
          _ = 2 * Real.sin (r * (1 - v / 2)) * Real.sin (r * v / 2) := by rw [heq, hdif, Real.sin_neg]; ring
      rw [hc', hsinc (r * v / 2)]
      field_simp [ne_of_gt hr]
      <;> ring
    have hsqrt : Real.sqrt (Real.cos (r * (1 - v)) - Real.cos r) =
        r * Real.sqrt v * Real.sqrt ((Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2)) := by
      rw [hcos, Real.sqrt_mul (sq_nonneg r), Real.sqrt_mul hv0, Real.sqrt_sq hr.le]
      ring
    by_cases hvz : v = 0
    · subst v
      simp [f]
    · have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
      have hrootv : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hvpos)
      have hrootB : Real.sqrt ((Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hBpos)
      dsimp [f]
      rw [show r - r * v = r * (1 - v) by ring, hsqrt]
      rw [show n * (r * (1 - v)) = n * r * (1 - v) by ring]
      simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2H]
      field_simp [ne_of_gt hr, hrootv, hrootB]
      <;> ring
  calc
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2I n r = r * (∫ v in (0 : ℝ)..1, f (r - r * v)) := hchange.symm
    _ = r * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc (SphereLib.Slepian.Internal.TotalVariance.Defs.t2H r) (n * r) := by
      congr 1
      simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc]
      exact intervalIntegral.integral_congr (fun v hv => hpoint v (by simpa [Set.uIcc_of_lt (by norm_num : (0 : ℝ) < 1)] using hv))

noncomputable abbrev ntdQ := SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel
noncomputable abbrev ntdN := SphereLib.Slepian.Internal.TotalVariance.Defs.t2N
noncomputable abbrev ntdH := SphereLib.Slepian.Internal.TotalVariance.Defs.t2H
noncomputable abbrev ntdI := SphereLib.Slepian.Internal.TotalVariance.Defs.t2I
noncomputable abbrev ntdOsc := SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc

lemma ntd_profile_bound (r : ℝ) (hr : 0 < r) (hp : r < Real.pi) :
    ∃ M > 0, ∀ v ∈ Set.Icc (0 : ℝ) 1, |ntdH r v| ≤ M ∧
      ∃ d, HasDerivAt (ntdH r) d v ∧ |d| ≤ M := by
  let num := fun v : ℝ => SphereLib.Slepian.Internal.TotalVariance.Profile.t2ProfileNum (r,v)
  let den := fun v : ℝ => SphereLib.Slepian.Internal.TotalVariance.Profile.t2ProfileDen (r,v)
  have hline : ContDiff ℝ ⊤ (fun v : ℝ => (r,v)) := by fun_prop
  have hn : ContDiff ℝ ⊤ num :=
    SphereLib.Slepian.Internal.TotalVariance.Profile.t2ProfileNum_contDiff.comp hline
  have hd : ContDiff ℝ ⊤ den :=
    SphereLib.Slepian.Internal.TotalVariance.Profile.t2ProfileDen_contDiff.comp hline
  let U := den ⁻¹' Set.Ioi 0
  have hU : IsOpen U := isOpen_Ioi.preimage hd.continuous
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U := by
    intro v hv
    have hv0 := hv.1
    have hv1 := hv.2
    have ha : 0 < 1 - v / 2 := by linarith
    have hb : 0 ≤ r * v / 2 := by positivity
    have hrv := mul_le_mul_of_nonneg_left hv1 hr.le
    have h1 : |r * (1 - v / 2)| < Real.pi := by rw [abs_of_pos (mul_pos hr ha)]; nlinarith
    have h2 : |r * v / 2| < Real.pi := by rw [abs_of_nonneg hb]; nlinarith
    exact mul_pos (mul_pos ha (Real.sinc_pos h1)) (Real.sinc_pos h2)
  have heq : ntdH r = fun v => num v / Real.sqrt (den v) :=
    funext fun v => SphereLib.Slepian.Internal.TotalVariance.Profile.t2H_eq_profile r v hr
  have hsm : ContDiffOn ℝ ⊤ (ntdH r) U := by
    rw [heq]
    refine hn.contDiffOn.div (hd.contDiffOn.sqrt ?_) ?_ <;>
      intro v hv
    · exact (show 0 < den v from hv).ne'
    · exact (Real.sqrt_pos.2 (show 0 < den v from hv)).ne'
  have hcont := hsm.continuousOn.mono hsub
  have hdcont := (hsm.continuousOn_deriv_of_isOpen hU (by simp)).mono hsub
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdcont
  refine ⟨max A (max B 1), lt_of_lt_of_le zero_lt_one ((le_max_right B (1:ℝ)).trans (le_max_right A _)), ?_⟩
  intro v hv
  refine ⟨(by simpa only [Real.norm_eq_abs] using (hA v hv).trans (le_max_left A _)),
    deriv (ntdH r) v, ?_, ?_⟩
  · exact ((hsm v (hsub hv)).contDiffAt (hU.mem_nhds (hsub hv))).differentiableAt (by simp) |>.hasDerivAt
  · simpa only [Real.norm_eq_abs] using (hB v hv).trans ((le_max_left B (1:ℝ)).trans (le_max_right A _))

lemma ntd_mehler (L : ℕ) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) Real.pi) :
    (1 - Real.cos r) * ntdQ L r = (2 * Real.sqrt 2 / Real.pi) * ntdN L * ntdI (ntdN L) r := by
  simp only [ntdQ]
  rw [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel,
    SphereLib.Slepian.Internal.TotalVariance.t2_cd
      SphereLib.Slepian.Internal.TotalVariance.t2_poly_recurrence.1
      SphereLib.Slepian.Internal.TotalVariance.t2_poly_recurrence.2.1
      SphereLib.Slepian.Internal.TotalVariance.t2_poly_recurrence.2.2,
    SphereLib.Slepian.Internal.TotalVariance.t2_mehler L r hr,
    SphereLib.Slepian.Internal.TotalVariance.t2_mehler (L+1) r hr, ← mul_sub,
    SphereLib.Slepian.Internal.TotalVariance.t2_j_difference L r hr]
  ring

lemma ntd_cos (r : ℝ) : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
  have h := Real.cos_two_mul (r / 2)
  rw [show 2 * (r / 2) = r by ring] at h
  nlinarith [Real.sin_sq_add_cos_sq (r / 2)]

noncomputable def ntdU (L : ℕ) (r : ℝ) :=
  Real.sin (r / 2) * Real.sqrt (Real.sin r) / Real.sqrt (ntdN L) * ntdQ L r

noncomputable def ntdV (L : ℕ) (r : ℝ) :=
  Real.sqrt (2 / Real.pi) * Real.sin (ntdN L * r - Real.pi / 4)

lemma ntdN_pos (L : ℕ) : 0 < ntdN L := by change 0 < (L : ℝ) + 1; positivity

lemma ntdN_top : Filter.Tendsto ntdN Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma ntdU_error (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Filter.Tendsto (fun L => ntdU L r - ntdV L r) Filter.atTop (nhds 0) := by
  have hr0 := hr.1
  have hrp := hr.2
  have hsh := Real.sin_pos_of_pos_of_lt_pi (show 0 < r / 2 by positivity) (show r / 2 < Real.pi by linarith)
  have hs := Real.sin_pos_of_pos_of_lt_pi hr0 hrp
  obtain ⟨M, hM, hb⟩ := ntd_profile_bound r hr0 hrp
  let a := Real.sqrt 2 / Real.pi * Real.sqrt (Real.sin r) / Real.sin (r / 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hfreq : Filter.Tendsto (fun L => ntdN L * r) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hr0 ntdN_top
  have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ntdN_top)
  have hsmall : Filter.Tendsto (fun L => (a * (6 * M)) * (Real.sqrt (ntdN L))⁻¹)
      Filter.atTop (nhds 0) := by simpa only [mul_zero, Function.comp_apply] using hinv.const_mul (a * (6 * M))
  apply squeeze_zero_norm' _ hsmall
  filter_upwards [hfreq.eventually_ge_atTop 1] with L hL
  have hn := ntdN_pos L
  have hsn := Real.sqrt_pos.2 hn
  have hsr := Real.sqrt_pos.2 hr0
  have hss := Real.sqrt_pos.2 hs
  have hrep : ntdU L r = (a * Real.sqrt (ntdN L) * r) * ntdOsc (ntdH r) (ntdN L * r) := by
    have h := ntd_mehler L r hr
    simp only [ntd_cos, ntdI, ntd_profile_integral _ _ hr0 hrp] at h
    change 2 * Real.sin (r / 2) ^ 2 * ntdQ L r = _ at h
    have hq : ntdQ L r = (2 * Real.sqrt 2 / Real.pi) * ntdN L *
        (r * ntdOsc (ntdH r) (ntdN L * r)) / (2 * Real.sin (r / 2) ^ 2) := by
      exact (eq_div_iff (by positivity)).2 (by linear_combination h)
    rw [ntdU, hq]
    dsimp [a]
    field_simp [Real.pi_ne_zero, hsh.ne', hsn.ne']
    ring_nf
    rw [Real.sq_sqrt hn.le]
    ring
  have hmodel : (a * Real.sqrt (ntdN L) * r) * (ntdH r 0 * Real.sqrt (Real.pi / (ntdN L * r)) *
      Real.sin (ntdN L * r - Real.pi / 4)) = ntdV L r := by
    simp only [ntdH]
    rw [ntdV, ntd_profile_zero r hr0 hrp, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul hn.le,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [a]
    have hsp := Real.sqrt_pos.2 Real.pi_pos
    field_simp [Real.pi_ne_zero, hsp.ne', hsh.ne', hsn.ne', hsr.ne', hss.ne']
    ring_nf
    rw [Real.sq_sqrt hr0.le, Real.sq_sqrt Real.pi_pos.le]
    ring
  have he := SphereLib.Slepian.Internal.TotalVariance.t2_osc_error (ntdH r) M (ntdN L * r)
    hM.le hL hb (SphereLib.Slepian.Internal.TotalVariance.t2_fresnel _ hL)
  rw [Real.norm_eq_abs, hrep, ← hmodel, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * Real.sqrt (ntdN L) * r)]
  calc
    _ ≤ (a * Real.sqrt (ntdN L) * r) * (6 * M / (ntdN L * r)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      field_simp [hn.ne', hr0.ne', hsn.ne']
      nlinarith [congrArg (fun t : ℝ => a * 6 * M * t) (Real.sq_sqrt hn.le)]

noncomputable abbrev ntdMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)

lemma ntd_interval (f : ℝ → ℝ) : (∫ r, f r ∂ntdMeasure) =
    ∫ r in (0 : ℝ)..Real.pi, f r :=
  (SphereLib.Slepian.Internal.KernelForm.Proof.kform_interval_eq_set f _ _ Real.pi_pos.le).symm

lemma ntdQ_eval (L : ℕ) (x : ℝ) :
    (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q L).eval x =
      ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x := by
  simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q,
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2P, Polynomial.eval_finsetSum]

lemma ntd_mass (L : ℕ) : (∫ r, ntdU L r ^ 2 ∂ntdMeasure) = 1 := by
  let p := SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q L
  have hK (x : ℝ) :
      (∑ l ∈ Finset.range (L+1), (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval x) = (1 / (4 * Real.pi)) * p.eval x := by
    rw [show p.eval x = _ from ntdQ_eval L x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hm := SphereLib.Slepian.kernel_moment L
  simp_rw [hK, mul_pow, mul_assoc] at hm
  rw [intervalIntegral.integral_const_mul] at hm
  have hmp : (∫ x in (-1 : ℝ)..1, p.eval x ^ 2 * (1 - x)) = 2 * ntdN L := by
    change (∫ x in (-1 : ℝ)..1, p.eval x ^ 2 * (1 - x)) = 2 * ((L : ℝ) + 1)
    field_simp [Real.pi_ne_zero] at hm
    linarith
  rw [ntd_interval]
  calc
    _ = ∫ r in (0 : ℝ)..Real.pi,
        (1 / (2 * ntdN L)) * ((p.eval (Real.cos r) ^ 2 * (1 - Real.cos r)) * Real.sin r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le Real.pi_pos.le] at hr
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2
      change (Real.sin (r / 2) * Real.sqrt (Real.sin r) / Real.sqrt (ntdN L) * p.eval (Real.cos r)) ^ 2 = (1 / (2 * ntdN L)) * ((p.eval (Real.cos r) ^ 2 * (1 - Real.cos r)) * Real.sin r)
      rw [ntd_cos, mul_pow, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (ntdN_pos L).le]
      ring
    _ = (1 / (2 * ntdN L)) * ∫ x in (-1 : ℝ)..1, p.eval x ^ 2 * (1 - x) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      simpa only [Real.cos_pi] using SphereLib.Slepian.Internal.SphereOperator.Proof.sph_cos_subst
        (fun x => p.eval x ^ 2 * (1 - x)) Real.pi (by fun_prop)
    _ = 1 := by rw [hmp]; exact one_div_mul_cancel (mul_ne_zero two_ne_zero (ntdN_pos L).ne')

lemma ntd_sin_rl (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f ntdMeasure) :
    Filter.Tendsto (fun L => ∫ r, Real.sin (2 * ntdN L * r) * f r ∂ntdMeasure)
      Filter.atTop (nhds 0) := by
  let F : ℝ → ℂ := (Set.Ioo (0 : ℝ) Real.pi).indicator (fun x => (f x : ℂ))
  have hF : MeasureTheory.Integrable F MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 hf.ofReal
  have hz := Real.tendsto_integral_exp_smul_cocompact F
  have hk : Filter.Tendsto (fun L => ntdN L * Real.pi⁻¹) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const (inv_pos.mpr Real.pi_pos) ntdN_top
  have h := ((Complex.continuous_im.neg.tendsto 0).comp (hz.comp (hk.mono_right atTop_le_cocompact)))
  simp only [Complex.zero_im, neg_zero, Function.comp_apply, Pi.neg_apply] at h
  refine h.congr' (Filter.Eventually.of_forall fun L => ?_)
  dsimp only [Function.comp_apply, Pi.neg_apply]
  simp only [Circle.smul_def, Real.fourierChar_apply]
  let E : ℝ → ℂ := fun r => Complex.exp (↑(-(2 * ntdN L * r)) * Complex.I)
  have harg (r : ℝ) : 2 * Real.pi * -(r * (ntdN L * Real.pi⁻¹)) = -(2 * ntdN L * r) := by
    field_simp [Real.pi_ne_zero] <;> ring
  simp only [harg]
  change -(∫ r, E r * F r).im = _
  have hEF : MeasureTheory.Integrable (fun r => E r * F r) := by
    refine hF.bdd_mul (c := 1) (by dsimp [E]; fun_prop) ?_
    exact Filter.Eventually.of_forall fun r => by simp only [E, Complex.norm_exp_ofReal_mul_I, le_refl]
  have him : (∫ r, (E r * F r).im) = (∫ r, E r * F r).im := integral_im hEF
  rw [← him, ← MeasureTheory.integral_neg]
  have hpoint : (fun r => -(E r * F r).im) = (Set.Ioo (0 : ℝ) Real.pi).indicator
      (fun r => Real.sin (2 * ntdN L * r) * f r) := by
    funext r
    by_cases hr : r ∈ Set.Ioo (0 : ℝ) Real.pi
    · simp only [F, E, hr, Set.indicator_of_mem, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.mul_im, Real.sin_neg, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, zero_add, add_zero, mul_neg, neg_neg]
      ring
    · simp [F, hr]
  rw [hpoint, MeasureTheory.integral_indicator measurableSet_Ioo]

lemma ntd_cont_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    MeasureTheory.Integrable f ntdMeasure :=
  hf.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

lemma ntdU_cont (L : ℕ) : Continuous (ntdU L) := by
  unfold ntdU ntdQ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel
  exact ((Real.continuous_sin.comp (continuous_id.div_const 2)).mul
    (Real.continuous_sqrt.comp Real.continuous_sin)).div_const _ |>.mul
    ((SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q L).continuous.comp Real.continuous_cos)

lemma ntdV_cont (L : ℕ) : Continuous (ntdV L) := by unfold ntdV; fun_prop

lemma ntd_ae : ∀ᵐ r ∂ntdMeasure, r ∈ Set.Ioo (0 : ℝ) Real.pi :=
  MeasureTheory.ae_restrict_mem measurableSet_Ioo

lemma ntdV_bound (L : ℕ) (r : ℝ) : |ntdV L r| ≤ Real.sqrt (2 / Real.pi) := by
  rw [ntdV, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

lemma ntdV_sq_bound (L : ℕ) (r : ℝ) : ntdV L r ^ 2 ≤ 2 / Real.pi := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (ntdV_bound L r) 2
  simpa only [sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.pi)] using h

lemma ntdV_sq_formula (L : ℕ) (r : ℝ) :
    ntdV L r ^ 2 = (1 / Real.pi) * (1 - Real.sin (2 * ntdN L * r)) := by
  rw [ntdV, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.pi),
    SphereLib.Slepian.Internal.TotalVariance.LogOsc.t2_phase_identity]
  ring

lemma ntdV_limit (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f ntdMeasure) :
    Filter.Tendsto (fun L => ∫ r, ntdV L r ^ 2 * f r ∂ntdMeasure) Filter.atTop
      (nhds ((1 / Real.pi) * ∫ r, f r ∂ntdMeasure)) := by
  have hconst : Filter.Tendsto (fun _ : ℕ => ∫ r, f r ∂ntdMeasure) Filter.atTop
      (nhds (∫ r, f r ∂ntdMeasure)) := tendsto_const_nhds
  have hh := (hconst.sub (ntd_sin_rl f hf)).const_mul (1 / Real.pi)
  simp only [sub_zero] at hh
  refine hh.congr' (Filter.Eventually.of_forall fun L => ?_)
  have hi : MeasureTheory.Integrable (fun r => Real.sin (2 * ntdN L * r) * f r) ntdMeasure :=
    hf.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  rw [← MeasureTheory.integral_sub hf hi, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by dsimp; rw [ntdV_sq_formula]; ring

lemma ntdV_mass_limit : Filter.Tendsto (fun L => ∫ r, ntdV L r ^ 2 ∂ntdMeasure)
    Filter.atTop (nhds 1) := by
  have hl := ntdV_limit (fun _ => 1) (ntd_cont_integrable continuous_const)
  rw [ntd_interval, intervalIntegral.integral_const] at hl
  simpa [Real.pi_ne_zero, smul_eq_mul] using hl

lemma ntd_sq_point (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Filter.Tendsto (fun L => ntdU L r ^ 2 - ntdV L r ^ 2) Filter.atTop (nhds 0) := by
  have h := ntdU_error r hr
  have ha := h.abs
  simp only [abs_zero] at ha
  have hs := (ha.pow 2).add (ha.const_mul (2 * Real.sqrt (2 / Real.pi)))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hs
  apply squeeze_zero_norm _ hs
  intro L
  let e := ntdU L r - ntdV L r
  have hrep : ntdU L r ^ 2 - ntdV L r ^ 2 = e ^ 2 + 2 * ntdV L r * e := by dsimp [e]; ring
  rw [Real.norm_eq_abs, hrep]
  calc
    _ ≤ |e ^ 2| + |2 * ntdV L r * e| := abs_add_le _ _
    _ = |e| ^ 2 + (2 * |ntdV L r|) * |e| := by rw [abs_pow, abs_mul, abs_mul, abs_two]
    _ ≤ |e| ^ 2 + (2 * Real.sqrt (2 / Real.pi)) * |e| := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ntdV_bound L r) (by norm_num)) (abs_nonneg e))

noncomputable def ntdNeg (L : ℕ) (r : ℝ) := max 0 (ntdV L r ^ 2 - ntdU L r ^ 2)

lemma ntdNeg_cont (L : ℕ) : Continuous (ntdNeg L) :=
  continuous_const.max (((ntdV_cont L).pow 2).sub ((ntdU_cont L).pow 2))

lemma ntdNeg_limit : Filter.Tendsto (fun L => ∫ r, ntdNeg L r ∂ntdMeasure)
    Filter.atTop (nhds 0) := by
  rw [← MeasureTheory.integral_zero (α := ℝ) (μ := ntdMeasure) (G := ℝ)]
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 2 / Real.pi)
  · exact fun L => (ntdNeg_cont L).aestronglyMeasurable
  · exact ntd_cont_integrable continuous_const
  · intro L
    exact Filter.Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, ntdNeg, abs_of_nonneg (le_max_left _ _)]
      exact max_le (by positivity) ((sub_le_self _ (sq_nonneg _)).trans (ntdV_sq_bound L r))
  · filter_upwards [ntd_ae] with r hr
    have hl := (ntd_sq_point r hr).neg
    simp only [neg_zero, neg_sub] at hl
    have h0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
    simpa only [ntdNeg, max_self] using h0.max hl

lemma ntd_abs_error : Filter.Tendsto
    (fun L => ∫ r, |ntdU L r ^ 2 - ntdV L r ^ 2| ∂ntdMeasure) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have h := (h1.sub ntdV_mass_limit).add (ntdNeg_limit.const_mul 2)
  simp only [sub_self, mul_zero, add_zero] at h
  refine h.congr' (Filter.Eventually.of_forall fun L => ?_)
  have hU : MeasureTheory.Integrable (fun r => ntdU L r ^ 2) ntdMeasure :=
    ntd_cont_integrable ((ntdU_cont L).pow 2)
  have hV : MeasureTheory.Integrable (fun r => ntdV L r ^ 2) ntdMeasure :=
    ntd_cont_integrable ((ntdV_cont L).pow 2)
  have hN := ntd_cont_integrable (ntdNeg_cont L)
  have hD : MeasureTheory.Integrable (fun r => ntdU L r ^ 2 - ntdV L r ^ 2) ntdMeasure := hU.sub hV
  rw [← ntd_mass L, ← MeasureTheory.integral_sub hU hV, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add hD (hN.const_mul 2)]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by
    dsimp [ntdNeg]
    by_cases hh : ntdU L r ^ 2 ≤ ntdV L r ^ 2
    · rw [max_eq_right (sub_nonneg.mpr hh), abs_of_nonpos (sub_nonpos.mpr hh)]; ring
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hh)), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hh))]; ring

lemma ntd_sin_lower (θ : ℝ) (hθ : 0 < θ) (hπ : θ < Real.pi) : θ / 4 ≤ Real.sin (θ / 2) := by
  have hx : 0 ≤ θ / 2 := by positivity
  have h1 := Real.sin_ge_sub_cube hx
  have h2 : (θ / 2) - (θ / 2) ^ 3 / 6 = (θ / 2) * (1 - (θ / 2) ^ 2 / 6) := by ring
  rw [h2] at h1
  have h3 : (θ / 2) ^ 2 ≤ 3 := by
    have h4 : θ < 3.15 := lt_trans hπ Real.pi_lt_d2
    nlinarith
  have h5 : (θ / 2) ^ 2 / 6 ≤ (1:ℝ) / 2 := by
    have h6 : (θ / 2) ^ 2 / 6 ≤ (3:ℝ) / 6 := div_le_div_of_nonneg_right h3 (by norm_num)
    linarith
  have h5' : (1:ℝ) / 2 ≤ 1 - (θ / 2) ^ 2 / 6 := by linarith
  have h7 : (0:ℝ) ≤ 1 - (θ / 2) ^ 2 / 6 := by linarith
  have h8 : (θ / 2) * (1 / 2) ≤ (θ / 2) * (1 - (θ / 2) ^ 2 / 6) := mul_le_mul_of_nonneg_left h5' hx
  have h9 : θ / 4 = (θ / 2) * ((1:ℝ) / 2) := by ring
  rw [h9]
  linarith

lemma ntd_test (f : ℝ → ℝ) (B : ℝ) (hf : Measurable f)
    (hb : ∀ᵐ r ∂ntdMeasure, |f r| ≤ B) :
    Filter.Tendsto (fun L => ∫ r, ntdU L r ^ 2 * f r ∂ntdMeasure) Filter.atTop
      (nhds ((1 / Real.pi) * ∫ r, f r ∂ntdMeasure)) := by
  have hfint : MeasureTheory.Integrable f ntdMeasure :=
    (ntd_cont_integrable (continuous_const (y := B))).mono' hf.aestronglyMeasurable (by
      simpa only [Real.norm_eq_abs] using hb)
  have hE : Filter.Tendsto (fun L => ∫ r, (ntdU L r ^ 2 - ntdV L r ^ 2) * f r ∂ntdMeasure)
      Filter.atTop (nhds 0) := by
    have hd := ntd_abs_error.const_mul B
    simp only [mul_zero] at hd
    apply squeeze_zero_norm _ hd
    intro L
    have hc : Continuous (fun r => ntdU L r ^ 2 - ntdV L r ^ 2) :=
      ((ntdU_cont L).pow 2).sub ((ntdV_cont L).pow 2)
    rw [← MeasureTheory.integral_const_mul]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    apply MeasureTheory.integral_mono_ae
    · convert ((ntd_cont_integrable hc).bdd_mul hf.aestronglyMeasurable
        (by simpa only [Real.norm_eq_abs] using hb)).norm using 1
      funext r
      rw [mul_comm]
    · exact (ntd_cont_integrable hc.abs).const_mul B
    · filter_upwards [hb] with r hr
      rw [Real.norm_eq_abs, abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hh := hE.add (ntdV_limit f hfint)
  simp only [zero_add] at hh
  refine hh.congr' (Filter.Eventually.of_forall fun L => ?_)
  have hi (u : ℝ → ℝ) (hu : Continuous u) :
      MeasureTheory.Integrable (fun r => u r * f r) ntdMeasure := by
    have hx := (ntd_cont_integrable hu).bdd_mul hf.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hb)
    simpa only [mul_comm] using hx
  have hD := hi (fun r => ntdU L r ^ 2 - ntdV L r ^ 2)
    (((ntdU_cont L).pow 2).sub ((ntdV_cont L).pow 2))
  have hV := hi (fun r => ntdV L r ^ 2) ((ntdV_cont L).pow 2)
  dsimp only
  rw [← MeasureTheory.integral_add hD hV]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by dsimp; ring

lemma ntd_weight_bound (g : ℝ → ℝ) (c : ℝ) (hq : ∀ r > 0, |g r| ≤ c * r ^ 2)
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) Real.pi) :
    |g r / Real.sin (r / 2) ^ 2| ≤ 16 * |c| := by
  have hs := ntd_sin_lower r hr.1 hr.2
  have hs0 : 0 < Real.sin (r / 2) := by linarith [hr.1]
  have hs2 : r ^ 2 ≤ 16 * Real.sin (r / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ r / 4 by have := hr.1; positivity) hs 2
    nlinarith
  rw [abs_div, abs_of_nonneg (sq_nonneg (Real.sin (r / 2))), div_le_iff₀ (pow_pos hs0 2)]
  calc
    |g r| ≤ c * r ^ 2 := hq r hr.1
    _ ≤ |c| * r ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hs2 (abs_nonneg c)
      linarith only [h]

lemma ntd_original_eq (g : ℝ → ℝ) (L : ℕ) :
    (2 / (L : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
      ((1 / (4 * Real.pi)) * ∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)) ^ 2 *
          g θ * Real.sin θ) =
    (1 / (8 * Real.pi ^ 2)) * (ntdN L / (L : ℝ)) *
      ∫ θ, ntdU L θ ^ 2 * (g θ / Real.sin (θ / 2) ^ 2) ∂ntdMeasure := by
  by_cases hL : L = 0
  · simp [hL]
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  rw [← ntd_interval, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ntd_ae] with r hr
  have hs := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hsh : 0 < Real.sin (r / 2) := by linarith [ntd_sin_lower r hr.1 hr.2, hr.1]
  have hN := ntdN_pos L
  simp only [ntdU, mul_pow, div_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hN.le]
  have hq : ntdQ L r = _ := ntdQ_eval L (Real.cos r)
  rw [hq]
  field_simp [hLr, Real.pi_ne_zero, hsh.ne', hN.ne']
  <;> ring

theorem main : ∀ (g : ℝ → ℝ) (c M η G : ℝ), Measurable g → 0 < η →
  (∀ θ, |g θ| ≤ M) → (∀ θ, 0 < θ → |g θ| ≤ c * θ ^ 2) →
  (∀ θ, Real.pi - η < θ → g θ = G) →
  Filter.Tendsto
    (fun L : ℕ => 2 / (L : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
      ((1 / (4 * Real.pi)) * ∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)) ^ 2 *
          g θ * Real.sin θ)
    Filter.atTop
    (nhds (1 / (8 * Real.pi ^ 3) * ∫ θ in (0 : ℝ)..Real.pi, g θ / Real.sin (θ / 2) ^ 2)) := by
  intro g c _ _ _ hg _ _ hq _
  let f := fun θ => g θ / Real.sin (θ / 2) ^ 2
  have hf : Measurable f := hg.div (by fun_prop)
  have hb : ∀ᵐ r ∂ntdMeasure, |f r| ≤ 16 * |c| := by
    filter_upwards [ntd_ae] with r hr
    exact ntd_weight_bound g c hq r hr
  have hnorm : Filter.Tendsto (fun L => ntdN L / (L : ℝ)) Filter.atTop (nhds 1) :=
    SphereLib.Slepian.Internal.TotalVariance.Normalize.t2_normalize_n_over_l_tendsto
  have h := (hnorm.const_mul (1 / (8 * Real.pi ^ 2))).mul (ntd_test f _ hf hb)
  have hl : 1 / (8 * Real.pi ^ 2) * 1 * (1 / Real.pi * ∫ θ, f θ ∂ntdMeasure) =
      1 / (8 * Real.pi ^ 3) * ∫ θ in (0 : ℝ)..Real.pi, g θ / Real.sin (θ / 2) ^ 2 := by
    rw [ntd_interval]
    change 1 / (8 * Real.pi ^ 2) * 1 * (1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, f θ) =
      1 / (8 * Real.pi ^ 3) * ∫ θ in (0 : ℝ)..Real.pi, f θ
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hl] at h
  exact h.congr' (Filter.Eventually.of_forall fun L => (ntd_original_eq g L).symm)


end SphereLib.Internal.Crossing.NorthPoleDiagonalLimit
