import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof

/-! The proof of `CarlemanMoments.SechIntegrable`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.SechIntegrable.Proof

theorem p098_kernel_integrable :
    MeasureTheory.Integrable
      (fun x : ℝ => 1 / (2 * Real.pi * Real.cosh (x / 2)))
      MeasureTheory.volume := by
  let f : ℝ → ℝ := fun x => 1 / (2 * Real.pi * Real.cosh (x / 2))
  let g : ℝ → ℝ := fun x =>
    (1 / (2 * Real.pi)) * (1 / Real.cosh (x / 4)) ^ 2
  have hg : MeasureTheory.Integrable g MeasureTheory.volume := by
    simpa [g] using
      SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof.sech_scaled_integrable.const_mul
        (1 / (2 * Real.pi))
  have hmeas0 : Measurable f := by
    change Measurable (fun x : ℝ => (1 : ℝ) / (2 * Real.pi * Real.cosh (x / 2)))
    exact measurable_const.div (by fun_prop [Real.continuous_cosh])
  have hmeas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume :=
    hmeas0.aestronglyMeasurable
  apply MeasureTheory.Integrable.mono' hg hmeas
  filter_upwards with x
  have hc0 := SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof.sech_half_bound (x / 2)
  have hc : 1 / Real.cosh (x / 2) ≤ (1 / Real.cosh (x / 4)) ^ 2 := by
    rw [show x / 2 / 2 = x / 4 by ring] at hc0
    exact hc0
  have hp : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  have hscale := mul_le_mul_of_nonneg_left hc hp
  have hrewrite : f x = (1 / (2 * Real.pi)) * (1 / Real.cosh (x / 2)) := by
    dsimp [f]
    field_simp [Real.pi_ne_zero, (Real.cosh_pos (x / 2)).ne']
  change ‖f x‖ ≤ g x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ f x)]
  calc
    f x = (1 / (2 * Real.pi)) * (1 / Real.cosh (x / 2)) := hrewrite
    _ ≤ (1 / (2 * Real.pi)) * (1 / Real.cosh (x / 4)) ^ 2 := hscale
    _ = g x := rfl

noncomputable def p098Sigmoid (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)
noncomputable def p098Logit (t : ℝ) : ℝ := Real.log (t / (1 - t))

noncomputable def p098BetaU (ξ : ℝ) : ℂ := (1 / 2 : ℂ) - Complex.I * (ξ : ℂ)
noncomputable def p098BetaV (ξ : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * (ξ : ℂ)

noncomputable def p098BetaRaw (ξ : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (p098BetaU ξ - 1) * (1 - (t : ℂ)) ^ (p098BetaV ξ - 1)

theorem p098_sigmoid_deriv (x : ℝ) :
    HasDerivAt p098Sigmoid (Real.exp x / (1 + Real.exp x) ^ 2) x := by
  have he : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hd : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp x) x := by
    simpa using he.const_add 1
  have hq := he.div hd (by positivity : 1 + Real.exp x ≠ 0)
  convert hq using 1 ; (try rfl) ; field_simp ; ring

theorem p098_sigmoid_image : p098Sigmoid '' Set.univ = Set.Ioo (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have he : 0 < Real.exp x := Real.exp_pos x
    constructor
    · exact div_pos he (by positivity)
    · apply (div_lt_one (by positivity)).2
      linarith
  · intro hy
    have hy0 : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    have hr : 0 < y / (1 - y) := div_pos hy0 (sub_pos.mpr hy1)
    refine ⟨Real.log (y / (1 - y)), Set.mem_univ _, ?_⟩
    dsimp [p098Sigmoid]
    rw [Real.exp_log hr]
    field_simp [ne_of_gt (sub_pos.mpr hy1)]
    ; ring

theorem p098_sigmoid_injective : Function.Injective p098Sigmoid := by
  intro x y h
  have heq : Real.exp x = Real.exp y := by
    dsimp [p098Sigmoid] at h
    field_simp [ne_of_gt (by positivity : 1 + Real.exp x > 0),
      ne_of_gt (by positivity : 1 + Real.exp y > 0)] at h
    nlinarith [h]
  exact Real.exp_injective heq

theorem p098_logit_deriv {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt p098Logit (1 / (t * (1 - t))) t := by
  change HasDerivAt (fun y : ℝ => Real.log (y / (1 - y))) _ _
  have hden : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
  have hsub0 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
    convert hsub0 using 1
    · ext y
      rfl
    · norm_num
  have hquot0 := (hasDerivAt_id t).div hsub hden
  have hquot : HasDerivAt (fun y : ℝ => y / (1 - y)) (1 / (1 - t) ^ 2) t := by
    convert hquot0 using 1
    · ext y
      rfl
    · norm_num [id_eq]
  have hpos : 0 < t / (1 - t) := div_pos ht.1 (sub_pos.mpr ht.2)
  have h := (Real.hasDerivAt_log (ne_of_gt hpos)).comp t hquot
  convert h using 1
  · ext y
    rfl
  · field_simp [ne_of_gt ht.1, hden]

theorem p098_sigmoid_logit (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    p098Sigmoid (p098Logit t) = t := by
  dsimp [p098Sigmoid, p098Logit]
  have hq : 0 < t / (1 - t) := div_pos ht.1 (sub_pos.mpr ht.2)
  rw [Real.exp_log hq]
  field_simp [ne_of_gt (sub_pos.mpr ht.2)]
  ring

theorem p098_logit_sigmoid (x : ℝ) : p098Logit (p098Sigmoid x) = x := by
  dsimp [p098Logit, p098Sigmoid]
  have he : 0 < Real.exp x := Real.exp_pos x
  have hratio : (Real.exp x / (1 + Real.exp x)) /
      (1 - Real.exp x / (1 + Real.exp x)) = Real.exp x := by
    field_simp [ne_of_gt (by positivity : 1 + Real.exp x > 0)]
    ; ring
  rw [hratio, Real.log_exp]

theorem p098_logit_image : p098Logit '' Set.Ioo (0 : ℝ) 1 = Set.univ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Set.mem_univ _
  · intro hy
    refine ⟨p098Sigmoid y, ?_, p098_logit_sigmoid y⟩
    have he : 0 < Real.exp y := Real.exp_pos y
    constructor
    · exact div_pos he (by positivity)
    · apply (div_lt_one (by positivity)).2
      linarith

theorem p098_logit_injOn : Set.InjOn p098Logit (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy h
  have h' := congrArg p098Sigmoid h
  rw [p098_sigmoid_logit x hx, p098_sigmoid_logit y hy] at h'
  exact h'

theorem p098_cosh_sigmoid (x : ℝ) :
    1 / Real.cosh (x / 2) =
      2 * Real.sqrt (p098Sigmoid x * (1 - p098Sigmoid x)) := by
  let q := Real.exp x
  have hq : q = Real.exp x := rfl
  have hqpos : 0 < q := by dsimp [q]; exact Real.exp_pos x
  have hsqrtpos : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  have hsqrtexp : Real.exp (x / 2) = Real.sqrt q := by
    have hsq : (Real.exp (x / 2)) ^ 2 = q := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hsqrt : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
    nlinarith [Real.exp_pos (x / 2)]
  have hcosh : Real.cosh (x / 2) = (1 + q) / (2 * Real.sqrt q) := by
    rw [Real.cosh_eq, Real.exp_neg, hsqrtexp]
    have hsqrt : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
    field_simp [ne_of_gt hsqrtpos]
    ; nlinarith [hsqrt]
  have ht : p098Sigmoid x ∈ Set.Ioo (0 : ℝ) 1 := by
    have hmem : p098Sigmoid x ∈ p098Sigmoid '' Set.univ :=
      Set.mem_image_of_mem p098Sigmoid (Set.mem_univ x)
    rw [p098_sigmoid_image] at hmem
    exact hmem
  have hp : 0 < p098Sigmoid x * (1 - p098Sigmoid x) :=
    mul_pos ht.1 (sub_pos.mpr ht.2)
  have hprod : p098Sigmoid x * (1 - p098Sigmoid x) = q / (1 + q) ^ 2 := by
    dsimp [p098Sigmoid]
    rw [show Real.exp x = q by rfl]
    field_simp [ne_of_gt (by positivity : 1 + q > 0)]
    ; ring
  have hlhs : (1 / Real.cosh (x / 2)) ^ 2 = 4 * (q / (1 + q) ^ 2) := by
    rw [hcosh]
    have hsqrt : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
    field_simp [ne_of_gt (by positivity : 1 + q > 0), ne_of_gt hsqrtpos]
    ; nlinarith [hsqrt]
  have hrhs : (2 * Real.sqrt (p098Sigmoid x * (1 - p098Sigmoid x))) ^ 2 =
      4 * (p098Sigmoid x * (1 - p098Sigmoid x)) := by
    calc
      _ = 4 * (Real.sqrt (p098Sigmoid x * (1 - p098Sigmoid x))) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hp.le]
  have hsq : (1 / Real.cosh (x / 2)) ^ 2 =
      (2 * Real.sqrt (p098Sigmoid x * (1 - p098Sigmoid x))) ^ 2 := by
    rw [hlhs, ← hprod, hrhs]
  have hp1 : 0 < 1 / Real.cosh (x / 2) := div_pos one_pos (Real.cosh_pos _)
  have hp2 : 0 < 2 * Real.sqrt (p098Sigmoid x * (1 - p098Sigmoid x)) := by positivity
  nlinarith [hsq]

theorem p098_beta_raw_identity (ξ t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    p098BetaRaw ξ t = Complex.exp ((↑(-ξ * p098Logit t) : ℂ) * Complex.I) *
      ((1 / Real.sqrt (t * (1 - t)) : ℝ) : ℂ) := by
  let A : ℝ := -(Real.log t + Real.log (1 - t)) / 2
  have hs : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hlog : Real.log (t * (1 - t)) = Real.log t + Real.log (1 - t) :=
    Real.log_mul ht.1.ne' (ne_of_gt (sub_pos.mpr ht.2))
  have hamp : Real.exp A = 1 / Real.sqrt (t * (1 - t)) := by
    have hpos1 : 0 < Real.exp A := Real.exp_pos A
    have hpos2 : 0 < 1 / Real.sqrt (t * (1 - t)) :=
      div_pos one_pos (Real.sqrt_pos.2 hs)
    have hsqrt : Real.sqrt (t * (1 - t)) ^ 2 = t * (1 - t) := Real.sq_sqrt hs.le
    have hAA : A + A = -Real.log (t * (1 - t)) := by
      dsimp [A]
      rw [hlog]
      ring
    have hsq : (Real.exp A) ^ 2 = (1 / Real.sqrt (t * (1 - t))) ^ 2 := by
      calc
        (Real.exp A) ^ 2 = Real.exp (A + A) := by rw [pow_two, ← Real.exp_add]
        _ = Real.exp (-Real.log (t * (1 - t))) := by rw [hAA]
        _ = ((Real.exp (Real.log (t * (1 - t))) : ℝ)⁻¹) := by rw [Real.exp_neg]
        _ = (t * (1 - t))⁻¹ := by rw [Real.exp_log hs]
        _ = (1 / Real.sqrt (t * (1 - t))) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt hs.le]
          simp
    nlinarith [hsq]
  have hlogit : p098Logit t = Real.log t - Real.log (1 - t) := by
    dsimp [p098Logit]
    rw [Real.log_div ht.1.ne' (ne_of_gt (sub_pos.mpr ht.2))]
  have hsum : Complex.log (t : ℂ) * (p098BetaU ξ - 1) +
      Complex.log ((1 - t : ℝ) : ℂ) * (p098BetaV ξ - 1) =
      (A : ℂ) + (↑(-ξ * p098Logit t) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_log ht.1.le,
      ← Complex.ofReal_log (sub_nonneg.mpr ht.2.le)]
    dsimp [p098BetaU, p098BetaV, A]
    rw [hlogit]
    push_cast
    ring
  unfold p098BetaRaw
  have hbase : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  rw [hbase]
  have hcpow1 := Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr ht.1.ne') (p098BetaU ξ - 1)
  have hcpow2 := Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt (sub_pos.mpr ht.2))))
    (p098BetaV ξ - 1)
  have hcpow2' : ((1 - t : ℝ) : ℂ) ^ (p098BetaV ξ - 1) =
      Complex.exp (Complex.log ((1 - t : ℝ) : ℂ) * (p098BetaV ξ - 1)) := by
    simpa using hcpow2
  rw [hcpow1, hcpow2']
  rw [← Complex.exp_add, hsum, Complex.exp_add, ← Complex.ofReal_exp, hamp]
  ring

theorem p098_change_point (ξ x : ℝ) :
    ((Real.exp x / (1 + Real.exp x) ^ 2 : ℝ) : ℂ) * p098BetaRaw ξ (p098Sigmoid x) =
      (Real.pi : ℂ) * Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
        ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ) := by
  let t := p098Sigmoid x
  let p := t * (1 - t)
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [t]
    have hmem : p098Sigmoid x ∈ p098Sigmoid '' Set.univ :=
      Set.mem_image_of_mem p098Sigmoid (Set.mem_univ x)
    rw [p098_sigmoid_image] at hmem
    exact hmem
  have hp : 0 < p := by
    dsimp [p]
    exact mul_pos ht.1 (sub_pos.mpr ht.2)
  have hraw := p098_beta_raw_identity ξ t ht
  rw [p098_logit_sigmoid x] at hraw
  have hraw' : p098BetaRaw ξ t = Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
      ((1 / Real.sqrt p : ℝ) : ℂ) := by
    simpa only [p] using hraw
  have hder : Real.exp x / (1 + Real.exp x) ^ 2 = p := by
    dsimp [p, t, p098Sigmoid]
    field_simp [ne_of_gt (by positivity : 1 + Real.exp x > 0)]
    ; ring
  have hcancel :
      (Real.exp x / (1 + Real.exp x) ^ 2) * (1 / Real.sqrt p) = Real.sqrt p := by
    calc
      _ = p / Real.sqrt p := by rw [hder]; simp [div_eq_mul_inv]
      _ = Real.sqrt p := by
        have hsqrt2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
        calc
          p / Real.sqrt p = (Real.sqrt p) ^ 2 / Real.sqrt p := by rw [hsqrt2]
          _ = Real.sqrt p := by field_simp [ne_of_gt (Real.sqrt_pos.2 hp)]
  have hsech := p098_cosh_sigmoid x
  have hkernel : Real.pi * (1 / (2 * Real.pi * Real.cosh (x / 2))) = Real.sqrt p := by
    have hsec : 1 / Real.cosh (x / 2) = 2 * Real.sqrt p := by
      simpa [p, t] using hsech
    calc
      _ = (1 / 2) * (1 / Real.cosh (x / 2)) := by
        field_simp [Real.pi_ne_zero, (Real.cosh_pos (x / 2)).ne']
      _ = Real.sqrt p := by rw [hsec]; ring
  calc
    _ = Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
        ((Real.exp x / (1 + Real.exp x) ^ 2 * (1 / Real.sqrt p) : ℝ) : ℂ) := by
      rw [hraw']
      push_cast
      ring
    _ = Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) * (Real.sqrt p : ℂ) := by
      rw [hcancel]
    _ = Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
        ((Real.pi * (1 / (2 * Real.pi * Real.cosh (x / 2))) : ℝ) : ℂ) := by
      rw [hkernel]
    _ = (Real.pi : ℂ) * Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
        ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ) := by
      push_cast
      ring

theorem p098_sine_gamma (ξ : ℝ) :
    Complex.sin ((Real.pi : ℂ) * p098BetaU ξ) = (Real.cosh (Real.pi * ξ) : ℂ) := by
  have harg : (Real.pi : ℂ) * p098BetaU ξ =
      (Real.pi : ℂ) / 2 - Complex.I * (Real.pi * ξ : ℝ) := by
    dsimp [p098BetaU]
    push_cast
    ring
  rw [harg, Complex.sin_pi_div_two_sub]
  simpa [Complex.ofReal_mul, Complex.ofReal_cosh, mul_comm, mul_left_comm, mul_assoc] using
    Complex.cos_mul_I (Real.pi * ξ)

theorem p098_fourier_beta (ξ : ℝ) :
    Complex.betaIntegral (p098BetaU ξ) (p098BetaV ξ) =
      (Real.pi : ℂ) * (∫ x : ℝ,
        Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
          ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)) := by
  have hset : (∫ t in Set.Ioo (0 : ℝ) 1, p098BetaRaw ξ t) =
      Complex.betaIntegral (p098BetaU ξ) (p098BetaV ξ) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    rfl
  have himage : (∫ t in p098Sigmoid '' Set.univ, p098BetaRaw ξ t) =
      ∫ x in Set.univ, |Real.exp x / (1 + Real.exp x) ^ 2| •
        p098BetaRaw ξ (p098Sigmoid x) := by
    exact MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.univ) MeasurableSet.univ
      (fun x hx => (p098_sigmoid_deriv x).hasDerivWithinAt)
      (p098_sigmoid_injective.injOn) (p098BetaRaw ξ)
  have hchange : Complex.betaIntegral (p098BetaU ξ) (p098BetaV ξ) =
      ∫ x : ℝ, ((Real.exp x / (1 + Real.exp x) ^ 2 : ℝ) : ℂ) *
        p098BetaRaw ξ (p098Sigmoid x) := by
    calc
      Complex.betaIntegral (p098BetaU ξ) (p098BetaV ξ) =
          ∫ t in Set.Ioo (0 : ℝ) 1, p098BetaRaw ξ t := hset.symm
      _ = ∫ t in p098Sigmoid '' Set.univ, p098BetaRaw ξ t := by
        rw [p098_sigmoid_image]
      _ = ∫ x : ℝ, ((Real.exp x / (1 + Real.exp x) ^ 2 : ℝ) : ℂ) *
          p098BetaRaw ξ (p098Sigmoid x) := by
        calc
          _ = ∫ x in Set.univ, |Real.exp x / (1 + Real.exp x) ^ 2| •
              p098BetaRaw ξ (p098Sigmoid x) := himage
          _ = ∫ x : ℝ, ((Real.exp x / (1 + Real.exp x) ^ 2 : ℝ) : ℂ) *
              p098BetaRaw ξ (p098Sigmoid x) := by
            rw [MeasureTheory.setIntegral_univ]
            apply MeasureTheory.integral_congr_ae
            filter_upwards with x
            have hd : 0 < Real.exp x / (1 + Real.exp x) ^ 2 := by positivity
            rw [abs_of_pos hd]
            simp
  calc
    Complex.betaIntegral (p098BetaU ξ) (p098BetaV ξ) =
        ∫ x : ℝ, ((Real.exp x / (1 + Real.exp x) ^ 2 : ℝ) : ℂ) *
          p098BetaRaw ξ (p098Sigmoid x) := hchange
    _ = ∫ x : ℝ, (Real.pi : ℂ) *
        (Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
          ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      simpa [mul_assoc] using p098_change_point ξ x
    _ = (Real.pi : ℂ) * (∫ x : ℝ,
        Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
          ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)) := by
      rw [MeasureTheory.integral_const_mul]

theorem main :
    MeasureTheory.Integrable
        (fun x : ℝ => 1 / (2 * Real.pi * Real.cosh (x / 2)))
        MeasureTheory.volume ∧
      ∀ ξ : ℝ,
        (∫ x : ℝ,
          Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
            ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)) =
          ((1 / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := by
  constructor
  · exact p098_kernel_integrable
  · intro ξ
    have hu : 0 < (p098BetaU ξ).re := by simp [p098BetaU]
    have hv : 0 < (p098BetaV ξ).re := by simp [p098BetaV]
    have huv : p098BetaU ξ + p098BetaV ξ = 1 := by
      dsimp [p098BetaU, p098BetaV]
      ring
    have hv' : p098BetaV ξ = 1 - p098BetaU ξ := by
      calc
        p098BetaV ξ = (p098BetaU ξ + p098BetaV ξ) - p098BetaU ξ := by ring
        _ = 1 - p098BetaU ξ := by rw [huv]
    have hreflect : Complex.Gamma (p098BetaU ξ) * Complex.Gamma (p098BetaV ξ) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * p098BetaU ξ) := by
      rw [hv']
      exact Complex.Gamma_mul_Gamma_one_sub (p098BetaU ξ)
    have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (p098BetaU ξ)
      (p098BetaV ξ) hu hv
    have hbetaValue : Complex.betaIntegral (p098BetaU ξ) (p098BetaV ξ) =
        (Real.pi : ℂ) / (Real.cosh (Real.pi * ξ) : ℂ) := by
      rw [hbeta, huv, Complex.Gamma_one, div_one, hreflect,
        p098_sine_gamma ξ]
    have hmul : (Real.pi : ℂ) * (∫ x : ℝ,
        Complex.exp ((↑(-ξ * x) : ℂ) * Complex.I) *
          ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)) =
        (Real.pi : ℂ) *
          ((1 / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := by
      rw [← p098_fourier_beta ξ, hbetaValue]
      rw [Complex.ofReal_div, Complex.ofReal_one]
      simp [div_eq_mul_inv]
    apply (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact hmul


end SphereLib.Analysis.Internal.CarlemanMoments.SechIntegrable.Proof
