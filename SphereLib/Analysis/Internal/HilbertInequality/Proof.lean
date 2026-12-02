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
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals

/-! The proof of `HilbertInequality`. -/

namespace SphereLib.Analysis.Internal.HilbertInequality.Proof

theorem row_interval_integrable (u R : ℝ) (hu : 0 < u) (hR : 0 ≤ R) :
    IntervalIntegrable (fun w : ℝ => Real.sqrt (u / w) / (Real.pi * (u + w)))
      MeasureTheory.volume 0 R := by
  have hmin : min (0:ℝ) (Real.sqrt R) = 0 := min_eq_left (Real.sqrt_nonneg R)
  have hmax : max (0:ℝ) (Real.sqrt R) = Real.sqrt R := max_eq_right (Real.sqrt_nonneg R)
  have hf : ContinuousOn (fun x : ℝ => x ^ 2) (Set.uIcc 0 (Real.sqrt R)) := by fun_prop
  have hff' : ∀ x ∈ Set.Ioo (min (0:ℝ) (Real.sqrt R)) (max (0:ℝ) (Real.sqrt R)),
      HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    intro x hx
    simpa using (hasDerivAt_pow 2 x)
  have hf' : ∀ x ∈ Set.Ioo (min (0:ℝ) (Real.sqrt R)) (max (0:ℝ) (Real.sqrt R)), 0 ≤ 2 * x := by
    intro x hx
    rw [hmin, hmax] at hx
    have hx1 : 0 < x := (Set.mem_Ioo.mp hx).1
    nlinarith
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (a := 0)
    (b := Real.sqrt R) (f := fun x : ℝ => x ^ 2) (f' := fun x : ℝ => 2 * x)
    (g := fun w => Real.sqrt (u / w) / (Real.pi * (u + w))) hf hff' hf'
  have h0 : ((0:ℝ) ^ (2 : ℕ)) = 0 := by norm_num
  have h1 : ((Real.sqrt R) ^ (2 : ℕ)) = R := by simpa using (Real.sq_sqrt hR)
  rw [h0, h1] at hiff
  refine hiff.1 ?_
  have hcomp : Set.EqOn
      (fun x : ℝ => 2 * Real.sqrt u / (Real.pi * (u + x ^ 2)))
      (fun x : ℝ => ((fun w => Real.sqrt (u / w) / (Real.pi * (u + w))) (x ^ 2)) * (2 * x))
      (Set.uIoo 0 (Real.sqrt R)) := by
    intro x hx
    have hlt : min (0:ℝ) (Real.sqrt R) < x := (Set.mem_Ioo.mp hx).1
    rw [hmin] at hlt
    have hx0 : 0 < x := hlt
    have hsq : Real.sqrt (u / x ^ 2) = Real.sqrt u / x := by
      rw [Real.sqrt_div' _ (sq_nonneg x), Real.sqrt_sq (le_of_lt hx0)]
    show 2 * Real.sqrt u / (Real.pi * (u + x ^ 2))
        = Real.sqrt (u / x ^ 2) / (Real.pi * (u + x ^ 2)) * (2 * x)
    rw [hsq]
    have hxne : x ≠ 0 := ne_of_gt hx0
    have hd : u + x ^ 2 ≠ 0 := by positivity
    field_simp [hd, hxne]
  refine IntervalIntegrable.congr_uIoo ?_ hcomp
  have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt u / (Real.pi * (u + x ^ 2))) := by
    apply Continuous.div
    · exact continuous_const
    · fun_prop
    · intro x
      positivity
  exact Continuous.intervalIntegrable hcont 0 (Real.sqrt R)

theorem row_bound (u R : ℝ) (hu : 0 < u) (hR : 0 < R) :
    ∫ w in Set.Ioo 0 R, Real.sqrt (u / w) / (Real.pi * (u + w)) ≤ 1 := by
  have hp := SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals.main R R u u hR hR hu hu
  have hle : (∫ w in (0:ℝ)..R, Real.sqrt (u / w) / (Real.pi * (u + w))) ≤ 1 := hp.2.2.1
  have hset : ∫ w in Set.Ioo 0 R, Real.sqrt (u / w) / (Real.pi * (u + w))
      = ∫ w in Set.Ioc 0 R, Real.sqrt (u / w) / (Real.pi * (u + w)) := by
    rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  have hset2 : ∫ w in Set.Ioc 0 R, Real.sqrt (u / w) / (Real.pi * (u + w))
      = ∫ w in (0:ℝ)..R, Real.sqrt (u / w) / (Real.pi * (u + w)) :=
    (intervalIntegral.integral_of_le (le_of_lt hR)).symm
  rw [hset, hset2]
  exact hle

theorem row_integrableOn (u R : ℝ) (hu : 0 < u) (hR : 0 ≤ R) :
    MeasureTheory.IntegrableOn (fun w : ℝ => Real.sqrt (u / w) / (Real.pi * (u + w)))
      (Set.Ioo 0 R) MeasureTheory.volume := by
  have hiio := row_interval_integrable u R hu hR
  have hioc : MeasureTheory.IntegrableOn (fun w : ℝ => Real.sqrt (u / w) / (Real.pi * (u + w)))
      (Set.Ioc 0 R) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hiio
  exact MeasureTheory.IntegrableOn.congr_set_ae hioc MeasureTheory.Ioo_ae_eq_Ioc

theorem two_mul_le (a b t w K : ℝ) (hK : 0 ≤ K) (ht : 0 < t) (hw : 0 < w) :
    |a| * K * |b| ≤ (t / 2) * (a ^ 2 * (K * w)) + (1 / (2 * t)) * (b ^ 2 * (K / w)) := by
  have h2 : 2 * (t * w) * (|a| * |b|) ≤ (t * w) ^ 2 * a ^ 2 + b ^ 2 := by
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (t * w * |a| - |b|)]
  have h3 : 0 < t * w := mul_pos ht hw
  have h4 : |a| * |b| ≤ (t * w / 2) * a ^ 2 + (1 / (2 * (t * w))) * b ^ 2 := by
    have hdiv : (2 * (t * w) * (|a| * |b|)) / (2 * t * w)
        ≤ ((t * w) ^ 2 * a ^ 2 + b ^ 2) / (2 * t * w) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h5 : (2 * (t * w) * (|a| * |b|)) / (2 * t * w) = |a| * |b| := by
      field_simp [h3.ne'] <;> try ring
    have h6 : ((t * w) ^ 2 * a ^ 2 + b ^ 2) / (2 * t * w)
        = (t * w / 2) * a ^ 2 + (1 / (2 * (t * w))) * b ^ 2 := by
      field_simp [h3.ne'] <;> try ring
    rw [h5, h6] at hdiv
    exact hdiv
  have h5 : |a| * |b| * K ≤ ((t * w / 2) * a ^ 2 + (1 / (2 * (t * w))) * b ^ 2) * K :=
    mul_le_mul_of_nonneg_right h4 hK
  have h6 : (t / 2) * (a ^ 2 * (K * w)) + (1 / (2 * t)) * (b ^ 2 * (K / w))
      = ((t * w / 2) * a ^ 2 + (1 / (2 * (t * w))) * b ^ 2) * K := by
    field_simp [h3.ne', ht.ne', hw.ne'] <;> try ring
  have h7 : |a| * K * |b| = |a| * |b| * K := by ring
  rw [h7, h6]
  exact h5

theorem conv_row (u v : ℝ) :
    (1 / (Real.pi * (u + v))) * Real.sqrt (u / v) = Real.sqrt (u / v) / (Real.pi * (u + v)) := by
  field_simp

theorem conv_col (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (1 / (Real.pi * (u + v))) / Real.sqrt (u / v) = Real.sqrt (v / u) / (Real.pi * (v + u)) := by
  have key : Real.sqrt (u / v) * Real.sqrt (v / u) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg (le_of_lt hu) (le_of_lt hv))]
    have huv : u / v * (v / u) = 1 := by field_simp [hu.ne', hv.ne']
    rw [huv, Real.sqrt_one]
  have hs : (Real.sqrt (u / v))⁻¹ = Real.sqrt (v / u) :=
    (eq_inv_of_mul_eq_one_right key).symm
  rw [div_eq_mul_inv, hs, add_comm u v]
  field_simp

theorem lintegral_ofReal_eq (f : ℝ → ℝ) (s : Set ℝ)
    (hs : MeasurableSet s)
    (hf : MeasureTheory.IntegrableOn f s MeasureTheory.volume)
    (hnn : ∀ x ∈ s, 0 ≤ f x) :
    ∫⁻ x in s, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in s, f x) := by
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict s] f :=
    MeasureTheory.ae_restrict_of_forall_mem hs hnn
  have haesm : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict s) :=
    hf.aestronglyMeasurable
  have heq : ∫ x in s, f x = (∫⁻ x in s, ENNReal.ofReal (f x)).toReal :=
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg haesm
  have hfi : MeasureTheory.HasFiniteIntegral f (MeasureTheory.volume.restrict s) :=
    hf.hasFiniteIntegral
  rw [MeasureTheory.hasFiniteIntegral_iff_enorm] at hfi
  have hcongr : (fun x : ℝ => ‖f x‖ₑ) =ᵐ[MeasureTheory.volume.restrict s]
      (fun x : ℝ => ENNReal.ofReal (f x)) := by
    filter_upwards [hnonneg] with x hx
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hx]
  have hfin : ∫⁻ x in s, ENNReal.ofReal (f x) < ⊤ := by
    rw [← MeasureTheory.lintegral_congr_ae hcongr]
    exact hfi
  have h2 : ENNReal.ofReal ((∫⁻ x in s, ENNReal.ofReal (f x)).toReal)
      = ∫⁻ x in s, ENNReal.ofReal (f x) := ENNReal.ofReal_toReal hfin.ne
  rw [← heq] at h2
  exact h2.symm

theorem lintegral_uncurry (F : ℝ → ℝ → ℝ) (s t : Set ℝ)
    (hmeas : AEMeasurable (Function.uncurry F)
      ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t))) :
    ∫⁻ p in s ×ˢ t, ENNReal.ofReal (F p.1 p.2)
      = ∫⁻ x in s, ∫⁻ y in t, ENNReal.ofReal (F x y) := by
  have hprod : MeasureTheory.volume.restrict (s ×ˢ t)
      = (MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t) := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
  rw [hprod]
  have hmeas2 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (F p.1 p.2))
      ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) := by
    have hmid : AEMeasurable (fun p : ℝ × ℝ => Real.toNNReal (F p.1 p.2))
        ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) :=
      Measurable.comp_aemeasurable (g := Real.toNNReal) (by fun_prop) hmeas
    exact Measurable.comp_aemeasurable (g := ENNReal.ofNNReal) (by fun_prop) hmid
  have hton := MeasureTheory.lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (F p.1 p.2)) hmeas2
  simpa using hton

theorem lintegral_uncurry_symm (F : ℝ → ℝ → ℝ) (s t : Set ℝ)
    (hmeas : AEMeasurable (Function.uncurry F)
      ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t))) :
    ∫⁻ p in s ×ˢ t, ENNReal.ofReal (F p.1 p.2)
      = ∫⁻ y in t, ∫⁻ x in s, ENNReal.ofReal (F x y) := by
  have hprod : MeasureTheory.volume.restrict (s ×ˢ t)
      = (MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t) := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
  rw [hprod]
  have hmeas2 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (F p.1 p.2))
      ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) := by
    have hmid : AEMeasurable (fun p : ℝ × ℝ => Real.toNNReal (F p.1 p.2))
        ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) :=
      Measurable.comp_aemeasurable (g := Real.toNNReal) (by fun_prop) hmeas
    exact Measurable.comp_aemeasurable (g := ENNReal.ofNNReal) (by fun_prop) hmid
  have hton := MeasureTheory.lintegral_prod_symm (fun p : ℝ × ℝ => ENNReal.ofReal (F p.1 p.2)) hmeas2
  simpa using hton

theorem row_aemeasurable (R₁ R₂ : ℝ) :
    AEMeasurable (Function.uncurry
      (fun u v : ℝ => Real.sqrt (u / v) / (Real.pi * (u + v))))
      ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) := by
  have hm : Measurable (Function.uncurry (fun u v : ℝ => Real.sqrt (u / v) / (Real.pi * (u + v)))) := by
    fun_prop
  exact hm.aestronglyMeasurable.aemeasurable

theorem col_aemeasurable (R₁ R₂ : ℝ) :
    AEMeasurable (Function.uncurry
      (fun u v : ℝ => Real.sqrt (v / u) / (Real.pi * (v + u))))
      ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) := by
  have hm : Measurable (Function.uncurry (fun u v : ℝ => Real.sqrt (v / u) / (Real.pi * (v + u)))) := by
    fun_prop
  exact hm.aestronglyMeasurable.aemeasurable

theorem lintegral_row_bound (f : ℝ → ℝ) (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hf : MeasureTheory.IntegrableOn f (Set.Ioo 0 R₁) MeasureTheory.volume)
    (hnn : ∀ x ∈ Set.Ioo 0 R₁, 0 ≤ f x) :
    ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal (f p.1 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
      ≤ ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, f x) := by
  have hmeas : AEMeasurable (Function.uncurry
      (fun u v : ℝ => f u * (Real.sqrt (u / v) / (Real.pi * (u + v)))))
      ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) := by
    have h1 : MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × ℝ => f p.1)
        ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
          (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_fst
    have h2 := row_aemeasurable R₁ R₂
    refine MeasureTheory.AEStronglyMeasurable.aemeasurable ?_
    exact MeasureTheory.AEStronglyMeasurable.mul h1 h2.aestronglyMeasurable
  have hsplit := lintegral_uncurry (fun u v : ℝ => f u * (Real.sqrt (u / v) / (Real.pi * (u + v))))
    (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) hmeas
  rw [hsplit]
  have hinner : ∀ x ∈ Set.Ioo 0 R₁,
      ∫⁻ y in Set.Ioo 0 R₂, ENNReal.ofReal (f x * (Real.sqrt (x / y) / (Real.pi * (x + y))))
        = ENNReal.ofReal (f x) *
            ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, Real.sqrt (x / y) / (Real.pi * (x + y))) := by
    intro x hx
    have hsp : ∀ y ∈ Set.Ioo 0 R₂,
        ENNReal.ofReal (f x * (Real.sqrt (x / y) / (Real.pi * (x + y))))
          = ENNReal.ofReal (f x) * ENNReal.ofReal (Real.sqrt (x / y) / (Real.pi * (x + y))) := by
      intro y hy
      exact ENNReal.ofReal_mul (hnn x hx)
    have h1 : ∫⁻ y in Set.Ioo 0 R₂, ENNReal.ofReal (f x * (Real.sqrt (x / y) / (Real.pi * (x + y))))
        = ∫⁻ y in Set.Ioo 0 R₂, ENNReal.ofReal (f x) *
            ENNReal.ofReal (Real.sqrt (x / y) / (Real.pi * (x + y))) :=
      MeasureTheory.lintegral_congr_ae
        (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun y hy => hsp y hy))
    rw [h1, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_ofReal_eq (fun w : ℝ => Real.sqrt (x / w) / (Real.pi * (x + w)))
      (Set.Ioo 0 R₂) (by measurability) (row_integrableOn x R₂ hx.1 (le_of_lt hR₂))
      (fun y hy => div_nonneg (Real.sqrt_nonneg _)
        (le_of_lt (mul_pos Real.pi_pos (add_pos hx.1 hy.1))))]
  have hconv : (fun x : ℝ => ∫⁻ y in Set.Ioo 0 R₂,
        ENNReal.ofReal (f x * (Real.sqrt (x / y) / (Real.pi * (x + y)))))
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 R₁)]
      (fun x : ℝ => ENNReal.ofReal (f x) *
        ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, Real.sqrt (x / y) / (Real.pi * (x + y)))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with x hx
    exact hinner x hx
  rw [MeasureTheory.lintegral_congr_ae hconv]
  have hmono : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo 0 R₁)),
      ENNReal.ofReal (f x) *
          ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, Real.sqrt (x / y) / (Real.pi * (x + y)))
        ≤ ENNReal.ofReal (f x) * 1 := by
    filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with x hx
    have hle : ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, Real.sqrt (x / y) / (Real.pi * (x + y))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (row_bound x R₂ hx.1 hR₂)
    exact mul_le_mul_of_nonneg_left hle bot_le
  have h2 : ∫⁻ x in Set.Ioo 0 R₁, ENNReal.ofReal (f x) *
        ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, Real.sqrt (x / y) / (Real.pi * (x + y)))
      ≤ ∫⁻ x in Set.Ioo 0 R₁, ENNReal.ofReal (f x) * 1 :=
    MeasureTheory.lintegral_mono_ae hmono
  refine le_trans h2 ?_
  have h3 : ∫⁻ x in Set.Ioo 0 R₁, ENNReal.ofReal (f x) * 1
      = ∫⁻ x in Set.Ioo 0 R₁, ENNReal.ofReal (f x) := by
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards with x
    rw [mul_one]
  rw [h3]
  exact (lintegral_ofReal_eq f (Set.Ioo 0 R₁) (by measurability) hf hnn).le

theorem lintegral_col_bound (g : ℝ → ℝ) (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hg : MeasureTheory.IntegrableOn g (Set.Ioo 0 R₂) MeasureTheory.volume)
    (hnn : ∀ y ∈ Set.Ioo 0 R₂, 0 ≤ g y) :
    ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal (g p.2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1))))
      ≤ ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, g y) := by
  have hmeas : AEMeasurable (Function.uncurry
      (fun u v : ℝ => g v * (Real.sqrt (v / u) / (Real.pi * (v + u)))))
      ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) := by
    have h1 : MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × ℝ => g p.2)
        ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
          (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_snd
    have h2 := col_aemeasurable R₁ R₂
    refine MeasureTheory.AEStronglyMeasurable.aemeasurable ?_
    exact MeasureTheory.AEStronglyMeasurable.mul h1 h2.aestronglyMeasurable
  have hsplit := lintegral_uncurry_symm (fun u v : ℝ => g v * (Real.sqrt (v / u) / (Real.pi * (v + u))))
    (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) hmeas
  rw [hsplit]
  have hinner : ∀ y ∈ Set.Ioo 0 R₂,
      ∫⁻ x in Set.Ioo 0 R₁, ENNReal.ofReal (g y * (Real.sqrt (y / x) / (Real.pi * (y + x))))
        = ENNReal.ofReal (g y) *
            ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, Real.sqrt (y / x) / (Real.pi * (y + x))) := by
    intro y hy
    have hsp : ∀ x ∈ Set.Ioo 0 R₁,
        ENNReal.ofReal (g y * (Real.sqrt (y / x) / (Real.pi * (y + x))))
          = ENNReal.ofReal (g y) * ENNReal.ofReal (Real.sqrt (y / x) / (Real.pi * (y + x))) := by
      intro x hx
      exact ENNReal.ofReal_mul (hnn y hy)
    have h1 : ∫⁻ x in Set.Ioo 0 R₁, ENNReal.ofReal (g y * (Real.sqrt (y / x) / (Real.pi * (y + x))))
        = ∫⁻ x in Set.Ioo 0 R₁, ENNReal.ofReal (g y) *
            ENNReal.ofReal (Real.sqrt (y / x) / (Real.pi * (y + x))) :=
      MeasureTheory.lintegral_congr_ae
        (MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun x hx => hsp x hx))
    rw [h1, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_ofReal_eq (fun w : ℝ => Real.sqrt (y / w) / (Real.pi * (y + w)))
      (Set.Ioo 0 R₁) (by measurability) (row_integrableOn y R₁ hy.1 (le_of_lt hR₁))
      (fun x hx => div_nonneg (Real.sqrt_nonneg _)
        (le_of_lt (mul_pos Real.pi_pos (add_pos hy.1 hx.1))))]
  have hconv : (fun y : ℝ => ∫⁻ x in Set.Ioo 0 R₁,
        ENNReal.ofReal (g y * (Real.sqrt (y / x) / (Real.pi * (y + x)))))
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 R₂)]
      (fun y : ℝ => ENNReal.ofReal (g y) *
        ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, Real.sqrt (y / x) / (Real.pi * (y + x)))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with y hy
    exact hinner y hy
  rw [MeasureTheory.lintegral_congr_ae hconv]
  have hmono : ∀ᵐ y ∂(MeasureTheory.volume.restrict (Set.Ioo 0 R₂)),
      ENNReal.ofReal (g y) *
          ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, Real.sqrt (y / x) / (Real.pi * (y + x)))
        ≤ ENNReal.ofReal (g y) * 1 := by
    filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with y hy
    have hle : ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, Real.sqrt (y / x) / (Real.pi * (y + x))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (row_bound y R₁ hy.1 hR₁)
    exact mul_le_mul_of_nonneg_left hle bot_le
  have h2 : ∫⁻ y in Set.Ioo 0 R₂, ENNReal.ofReal (g y) *
        ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, Real.sqrt (y / x) / (Real.pi * (y + x)))
      ≤ ∫⁻ y in Set.Ioo 0 R₂, ENNReal.ofReal (g y) * 1 :=
    MeasureTheory.lintegral_mono_ae hmono
  refine le_trans h2 ?_
  have h3 : ∫⁻ y in Set.Ioo 0 R₂, ENNReal.ofReal (g y) * 1
      = ∫⁻ y in Set.Ioo 0 R₂, ENNReal.ofReal (g y) := by
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards with y
    rw [mul_one]
  rw [h3]
  exact (lintegral_ofReal_eq g (Set.Ioo 0 R₂) (by measurability) hg hnn).le

theorem sqrt_le_of_forall (I A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ τ : ℝ, 0 < τ → 2 * I * τ ≤ τ ^ 2 * A + B) :
    I ≤ Real.sqrt A * Real.sqrt B := by
  by_cases hIpos : 0 < I
  · by_cases hA0 : A = 0
    · have hτpos : (0:ℝ) < B / I + 1 := by positivity
      have h2 := h (B / I + 1) hτpos
      rw [hA0] at h2
      have h3 : 2 * I * (B / I + 1) = 2 * B + 2 * I := by
        field_simp [ne_of_gt hIpos] <;> try ring
      rw [h3] at h2
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h2 := h (I / A) (div_pos hIpos hApos)
      have h3 : 2 * I ^ 2 ≤ I ^ 2 + A * B := by
        have h4 : A * (2 * I * (I / A)) ≤ A * ((I / A) ^ 2 * A + B) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hApos)
        have h5 : A * (2 * I * (I / A)) = 2 * I ^ 2 := by
          field_simp [hApos.ne'] <;> try ring
        have h6 : A * ((I / A) ^ 2 * A + B) = I ^ 2 + A * B := by
          field_simp [hApos.ne'] <;> try ring
        rw [h5, h6] at h4
        exact h4
      have h7 : I ^ 2 ≤ A * B := by linarith
      have h8 : I ≤ Real.sqrt (A * B) := Real.le_sqrt_of_sq_le h7
      rw [Real.sqrt_mul hA B] at h8
      exact h8
  · have hI : I ≤ 0 := by
      by_contra hc
      exact hIpos (by linarith)
    have hnn : (0:ℝ) ≤ Real.sqrt A * Real.sqrt B :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith

theorem main : ∀ R₁ R₂ : ℝ, 0 < R₁ → 0 < R₂ →
    SphereLib.Analysis.FormBound (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) (fun u v => 1 / (Real.pi * (u + v))) 1 := by
  intro R₁ R₂ hR₁ hR₂
  intro f g hf hg
  have hbeta : (fun p : ℝ × ℝ => f p.1 * (fun u v : ℝ => 1 / (Real.pi * (u + v))) p.1 p.2 * g p.2)
      = (fun p : ℝ × ℝ => f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2) := rfl
  rw [hbeta]
  have hfsq : MeasureTheory.IntegrableOn (fun x : ℝ => f x ^ 2) (Set.Ioo 0 R₁)
      MeasureTheory.volume := MeasureTheory.MemLp.integrable_sq hf
  have hgsq : MeasureTheory.IntegrableOn (fun y : ℝ => g y ^ 2) (Set.Ioo 0 R₂)
      MeasureTheory.volume := MeasureTheory.MemLp.integrable_sq hg
  have hbound : ∀ τ : ℝ, 0 < τ →
      ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
        ≤ (τ / 2) * (∫ x in Set.Ioo 0 R₁, f x ^ 2)
          + (1 / (2 * τ)) * (∫ y in Set.Ioo 0 R₂, g y ^ 2) := by
    intro τ hτ
    have ham : ∀ p : ℝ × ℝ, p ∈ Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂ →
        |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
          ≤ (τ / 2) * (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
            + (1 / (2 * τ)) * (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1)))) := by
      intro p hp
      have hp1 : 0 < p.1 := (Set.mem_prod.mp hp).1.1
      have hp2 : 0 < p.2 := (Set.mem_prod.mp hp).2.1
      have hK : 0 < 1 / (Real.pi * (p.1 + p.2)) := by positivity
      have habs : |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
          = |f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2| := by
        rw [abs_mul, abs_mul, abs_of_pos hK]
      rw [habs]
      have htwo := two_mul_le (f p.1) (g p.2) τ (Real.sqrt (p.1 / p.2))
        (1 / (Real.pi * (p.1 + p.2))) (le_of_lt hK) hτ
        (Real.sqrt_pos.mpr (div_pos hp1 hp2))
      rw [conv_row p.1 p.2, conv_col p.1 p.2 hp1 hp2] at htwo
      exact htwo
    have hA : ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
        ≤ ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, f x ^ 2) :=
      lintegral_row_bound (fun x => f x ^ 2) R₁ R₂ hR₁ hR₂ hfsq (fun x hx => sq_nonneg _)
    have hB : ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1))))
        ≤ ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, g y ^ 2) :=
      lintegral_col_bound (fun y => g y ^ 2) R₁ R₂ hR₁ hR₂ hgsq (fun y hy => sq_nonneg _)
    have hpt : ∀ p : ℝ × ℝ, p ∈ Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂ →
        ENNReal.ofReal |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
          ≤ ENNReal.ofReal (τ / 2) *
              ENNReal.ofReal (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
            + ENNReal.ofReal (1 / (2 * τ)) *
              ENNReal.ofReal (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1)))) := by
      intro p hp
      have hp1 : 0 < p.1 := (Set.mem_prod.mp hp).1.1
      have hp2 : 0 < p.2 := (Set.mem_prod.mp hp).2.1
      have h1 := ham p hp
      refine le_trans (ENNReal.ofReal_le_ofReal h1) ?_
      have hrow : 0 ≤ Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2)) :=
        div_nonneg (Real.sqrt_nonneg _) (le_of_lt (mul_pos Real.pi_pos (add_pos hp1 hp2)))
      have hcol : 0 ≤ Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1)) :=
        div_nonneg (Real.sqrt_nonneg _) (le_of_lt (mul_pos Real.pi_pos (add_pos hp2 hp1)))
      rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hrow))
        (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hcol))]
      have ha : ENNReal.ofReal ((τ / 2) * (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2)))))
          = ENNReal.ofReal (τ / 2) *
              ENNReal.ofReal (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2)))) :=
        ENNReal.ofReal_mul (by positivity)
      have hb : ENNReal.ofReal ((1 / (2 * τ)) * (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1)))))
          = ENNReal.ofReal (1 / (2 * τ)) *
              ENNReal.ofReal (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1)))) :=
        ENNReal.ofReal_mul (by positivity)
      rw [ha, hb]
    have hfin : ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
        ≤ ENNReal.ofReal (τ / 2) * ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, f x ^ 2)
          + ENNReal.ofReal (1 / (2 * τ)) * ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, g y ^ 2) := by
      have hmono : ∀ᵐ p ∂(MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)),
          ENNReal.ofReal |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
            ≤ ENNReal.ofReal (τ / 2) *
                ENNReal.ofReal (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
              + ENNReal.ofReal (1 / (2 * τ)) *
                ENNReal.ofReal (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1)))) :=
        MeasureTheory.ae_restrict_of_forall_mem (by measurability) hpt
      refine le_trans (MeasureTheory.lintegral_mono_ae hmono) ?_
      have hprod : MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)
          = (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
              (MeasureTheory.volume.restrict (Set.Ioo 0 R₂)) := by
        rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
      have hAe : AEMeasurable
          (fun p : ℝ × ℝ => ENNReal.ofReal
            (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2)))))
          (MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)) := by
        rw [hprod]
        have hm : AEMeasurable
            (fun p : ℝ × ℝ => f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
            ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
              (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) := by
          refine MeasureTheory.AEStronglyMeasurable.aemeasurable ?_
          refine MeasureTheory.AEStronglyMeasurable.mul ?_ ?_
          · exact hfsq.aestronglyMeasurable.comp_quasiMeasurePreserving
              MeasureTheory.Measure.quasiMeasurePreserving_fst
          · have hm2 : Measurable
                (Function.uncurry (fun u v : ℝ => Real.sqrt (u / v) / (Real.pi * (u + v)))) := by
              fun_prop
            exact hm2.aestronglyMeasurable
        have hmid : AEMeasurable
            (fun p : ℝ × ℝ => Real.toNNReal
              (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2)))))
            ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
              (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) :=
          Measurable.comp_aemeasurable (g := Real.toNNReal) (by fun_prop) hm
        exact Measurable.comp_aemeasurable (g := ENNReal.ofNNReal) (by fun_prop) hmid
      have hAe1 : AEMeasurable
          (fun p : ℝ × ℝ => ENNReal.ofReal (τ / 2) * ENNReal.ofReal
            (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2)))))
          (MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)) :=
        hAe.const_mul (ENNReal.ofReal (τ / 2))
      rw [MeasureTheory.lintegral_add_left' hAe1 _]
      rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hA0 : 0 ≤ ∫ x in Set.Ioo 0 R₁, f x ^ 2 :=
        MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
      have hB0 : 0 ≤ ∫ y in Set.Ioo 0 R₂, g y ^ 2 :=
        MeasureTheory.integral_nonneg (fun y => sq_nonneg _)
      have hA' : ENNReal.ofReal (τ / 2) *
          ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
            ENNReal.ofReal (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
          ≤ ENNReal.ofReal (τ / 2) * ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, f x ^ 2) :=
        mul_le_mul_of_nonneg_left hA bot_le
      have hB' : ENNReal.ofReal (1 / (2 * τ)) *
          ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
            ENNReal.ofReal (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1))))
          ≤ ENNReal.ofReal (1 / (2 * τ)) * ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, g y ^ 2) :=
        mul_le_mul_of_nonneg_left hB bot_le
      exact add_le_add hA' hB'
    have hsm : MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × ℝ => |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|)
        (MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)) := by
      have hprod : MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)
          = (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
              (MeasureTheory.volume.restrict (Set.Ioo 0 R₂)) := by
        rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
      rw [hprod]
      have hfm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1)
          ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
            (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) :=
        (MeasureTheory.MemLp.aestronglyMeasurable hf).comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_fst
      have hgm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2)
          ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
            (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) :=
        (MeasureTheory.MemLp.aestronglyMeasurable hg).comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_snd
      have hKm : Measurable (Function.uncurry (fun u v : ℝ => 1 / (Real.pi * (u + v)))) := by
        fun_prop
      have hKsm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => 1 / (Real.pi * (p.1 + p.2)))
          ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
            (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) :=
        hKm.aestronglyMeasurable
      have hcore : MeasureTheory.AEStronglyMeasurable
          (fun p : ℝ × ℝ => f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2)
          ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
            (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) :=
        (hfm.mul hKsm).mul hgm
      refine MeasureTheory.AEStronglyMeasurable.congr
        (MeasureTheory.AEStronglyMeasurable.norm hcore) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
    have heq : ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
        = (∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
            ENNReal.ofReal |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|).toReal :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (MeasureTheory.ae_restrict_of_forall_mem (by measurability)
          (fun p hp => abs_nonneg _)) hsm
    rw [heq]
    have hA0 : 0 ≤ ∫ x in Set.Ioo 0 R₁, f x ^ 2 :=
      MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
    have hB0 : 0 ≤ ∫ y in Set.Ioo 0 R₂, g y ^ 2 :=
      MeasureTheory.integral_nonneg (fun y => sq_nonneg _)
    have htarget : (∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|)
        ≤ ENNReal.ofReal ((τ / 2) * (∫ x in Set.Ioo 0 R₁, f x ^ 2)
          + (1 / (2 * τ)) * (∫ y in Set.Ioo 0 R₂, g y ^ 2)) := by
      refine le_trans hfin ?_
      have h1 : ENNReal.ofReal (τ / 2) * ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, f x ^ 2)
          = ENNReal.ofReal ((τ / 2) * (∫ x in Set.Ioo 0 R₁, f x ^ 2)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
      have h2 : ENNReal.ofReal (1 / (2 * τ)) * ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, g y ^ 2)
          = ENNReal.ofReal ((1 / (2 * τ)) * (∫ y in Set.Ioo 0 R₂, g y ^ 2)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
      rw [h1, h2]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hne : (∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top htarget
    have hreal : (ENNReal.ofReal ((τ / 2) * (∫ x in Set.Ioo 0 R₁, f x ^ 2)
        + (1 / (2 * τ)) * (∫ y in Set.Ioo 0 R₂, g y ^ 2))).toReal
        = (τ / 2) * (∫ x in Set.Ioo 0 R₁, f x ^ 2)
          + (1 / (2 * τ)) * (∫ y in Set.Ioo 0 R₂, g y ^ 2) :=
      ENNReal.toReal_ofReal
        (add_nonneg (mul_nonneg (by positivity) hA0) (mul_nonneg (by positivity) hB0))
    rw [← hreal]
    rw [ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top]
    exact htarget
  have hgoal : |∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
      ≤ Real.sqrt (∫ x in Set.Ioo 0 R₁, f x ^ 2) * Real.sqrt (∫ y in Set.Ioo 0 R₂, g y ^ 2) := by
    have hA0 : 0 ≤ ∫ x in Set.Ioo 0 R₁, f x ^ 2 :=
      MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
    have hB0 : 0 ≤ ∫ y in Set.Ioo 0 R₂, g y ^ 2 :=
      MeasureTheory.integral_nonneg (fun y => sq_nonneg _)
    refine sqrt_le_of_forall _ _ _ hA0 hB0 ?_
    intro τ hτ
    have h1 : |∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
        ≤ ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, |f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2| :=
      MeasureTheory.abs_integral_le_integral_abs
    have h2 := hbound τ hτ
    have h3 : |∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2|
        ≤ (τ / 2) * (∫ x in Set.Ioo 0 R₁, f x ^ 2)
          + (1 / (2 * τ)) * (∫ y in Set.Ioo 0 R₂, g y ^ 2) := le_trans h1 h2
    have h4 : 2 * τ * ((τ / 2) * (∫ x in Set.Ioo 0 R₁, f x ^ 2)
        + (1 / (2 * τ)) * (∫ y in Set.Ioo 0 R₂, g y ^ 2))
        = τ ^ 2 * (∫ x in Set.Ioo 0 R₁, f x ^ 2) + (∫ y in Set.Ioo 0 R₂, g y ^ 2) := by
      field_simp [hτ.ne'] <;> try ring
    have h5 : 2 * |∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂, f p.1 * (1 / (Real.pi * (p.1 + p.2))) * g p.2| * τ
        ≤ 2 * τ * ((τ / 2) * (∫ x in Set.Ioo 0 R₁, f x ^ 2)
          + (1 / (2 * τ)) * (∫ y in Set.Ioo 0 R₂, g y ^ 2)) := by
      have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * τ)
      nlinarith
    rw [h4] at h5
    exact h5
  rw [one_mul]
  exact hgoal


end SphereLib.Analysis.Internal.HilbertInequality.Proof
