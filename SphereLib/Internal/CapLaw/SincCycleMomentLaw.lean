import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity
import SphereLib.Internal.Foundations.HilbertSchmidtKernelBound
import SphereLib.Internal.CapLaw.OscillatoryIntegralBound
import SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound
import SphereLib.Internal.CapLaw.CauchyOscillatoryKernelBound

/-! leaf WORDS_whole of blueprint WORDS -/

namespace SphereLib.Internal.CapLaw.SincCycleMomentLaw

-- WORDS_whole. The analytic input estimates at the start are from the stage-two attempt.
-- The cancellation proof uses a normalized positive rank-one majorant after integrating one vertex.
theorem words_l2_uIcc (R : ℝ) (hR : 1 ≤ R) (w : ℝ) (hw : w ∈ Set.uIcc (1:ℝ) R) :
    1 ≤ w ∧ w ≤ R := by
  rcases Set.mem_uIcc.mp hw with h | h
  · exact h
  · exact ⟨hR.trans h.1, h.2.trans hR⟩

theorem words_l1_sinc_letters (u v : ℝ) (hu : 1 < u) (hv : 1 < v) :
    SphereLib.Slepian.sincKernel u v =
      (1 / (Real.pi * (u + v))) *
        (Real.sin u * Real.cos v + Real.cos u * Real.sin v) := by
  have hsum : u + v ≠ 0 := by positivity
  rw [SphereLib.Slepian.sincKernel, ite_eq_right hsum, Real.sin_add]
  field_simp [Real.pi_ne_zero, hsum]

-- inner integral estimate: ∫_{1}^{R₂} dv /(u+v)² = 1/(1+u) - 1/(u+R₂) ≤ 1/(1+u)
theorem words_l2_inner (u R₂ : ℝ) (hu : 1 ≤ u) (hR₂ : 1 ≤ R₂) :
    (∫ v in Set.Ioo 1 R₂, (1 / (Real.pi * (u + v))) ^ 2) ≤ 1 / (Real.pi ^ 2 * (1 + u)) := by
  have hconv : ∀ v : ℝ, (1 / (Real.pi * (u + v))) ^ 2 = 1 / (Real.pi ^ 2 * (u + v) ^ 2) := by
    intro v
    by_cases h : u + v = 0
    · simp [h]
    · field_simp [h, Real.pi_ne_zero] <;> try ring
  have hderiv : ∀ v ∈ Set.uIcc (1:ℝ) R₂,
      HasDerivAt (fun v : ℝ => -((Real.pi ^ 2)⁻¹ * (u + v)⁻¹)) (1 / (Real.pi ^ 2 * (u + v) ^ 2)) v := by
    intro v hv
    have hv' := words_l2_uIcc R₂ hR₂ v hv
    have h1 : HasDerivAt (fun v : ℝ => u + v) 1 v := (hasDerivAt_id v).const_add u
    have hne : u + v ≠ 0 := by linarith
    have h2 : HasDerivAt (fun v : ℝ => (u + v)⁻¹) (-1 / (u + v) ^ 2) v := h1.inv hne
    have h3 : HasDerivAt (fun v : ℝ => (Real.pi ^ 2)⁻¹ * (u + v)⁻¹)
        ((Real.pi ^ 2)⁻¹ * (-1 / (u + v) ^ 2)) v := h2.const_mul ((Real.pi ^ 2)⁻¹)
    have h4 : HasDerivAt (fun v : ℝ => -((Real.pi ^ 2)⁻¹ * (u + v)⁻¹))
        (-((Real.pi ^ 2)⁻¹ * (-1 / (u + v) ^ 2))) v := h3.neg
    convert h4 using 1
    have hpos : 0 < u + v := by linarith
    field_simp [Real.pi_ne_zero, hpos.ne'] <;> try ring
  have hint : IntervalIntegrable
      (fun v : ℝ => 1 / (Real.pi ^ 2 * (u + v) ^ 2)) MeasureTheory.volume 1 R₂ := by
    apply ContinuousOn.intervalIntegrable
    intro v hv
    have hv' := words_l2_uIcc R₂ hR₂ v hv
    have hpos : 0 < u + v := by linarith
    have hne : Real.pi ^ 2 * (u + v) ^ 2 ≠ 0 := by positivity
    have hc : ContinuousAt (fun v : ℝ => (Real.pi ^ 2 * (u + v) ^ 2)⁻¹) v :=
      (continuous_const.mul ((continuous_const.add continuous_id).pow 2)).continuousAt.inv₀ hne
    have heq : (fun v : ℝ => 1 / (Real.pi ^ 2 * (u + v) ^ 2))
        = (fun v : ℝ => (Real.pi ^ 2 * (u + v) ^ 2)⁻¹) := by
      funext w
      rw [div_eq_inv_mul, mul_one]
    rw [heq]
    exact hc.continuousWithinAt
  have hset : (∫ v in Set.Ioo 1 R₂, 1 / (Real.pi ^ 2 * (u + v) ^ 2))
      = ∫ v in (1:ℝ)..R₂, 1 / (Real.pi ^ 2 * (u + v) ^ 2) :=
    (SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity.kform_interval_eq_set
      (fun v => 1 / (Real.pi ^ 2 * (u + v) ^ 2)) 1 R₂ hR₂).symm
  have hconv' : (∫ v in Set.Ioo 1 R₂, (1 / (Real.pi * (u + v))) ^ 2)
      = ∫ v in Set.Ioo 1 R₂, 1 / (Real.pi ^ 2 * (u + v) ^ 2) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with v
    exact hconv v
  rw [hconv', hset]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ => -((Real.pi ^ 2)⁻¹ * (u + v)⁻¹))
    (f' := fun v => 1 / (Real.pi ^ 2 * (u + v) ^ 2)) (a := 1) (b := R₂) hderiv hint
  rw [hftc]
  have hval : -((Real.pi ^ 2)⁻¹ * (u + R₂)⁻¹) - -((Real.pi ^ 2)⁻¹ * (u + 1)⁻¹)
      = 1 / (Real.pi ^ 2 * (u + 1)) - 1 / (Real.pi ^ 2 * (u + R₂)) := by
    have hp1 : 0 < u + 1 := by linarith
    have hp2 : 0 < u + R₂ := by linarith
    field_simp [Real.pi_ne_zero, hp1.ne', hp2.ne'] <;> try ring
  rw [hval]
  have hpos2 : (0:ℝ) ≤ 1 / (Real.pi ^ 2 * (u + R₂)) := by positivity
  have hre : (1:ℝ) / (Real.pi ^ 2 * (1 + u)) = 1 / (Real.pi ^ 2 * (u + 1)) := by rw [add_comm]
  rw [hre]
  linarith

-- outer integral estimate: ∫_{1}^{R₁} du /(π²(1+u)) = (1/π²)(log(1+R₁) - log 2) ≤ (1/π²)(1 + log R₁)
theorem words_l2_outer (R₁ : ℝ) (h1 : 1 ≤ R₁) :
    (∫ u in Set.Ioo 1 R₁, 1 / (Real.pi ^ 2 * (1 + u))) ≤ (1 / Real.pi ^ 2) * (1 + Real.log R₁) := by
  have hderiv : ∀ u ∈ Set.uIcc (1:ℝ) R₁,
      HasDerivAt (fun u : ℝ => (Real.pi ^ 2)⁻¹ * Real.log (1 + u))
        (1 / (Real.pi ^ 2 * (1 + u))) u := by
    intro u hu
    have hmem := words_l2_uIcc R₁ h1 u hu
    have hpos : 0 < 1 + u := by linarith
    have h1' : HasDerivAt (fun u : ℝ => 1 + u) 1 u := (hasDerivAt_id u).const_add 1
    have h2' : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + u)) u :=
      h1'.log hpos.ne'
    have h3' : HasDerivAt (fun u : ℝ => (Real.pi ^ 2)⁻¹ * Real.log (1 + u))
        ((Real.pi ^ 2)⁻¹ * (1 / (1 + u))) u := h2'.const_mul ((Real.pi ^ 2)⁻¹)
    convert h3' using 1
    field_simp [Real.pi_ne_zero, hpos.ne'] <;> try ring
  have hint : IntervalIntegrable (fun u : ℝ => 1 / (Real.pi ^ 2 * (1 + u)))
      MeasureTheory.volume 1 R₁ := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hmem := words_l2_uIcc R₁ h1 u hu
    have hpos : 0 < 1 + u := by linarith
    have hne : Real.pi ^ 2 * (1 + u) ≠ 0 := by positivity
    have hc : ContinuousAt (fun u : ℝ => (Real.pi ^ 2 * (1 + u))⁻¹) u :=
      (continuous_const.mul (continuous_const.add continuous_id)).continuousAt.inv₀ hne
    have heq : (fun u : ℝ => 1 / (Real.pi ^ 2 * (1 + u)))
        = (fun u : ℝ => (Real.pi ^ 2 * (1 + u))⁻¹) := by
      funext w
      rw [div_eq_inv_mul, mul_one]
    rw [heq]
    exact hc.continuousWithinAt
  have hset : (∫ u in Set.Ioo 1 R₁, 1 / (Real.pi ^ 2 * (1 + u)))
      = ∫ u in (1:ℝ)..R₁, 1 / (Real.pi ^ 2 * (1 + u)) :=
    (SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity.kform_interval_eq_set
      (fun u => 1 / (Real.pi ^ 2 * (1 + u))) 1 R₁ h1).symm
  rw [hset]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => (Real.pi ^ 2)⁻¹ * Real.log (1 + u))
    (f' := fun u => 1 / (Real.pi ^ 2 * (1 + u))) (a := 1) (b := R₁) hderiv hint
  rw [hftc]
  have hval : (Real.pi ^ 2)⁻¹ * Real.log (1 + R₁) - (Real.pi ^ 2)⁻¹ * Real.log (1 + (1:ℝ))
      = (1 / Real.pi ^ 2) * (Real.log (1 + R₁) - Real.log 2) := by
    have htwo : Real.log (1 + (1:ℝ)) = Real.log 2 := by norm_num
    rw [htwo]
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    field_simp [hpi.ne'] <;> try ring
  rw [hval]
  have hlog1 : Real.log (1 + R₁) ≤ Real.log 2 + Real.log R₁ := by
    have hp : 0 < R₁ := by linarith
    have hle : 1 + R₁ ≤ 2 * R₁ := by linarith
    have h1p : 0 < 1 + R₁ := by linarith
    have h2p : 0 < 2 * R₁ := by linarith
    have hlog := Real.log_le_log h1p hle
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Ne.symm (ne_of_lt hp))] at hlog
    exact hlog
  have hkey : Real.log (1 + R₁) - Real.log 2 ≤ (1:ℝ) + Real.log R₁ := by linarith
  exact mul_le_mul_of_nonneg_left hkey (by positivity)

-- L2: the Gamma HS bound (blueprint: "its neighbour Γ has hsNormSq ≤ c(1 + log R₁ + log R₂)")
theorem words_l2_gamma_hs (R₁ R₂ : ℝ) (h1 : 1 ≤ R₁) (h2 : 1 ≤ R₂) :
    SphereLib.Analysis.hsNormSq (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) (fun u v => 1 / (Real.pi * (u + v))) ≤
      (1 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) := by
  classical
  set s : Set ℝ := Set.Ioo 1 R₁
  set t : Set ℝ := Set.Ioo 1 R₂
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (s ×ˢ t)) := by
    rw [MeasureTheory.isFiniteMeasure_restrict]
    have hv : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
        = MeasureTheory.volume.prod MeasureTheory.volume := rfl
    rw [hv, MeasureTheory.Measure.prod_prod]
    simp only [s, t, Real.volume_Ioo, sub_zero]
    apply ENNReal.mul_ne_top <;> simp
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun p : ℝ × ℝ => (1 / (Real.pi * (p.1 + p.2))) ^ 2)
      (MeasureTheory.volume.restrict (s ×ˢ t)) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hbound : ∀ᵐ p ∂(MeasureTheory.volume.restrict (s ×ˢ t)),
      ‖(1 / (Real.pi * (p.1 + p.2))) ^ 2‖ ≤ 1 / (4 * Real.pi ^ 2) := by
    apply MeasureTheory.ae_restrict_of_forall_mem (by measurability)
    intro p hp
    have hp' : p.1 ∈ s ∧ p.2 ∈ t := Set.mem_prod.mp hp
    have hp1 : 1 < p.1 := hp'.1.1
    have hp2 : 1 < p.2 := hp'.2.1
    have hpos : 0 < Real.pi * (p.1 + p.2) := by positivity
    rw [Real.norm_eq_abs, abs_pow,
      abs_of_pos (by positivity : (0:ℝ) < 1 / (Real.pi * (p.1 + p.2)))]
    have h2p : (2:ℝ) < p.1 + p.2 := by linarith
    have hstep : 1 / (Real.pi * (p.1 + p.2)) ≤ 1 / (2 * Real.pi) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      nlinarith [Real.pi_pos]
    have hsq : (1 / (Real.pi * (p.1 + p.2))) ^ 2 ≤ (1 / (2 * Real.pi)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hstep 2
    have hre : (1 / (2 * Real.pi)) ^ 2 = 1 / (4 * Real.pi ^ 2) := by
      field_simp [Real.pi_ne_zero] <;> try ring
    rw [hre] at hsq
    exact hsq
  have hm1 : MeasureTheory.MemLp (fun p : ℝ × ℝ => (1 / (Real.pi * (p.1 + p.2))) ^ 2) 1
      (MeasureTheory.volume.restrict (s ×ˢ t)) :=
    @MeasureTheory.MemLp.of_bound (ℝ × ℝ) ℝ inferInstance 1 _
      inferInstance hfin _ hmeas (1 / (4 * Real.pi ^ 2)) hbound
  have hint0 : MeasureTheory.Integrable (fun p : ℝ × ℝ => (1 / (Real.pi * (p.1 + p.2))) ^ 2)
      (MeasureTheory.volume.restrict (s ×ˢ t)) :=
    MeasureTheory.memLp_one_iff_integrable.mp hm1
  have hnn0 : ∀ᵐ p ∂(MeasureTheory.volume.restrict (s ×ˢ t)),
      (0:ℝ) ≤ (1 / (Real.pi * (p.1 + p.2))) ^ 2 := by
    filter_upwards with p
    exact sq_nonneg _
  have hA : (∫⁻ p in s ×ˢ t, ENNReal.ofReal ((1 / (Real.pi * (p.1 + p.2))) ^ 2))
      = ENNReal.ofReal (∫ p in s ×ˢ t, (1 / (Real.pi * (p.1 + p.2))) ^ 2) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint0 hnn0).symm
  have hmeas2 : AEMeasurable (Function.uncurry (fun u v : ℝ => (1 / (Real.pi * (u + v))) ^ 2))
      ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) := by
    have hm : Measurable (Function.uncurry (fun u v : ℝ => (1 / (Real.pi * (u + v))) ^ 2)) := by
      fun_prop
    exact (Measurable.aestronglyMeasurable hm).aemeasurable
  have hB := SphereLib.Internal.Foundations.HilbertSchmidtKernelBound.lintegral_uncurry
    (fun u v : ℝ => (1 / (Real.pi * (u + v))) ^ 2) s t hmeas2
  have hinner : ∀ u ∈ s,
      (∫⁻ v in t, ENNReal.ofReal ((1 / (Real.pi * (u + v))) ^ 2))
        ≤ ENNReal.ofReal (1 / (Real.pi ^ 2 * (1 + u))) := by
    intro u hu
    have hu' : 1 ≤ u := le_of_lt hu.1
    have hiv : MeasureTheory.IntegrableOn (fun v : ℝ => (1 / (Real.pi * (u + v))) ^ 2) t
        MeasureTheory.volume := by
      have hi : IntervalIntegrable (fun v : ℝ => (1 / (Real.pi * (u + v))) ^ 2)
          MeasureTheory.volume 1 R₂ := by
        apply ContinuousOn.intervalIntegrable
        intro v hv
        have hmem := words_l2_uIcc R₂ h2 v hv
        have hpos : 0 < u + v := by linarith
        have hne : Real.pi * (u + v) ≠ 0 := by positivity
        have hc : ContinuousAt (fun v : ℝ => (Real.pi * (u + v))⁻¹) v :=
          (continuous_const.mul (continuous_const.add continuous_id)).continuousAt.inv₀ hne
        have heq : (fun v : ℝ => (1 / (Real.pi * (u + v))) ^ 2)
            = (fun v : ℝ => ((Real.pi * (u + v))⁻¹) ^ 2) := by
          funext w
          rw [div_eq_inv_mul, mul_one]
        rw [heq]
        exact (hc.pow 2).continuousWithinAt
      have hi' : MeasureTheory.IntegrableOn (fun v : ℝ => (1 / (Real.pi * (u + v))) ^ 2)
          (Set.Ioc 1 R₂) MeasureTheory.volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mp hi
      exact hi'.mono_set Set.Ioo_subset_Ioc_self
    have hnn : ∀ v ∈ t, (0:ℝ) ≤ (1 / (Real.pi * (u + v))) ^ 2 := fun v hv => sq_nonneg _
    have hconv : (∫⁻ v in t, ENNReal.ofReal ((1 / (Real.pi * (u + v))) ^ 2))
        = ENNReal.ofReal (∫ v in t, (1 / (Real.pi * (u + v))) ^ 2) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hiv
        (MeasureTheory.ae_restrict_of_forall_mem (by measurability) hnn)).symm
    rw [hconv]
    exact ENNReal.ofReal_le_ofReal (words_l2_inner u R₂ hu' h2)
  have hC : (∫⁻ u in s, ∫⁻ v in t, ENNReal.ofReal ((1 / (Real.pi * (u + v))) ^ 2))
      ≤ ∫⁻ u in s, ENNReal.ofReal (1 / (Real.pi ^ 2 * (1 + u))) :=
    MeasureTheory.lintegral_mono_ae
      (MeasureTheory.ae_restrict_of_forall_mem (by measurability) hinner)
  have hiv2 : MeasureTheory.IntegrableOn (fun u : ℝ => 1 / (Real.pi ^ 2 * (1 + u))) s
      MeasureTheory.volume := by
    have hi : IntervalIntegrable (fun u : ℝ => 1 / (Real.pi ^ 2 * (1 + u)))
        MeasureTheory.volume 1 R₁ := by
      apply ContinuousOn.intervalIntegrable
      intro u hu
      have hmem := words_l2_uIcc R₁ h1 u hu
      have hpos : 0 < 1 + u := by linarith
      have hne : Real.pi ^ 2 * (1 + u) ≠ 0 := by positivity
      have hc : ContinuousAt (fun u : ℝ => (Real.pi ^ 2 * (1 + u))⁻¹) u :=
        (continuous_const.mul (continuous_const.add continuous_id)).continuousAt.inv₀ hne
      have heq : (fun u : ℝ => 1 / (Real.pi ^ 2 * (1 + u)))
          = (fun u : ℝ => (Real.pi ^ 2 * (1 + u))⁻¹) := by
        funext w
        rw [div_eq_inv_mul, mul_one]
      rw [heq]
      exact hc.continuousWithinAt
    have hi' : MeasureTheory.IntegrableOn (fun u : ℝ => 1 / (Real.pi ^ 2 * (1 + u)))
        (Set.Ioc 1 R₁) MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mp hi
    exact hi'.mono_set Set.Ioo_subset_Ioc_self
  have hnn2 : ∀ u ∈ s, (0:ℝ) ≤ 1 / (Real.pi ^ 2 * (1 + u)) := by
    intro u hu
    have h1u : 1 < u := hu.1
    have hpos : 0 < 1 + u := by linarith
    positivity
  have hD : (∫⁻ u in s, ENNReal.ofReal (1 / (Real.pi ^ 2 * (1 + u))))
      = ENNReal.ofReal (∫ u in s, 1 / (Real.pi ^ 2 * (1 + u))) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hiv2
      (MeasureTheory.ae_restrict_of_forall_mem (by measurability) hnn2)).symm
  have hE : (∫ u in s, 1 / (Real.pi ^ 2 * (1 + u)))
      ≤ (1 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) := by
    refine le_trans (words_l2_outer R₁ h1) ?_
    have hpos : (0:ℝ) ≤ Real.log R₂ := Real.log_nonneg h2
    have hkey : (1:ℝ) + Real.log R₁ ≤ 1 + Real.log R₁ + Real.log R₂ := by linarith
    exact mul_le_mul_of_nonneg_left hkey (by positivity)
  have hhs : (∫ p in s ×ˢ t, (1 / (Real.pi * (p.1 + p.2))) ^ 2)
      = SphereLib.Analysis.hsNormSq s t (fun u v => 1 / (Real.pi * (u + v))) := by
    rw [SphereLib.Analysis.hsNormSq] <;> try rfl
  have hfinal : ENNReal.ofReal
      (SphereLib.Analysis.hsNormSq s t (fun u v => 1 / (Real.pi * (u + v))))
      ≤ ENNReal.ofReal ((1 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂)) := by
    rw [← hhs, ← hA, hB]
    refine le_trans hC ?_
    rw [hD]
    exact ENNReal.ofReal_le_ofReal hE
  have htgt : (0:ℝ) ≤ (1 / Real.pi ^ 2) * (1 + Real.log R₁ + Real.log R₂) :=
    mul_nonneg (by positivity) (by
      have ha : (0:ℝ) ≤ Real.log R₁ := Real.log_nonneg h1
      have hb : (0:ℝ) ≤ Real.log R₂ := Real.log_nonneg h2
      linarith)
  exact (ENNReal.ofReal_le_ofReal_iff htgt).mp hfinal

-- L3: merged oscillatory kernel bound (blueprint: "integrating x out gives B(·,·) ... (OSC)")
theorem words_l3_merged (R a b : ℝ) (hR : 1 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |∫ w in (1:ℝ)..R, (Real.cos (2 * w) / 2) / (Real.pi ^ 2 * (w + a) * (w + b))| ≤
      1 / (2 * Real.pi ^ 2 * (1 + a) * (1 + b)) ∧
    |∫ w in (1:ℝ)..R, (Real.sin (2 * w) / 2) / (Real.pi ^ 2 * (w + a) * (w + b))| ≤
      1 / (2 * Real.pi ^ 2 * (1 + a) * (1 + b)) := by
  have hosc := SphereLib.Internal.CapLaw.OscillatoryIntegralBound.main R a b hR ha hb
  have hmem : ∀ w : ℝ, w ∈ Set.uIcc (1:ℝ) R → 1 ≤ w ∧ w ≤ R := by
    intro w hw
    rcases Set.mem_uIcc.mp hw with h | h
    · exact h
    · exact ⟨hR.trans h.1, h.2.trans hR⟩
  have hkey : ∀ (m : ℝ → ℝ) (w : ℝ), 1 ≤ w → w ≤ R →
      (m w / 2) / (Real.pi ^ 2 * (w + a) * (w + b))
        = (1 / (2 * Real.pi ^ 2)) * (m w / ((a + w) * (w + b))) := by
    intro m w hw1 hw2
    have hwa : 0 < w + a := by positivity
    have hwb : 0 < w + b := by positivity
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    field_simp [hwa.ne', hwb.ne', hpi.ne']
    ring
  have hfac : (1 / (2 * Real.pi ^ 2)) * (1 / ((1 + a) * (1 + b)))
      = 1 / (2 * Real.pi ^ 2 * (1 + a) * (1 + b)) := by
    have h2 : (0:ℝ) < 2 * Real.pi ^ 2 := by positivity
    have h3 : (0:ℝ) < (1 + a) * (1 + b) := by positivity
    field_simp [h2.ne', h3.ne']
  have hconst : |(1:ℝ) / (2 * Real.pi ^ 2)| = 1 / (2 * Real.pi ^ 2) :=
    abs_of_pos (by positivity)
  refine ⟨?_, ?_⟩
  · have hcongr : (∫ w in (1:ℝ)..R, (Real.cos (2 * w) / 2) / (Real.pi ^ 2 * (w + a) * (w + b)))
        = ∫ w in (1:ℝ)..R, (1 / (2 * Real.pi ^ 2)) * (Real.cos (2 * w) / ((a + w) * (w + b))) :=
      intervalIntegral.integral_congr
        (fun w hw => hkey (fun z => Real.cos (2 * z)) w (hmem w hw).1 (hmem w hw).2)
    rw [hcongr, intervalIntegral.integral_const_mul, abs_mul, hconst]
    have h1 : (1 / (2 * Real.pi ^ 2)) * |∫ w in (1:ℝ)..R, Real.cos (2 * w) / ((a + w) * (w + b))|
        ≤ (1 / (2 * Real.pi ^ 2)) * (1 / ((1 + a) * (1 + b))) :=
      mul_le_mul_of_nonneg_left hosc.1 (by positivity)
    refine le_trans h1 ?_
    rw [hfac]
  · have hcongr : (∫ w in (1:ℝ)..R, (Real.sin (2 * w) / 2) / (Real.pi ^ 2 * (w + a) * (w + b)))
        = ∫ w in (1:ℝ)..R, (1 / (2 * Real.pi ^ 2)) * (Real.sin (2 * w) / ((a + w) * (w + b))) :=
      intervalIntegral.integral_congr
        (fun w hw => hkey (fun z => Real.sin (2 * z)) w (hmem w hw).1 (hmem w hw).2)
    rw [hcongr, intervalIntegral.integral_const_mul, abs_mul, hconst]
    have h1 : (1 / (2 * Real.pi ^ 2)) * |∫ w in (1:ℝ)..R, Real.sin (2 * w) / ((a + w) * (w + b))|
        ≤ (1 / (2 * Real.pi ^ 2)) * (1 / ((1 + a) * (1 + b))) :=
      mul_le_mul_of_nonneg_left hosc.2 (by positivity)
    refine le_trans h1 ?_
    rw [hfac]

-- L5: the Gamma form bound on the (1,R) rectangles (blueprint: "form bound ≤ 1 (HILB)")
theorem words_l5_formbound (R₁ R₂ : ℝ) (h1 : 0 < R₁) (h2 : 0 < R₂) :
    SphereLib.Analysis.FormBound (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) (fun u v => 1 / (Real.pi * (u + v))) 1 := by
  intro f g hf hg
  set s : Set ℝ := Set.Ioo 1 R₁
  set t : Set ℝ := Set.Ioo 1 R₂
  set s' : Set ℝ := Set.Ioo 0 R₁
  set t' : Set ℝ := Set.Ioo 0 R₂
  set K : ℝ → ℝ → ℝ := fun u v => 1 / (Real.pi * (u + v))
  have hss : s ⊆ s' := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have htt : t ⊆ t' := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hf' : MeasureTheory.MemLp (s.indicator f) 2 (MeasureTheory.volume.restrict s') := by
    rw [MeasureTheory.memLp_indicator_iff_restrict (by measurability :
      MeasureTheory.NullMeasurableSet s (MeasureTheory.volume.restrict s'))]
    rw [MeasureTheory.Measure.restrict_restrict (by measurability)]
    have hset : s ∩ s' = s := Set.inter_eq_left.mpr hss
    rw [hset]
    exact hf
  have hg' : MeasureTheory.MemLp (t.indicator g) 2 (MeasureTheory.volume.restrict t') := by
    rw [MeasureTheory.memLp_indicator_iff_restrict (by measurability :
      MeasureTheory.NullMeasurableSet t (MeasureTheory.volume.restrict t'))]
    rw [MeasureTheory.Measure.restrict_restrict (by measurability)]
    have hset : t ∩ t' = t := Set.inter_eq_left.mpr htt
    rw [hset]
    exact hg
  have hH := SphereLib.Internal.Foundations.HilbertSchmidtKernelBound.main R₁ R₂ h1 h2 (s.indicator f) (t.indicator g)
    hf' hg'
  have hpt : ∀ p : ℝ × ℝ,
      (s ×ˢ t).indicator (fun q : ℝ × ℝ => f q.1 * K q.1 q.2 * g q.2) p
        = (s' ×ˢ t').indicator
            (fun q : ℝ × ℝ => (s.indicator f) q.1 * K q.1 q.2 * (t.indicator g) q.2) p := by
    intro p
    by_cases hp : p ∈ s ×ˢ t
    · have hp1 : p.1 ∈ s := (Set.mem_prod.mp hp).1
      have hp2 : p.2 ∈ t := (Set.mem_prod.mp hp).2
      have hp' : p ∈ s' ×ˢ t' := Set.mem_prod.mpr ⟨hss hp1, htt hp2⟩
      simp [Set.indicator, hp, hp', hp1, hp2]
    · have h1' : ¬ (p.1 ∈ s ∧ p.2 ∈ t) := by
        intro hc
        exact hp (Set.mem_prod.mpr hc)
      rcases not_and_or.mp h1' with h1'' | h2''
      · by_cases hp' : p ∈ s' ×ˢ t'
        · simp [Set.indicator, hp, hp', h1'']
        · simp [Set.indicator, hp, hp']
      · by_cases hp' : p ∈ s' ×ˢ t'
        · simp [Set.indicator, hp, hp', h2'']
        · simp [Set.indicator, hp, hp']
  have heq : (∫ p in s ×ˢ t, f p.1 * K p.1 p.2 * g p.2)
      = ∫ p in s' ×ˢ t', (s.indicator f) p.1 * K p.1 p.2 * (t.indicator g) p.2 := by
    rw [← MeasureTheory.integral_indicator (by measurability :
      MeasurableSet (s ×ˢ t)),
      ← MeasureTheory.integral_indicator (by measurability :
      MeasurableSet (s' ×ˢ t'))]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with p
    exact hpt p
  rw [heq]
  refine le_trans hH ?_
  have hsqf : (∫ x in s', (s.indicator f) x ^ 2) = ∫ x in s, f x ^ 2 := by
    have hp : ∀ x : ℝ,
        s'.indicator (fun x => (s.indicator f) x ^ 2) x = s.indicator (fun y => f y ^ 2) x := by
      intro x
      by_cases hx : x ∈ s
      · have hx' : x ∈ s' := hss hx
        simp [Set.indicator, hx, hx']
      · by_cases hx' : x ∈ s' <;> simp [Set.indicator, hx, hx']
    rw [← MeasureTheory.integral_indicator (by measurability : MeasurableSet s)]
    rw [← MeasureTheory.integral_indicator (by measurability : MeasurableSet s')]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    exact hp x
  have hsqg : (∫ y in t', (t.indicator g) y ^ 2) = ∫ y in t, g y ^ 2 := by
    have hp : ∀ y : ℝ,
        t'.indicator (fun y => (t.indicator g) y ^ 2) y = t.indicator (fun z => g z ^ 2) y := by
      intro y
      by_cases hy : y ∈ t
      · have hy' : y ∈ t' := htt hy
        simp [Set.indicator, hy, hy']
      · by_cases hy' : y ∈ t' <;> simp [Set.indicator, hy, hy']
    rw [← MeasureTheory.integral_indicator (by measurability : MeasurableSet t)]
    rw [← MeasureTheory.integral_indicator (by measurability : MeasurableSet t')]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with y
    exact hp y
  rw [hsqf, hsqg]

noncomputable def wΓ (x y : ℝ) : ℝ := 1 / (Real.pi * (x + y))

noncomputable abbrev wBox (n : ℕ) (s t : Set ℝ) :=
  SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyBox n s t

noncomputable def wBase {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∏ i, wΓ (w.1 i) (w.2 i) * wΓ (w.1 i) (w.2 (finRotate n i))) *
  ((∏ i, f i (w.1 i)) * ∏ i, g i (w.2 i))

noncomputable def wLetter (b : Bool) (x : ℝ) : ℝ := if b then Real.sin x else Real.cos x

noncomputable def wC (a b : Bool) : ℝ := if a = b then 1 / 2 else 0

noncomputable def wO (a b : Bool) (x : ℝ) : ℝ :=
  if a = b then (if a then -1 else 1) * (Real.cos (2 * x) / 2) else Real.sin (2 * x) / 2

noncomputable def wP (e a b : Bool) (x : ℝ) : ℝ := if e then wO a b x else wC a b

theorem wLetter_prod (a b : Bool) (x : ℝ) :
    wLetter a x * wLetter b x = ∑ e : Bool, wP e a b x := by
  have hc := Real.cos_two_mul x
  have hs := Real.sin_two_mul x
  have hh := Real.sin_sq_add_cos_sq x
  cases a <;> cases b <;> simp [Fintype.sum_bool, wP, wO, wC, wLetter] <;> nlinarith

theorem wP_bound (e a b : Bool) (x : ℝ) : |wP e a b x| ≤ 1 := by
  have h₁ := Real.abs_sin_le_one (2*x)
  have h₂ := Real.abs_cos_le_one (2*x)
  cases e <;> cases a <;> cases b <;>
    simp [wP, wC, wO, abs_div, abs_mul] <;> linarith

noncomputable def wF {n : ℕ} (a b d : Fin n → Bool) (i : Fin n) : ℝ → ℝ :=
  wP (d i) (a i) (b i)

noncomputable def wG {n : ℕ} (a b d : Fin n → Bool) (i : Fin n) : ℝ → ℝ :=
  wP (d i) (!(a i)) (!(b ((finRotate n).symm i)))

theorem wFirstExpand {n : ℕ} (w : (Fin n → ℝ) × (Fin n → ℝ))
    (h₁ : ∀ i, 1 < w.1 i) (h₂ : ∀ i, 1 < w.2 i) :
    (∏ i, SphereLib.Slepian.sincKernel (w.1 i) (w.2 i) *
      SphereLib.Slepian.sincKernel (w.1 i) (w.2 (finRotate n i))) =
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      wBase (fun i x => wLetter (a i) x * wLetter (b i) x)
        (fun i y => wLetter (!(a i)) y * wLetter (!(b ((finRotate n).symm i))) y) w := by
  have he (x y : ℝ) (hx : 1 < x) (hy : 1 < y) : SphereLib.Slepian.sincKernel x y =
      ∑ a : Bool, wΓ x y * (wLetter a x * wLetter (!a) y) := by
    rw [words_l1_sinc_letters x y hx hy, Fintype.sum_bool]
    simp [wΓ, wLetter]
    ring
  rw [Finset.prod_mul_distrib]
  simp_rw [he _ _ (h₁ _) (h₂ _), Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hb := Equiv.prod_comp (finRotate n)
    (fun i => wLetter (!(b ((finRotate n).symm i))) (w.2 i))
  simp only [Equiv.symm_apply_apply] at hb
  simp only [wBase, Finset.prod_mul_distrib, hb]
  ring

theorem wSecondExpand {n : ℕ} (w : (Fin n → ℝ) × (Fin n → ℝ)) (a b : Fin n → Bool) :
    wBase (fun i x => wLetter (a i) x * wLetter (b i) x)
        (fun i y => wLetter (!(a i)) y * wLetter (!(b ((finRotate n).symm i))) y) w =
    ∑ d : Fin n → Bool, ∑ e : Fin n → Bool, wBase (wF a b d) (wG a b e) w := by
  simp only [wBase, wLetter_prod, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum, wF, wG]
  exact Finset.sum_comm

theorem wRotate_constant {n : ℕ} (a : Fin (n+1) → Bool)
    (h : ∀ i, a (finRotate (n+1) i) = a i) : a = fun _ => a 0 := by
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hrot : finRotate (n+1) (Fin.castSucc j) = j.succ := finRotate_of_lt j.isLt
    rw [← hrot, h, ih]

theorem wConstantProd {n : ℕ} (a b : Fin (n+1) → Bool) :
    ((∏ i, wC (a i) (b i)) * ∏ i, wC (!(a i)) (!(b ((finRotate (n+1)).symm i)))) =
    if (a = (fun _ => false) ∧ b = (fun _ => false)) ∨
       (a = (fun _ => true) ∧ b = (fun _ => true)) then (1 / 4 : ℝ) ^ (n+1) else 0 := by
  classical
  by_cases h : ∀ i, a i = b i ∧ a (finRotate (n+1) i) = b i
  · have hab : a = b := funext fun i => (h i).1
    subst b
    have ac := wRotate_constant a fun i => (h i).2
    have ha : a = (fun _ => false) ∨ a = (fun _ => true) := by
      cases h₀ : a 0 <;> rw [ac] <;> simp [h₀]
    rcases ha with ha | ha <;> subst a <;>
      simp [wC] <;> rw [← mul_inv, ← mul_pow] <;> norm_num
  · have hbad : ¬ ((a = (fun _ => false) ∧ b = (fun _ => false)) ∨
        (a = (fun _ => true) ∧ b = (fun _ => true))) := by
      rintro (⟨ha,hb⟩ | ⟨ha,hb⟩) <;> subst a <;> subst b <;> exact h (by simp)
    rw [if_neg hbad]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    by_cases h₁ : a i = b i
    · have hi' := hi h₁
      have hz : wC (!(a (finRotate (n+1) i)))
          (!(b ((finRotate (n+1)).symm (finRotate (n+1) i)))) = 0 := by
        rw [Equiv.symm_apply_apply, wC, ite_eq_right]
        intro hEq
        exact hi' (by simpa only [Bool.not_not] using congrArg Bool.not hEq)
      have hz' : (∏ j : Fin (n+1), wC (!(a j)) (!(b ((finRotate (n+1)).symm j)))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ _) hz
      rw [hz', mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg h₁ : wC (a i) (b i) = 0), zero_mul]

theorem wAePi {n : ℕ} (R : ℝ) : ∀ᵐ u ∂(SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi n (Set.Ioo 1 R)),
    ∀ i, u i ∈ Set.Ioo (1:ℝ) R := by
  rw [Filter.eventually_all]
  intro i
  exact (MeasureTheory.Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => MeasureTheory.volume.restrict (Set.Ioo (1:ℝ) R)) i).ae
    (MeasureTheory.ae_restrict_mem measurableSet_Ioo)

theorem wAeBox {n : ℕ} (R S : ℝ) : ∀ᵐ w ∂(wBox n (Set.Ioo 1 R) (Set.Ioo 1 S)),
    (∀ i, w.1 i ∈ Set.Ioo (1:ℝ) R) ∧ ∀ i, w.2 i ∈ Set.Ioo (1:ℝ) S := by
  exact ((MeasureTheory.Measure.quasiMeasurePreserving_fst).ae (wAePi (n := n) R)).and
    ((MeasureTheory.Measure.quasiMeasurePreserving_snd).ae (wAePi (n := n) S))

theorem wΓ_pos (x y : ℝ) (hx : 1 < x) (hy : 1 < y) : 0 ≤ wΓ x y := by
  unfold wΓ
  positivity

theorem wΓ_le (x y : ℝ) (hx : 1 < x) (hy : 1 < y) : |wΓ x y| ≤ 1 := by
  rw [abs_of_nonneg (wΓ_pos x y hx hy)]
  unfold wΓ
  have hp := Real.pi_gt_three
  rw [div_le_one₀ (show 0 < Real.pi * (x+y) by have := Real.pi_pos; positivity)]
  nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith) (show 0 ≤ x + y - 1 by linarith)]

theorem wΓ_meas : Measurable (Function.uncurry wΓ) := by
  unfold Function.uncurry wΓ
  fun_prop

noncomputable def wGraph {n : ℕ} (r : Equiv.Perm (Fin n)) (f g : Fin n → ℝ → ℝ)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∏ i, wΓ (w.1 i) (w.2 i) * wΓ (w.1 i) (w.2 (r i))) *
  ((∏ i, f i (w.1 i)) * ∏ i, g i (w.2 i))

theorem wGraph_int {n : ℕ} (R S : ℝ) (r : Equiv.Perm (Fin n)) (f g : Fin n → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (bf : ∀ i x, |f i x| ≤ 1) (bg : ∀ i x, |g i x| ≤ 1) :
    MeasureTheory.Integrable (wGraph r f g) (wBox n (Set.Ioo 1 R) (Set.Ioo 1 S)) := by
  haveI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (1:ℝ) R)) :=
    ⟨by simp [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo]⟩
  haveI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (1:ℝ) S)) :=
    ⟨by simp [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo]⟩
  have hm : Measurable (wGraph r f g) := by
    unfold wGraph
    apply Measurable.mul
    · apply Finset.measurable_prod
      intro i _
      have h₁ : Measurable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => w.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      have h₂ (j : Fin n) : Measurable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => w.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      exact (wΓ_meas.comp (h₁.prodMk (h₂ i))).mul (wΓ_meas.comp (h₁.prodMk (h₂ (r i))))
    · apply Measurable.mul
      · exact Finset.measurable_prod _ (fun i _ => (hf i).comp ((measurable_pi_apply i).comp measurable_fst))
      · exact Finset.measurable_prod _ (fun i _ => (hg i).comp ((measurable_pi_apply i).comp measurable_snd))
  refine MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [wAeBox (n := n) R S] with w hw
  simp only [wGraph, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_one₀ ?_ (by positivity) ?_
  · exact Finset.prod_le_one₀ (fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun i _ => mul_le_one₀ (wΓ_le _ _ (hw.1 i).1 (hw.2 i).1) (abs_nonneg _)
        (wΓ_le _ _ (hw.1 i).1 (hw.2 (r i)).1))
  · exact mul_le_one₀ (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => bf i _))
      (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
      (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => bg i _))

theorem wP_meas (e a b : Bool) : Measurable (wP e a b) := by
  unfold wP
  split
  · unfold wO
    split <;> fun_prop
  · exact measurable_const

theorem wTerm_int {n : ℕ} (R S : ℝ) (a b d e : Fin n → Bool) :
    MeasureTheory.Integrable (wBase (wF a b d) (wG a b e)) (wBox n (Set.Ioo 1 R) (Set.Ioo 1 S)) :=
  wGraph_int R S (finRotate n) _ _ (fun _ => wP_meas ..) (fun _ => wP_meas ..)
    (fun _ _ => wP_bound ..) (fun _ _ => wP_bound ..)

theorem wAssemble (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hBound : ∀ (R S : ℝ), 1 ≤ R → 1 ≤ S → ∀ (a b d e : Fin (n + 1) → Bool),
      (d ≠ (fun _ => false) ∨ e ≠ (fun _ => false)) →
      |∫ w, wBase (wF a b d) (wG a b e) w ∂(wBox (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S))| ≤
        c * Real.sqrt (1 + Real.log R + Real.log S)) :
    ∃ C : ℝ, ∀ R S : ℝ, 1 ≤ R → 1 ≤ S →
      |SphereLib.Analysis.cycMoment (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S) SphereLib.Slepian.sincKernel -
        2 / 4 ^ (n+1) * SphereLib.Analysis.cycMoment (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S) wΓ| ≤
          C * Real.sqrt (1 + Real.log R + Real.log S) := by
  classical
  let I := Fin (n+1) → Bool
  let z : I := fun _ => false
  let o : I := fun _ => true
  have hzo : z ≠ o := fun h => Bool.false_ne_true (congrFun h 0)
  refine ⟨(Fintype.card I : ℝ)^4 * c, ?_⟩
  intro R S hR hS
  let μ := wBox (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S)
  let T (a b d e : I) : ℝ := ∫ w, wBase (wF a b d) (wG a b e) w ∂μ
  let Q := SphereLib.Analysis.cycMoment (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S) wΓ
  have hExpand : SphereLib.Analysis.cycMoment (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S)
      SphereLib.Slepian.sincKernel = ∑ a : I, ∑ b : I, ∑ d : I, ∑ e : I, T a b d e := by
    rw [← SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixed_const]
    unfold SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixed
    change (∫ w, SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixedFun _ _ w ∂μ) = _
    let G (a b d e : I) := wBase (wF a b d) (wG a b e)
    have h₀ (a b d e : I) : MeasureTheory.Integrable (G a b d e) μ := wTerm_int R S ..
    have h₁ (a b d : I) : MeasureTheory.Integrable (fun w => ∑ e : I, G a b d e w) μ :=
      MeasureTheory.integrable_finsetSum _ fun e _ => h₀ a b d e
    have h₂ (a b : I) : MeasureTheory.Integrable (fun w => ∑ d : I, ∑ e : I, G a b d e w) μ :=
      MeasureTheory.integrable_finsetSum _ fun d _ => h₁ a b d
    have h₃ (a : I) : MeasureTheory.Integrable (fun w => ∑ b : I, ∑ d : I, ∑ e : I, G a b d e w) μ :=
      MeasureTheory.integrable_finsetSum _ fun b _ => h₂ a b
    change _ = ∑ a : I, ∑ b : I, ∑ d : I, ∑ e : I, ∫ w, G a b d e w ∂μ
    simp_rw [← MeasureTheory.integral_finsetSum _ (fun e _ => h₀ _ _ _ e),
      ← MeasureTheory.integral_finsetSum _ (fun d _ => h₁ _ _ d),
      ← MeasureTheory.integral_finsetSum _ (fun b _ => h₂ _ b),
      ← MeasureTheory.integral_finsetSum _ (fun a _ => h₃ a)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [wAeBox (n := n+1) R S] with w hw
    rw [SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixedFun,
      wFirstExpand w (fun i => (hw.1 i).1) (fun i => (hw.2 i).1)]
    simp only [wSecondExpand, G]
    rfl
  have hConst (a b : I) : T a b z z =
      if (a = z ∧ b = z) ∨ (a = o ∧ b = o) then (1/4 : ℝ)^(n+1) * Q else 0 := by
    unfold T
    have he (w : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) :
        wBase (wF a b z) (wG a b z) w =
        (if (a = z ∧ b = z) ∨ (a = o ∧ b = o) then (1/4 : ℝ)^(n+1) else 0) *
          SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixedFun (fun _ => wΓ) (fun _ => wΓ) w := by
      simp only [wBase, wF, wG, wP, z, Bool.false_eq_true, ite_false, wConstantProd,
        SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixedFun]
      exact mul_comm _ _
    simp_rw [he, MeasureTheory.integral_const_mul]
    change _ * SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixed _ _ _ _ = _
    rw [SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixed_const]
    by_cases h : (a = z ∧ b = z) ∨ (a = o ∧ b = o) <;> simp [h, Q]
  have hMain : (∑ a : I, ∑ b : I, T a b z z) = 2 / 4^(n+1) * Q := by
    simp_rw [hConst, show ∀ a b : I,
      (if (a = z ∧ b = z) ∨ (a = o ∧ b = o) then (1/4 : ℝ)^(n+1) * Q else 0) =
      (if a = z then (if b = z then (1/4 : ℝ)^(n+1) * Q else 0) else 0) +
      (if a = o then (if b = o then (1/4 : ℝ)^(n+1) * Q else 0) else 0) by
        intro a b
        by_cases ha : a = z
        · subst a; simp [hzo]
        · by_cases hao : a = o <;> simp [ha, hao, Ne.symm hzo]]
    simp [Finset.sum_add_distrib, Finset.sum_ite_irrel, ← one_div_pow, div_eq_mul_inv]
    ring
  rw [hExpand, ← hMain, ← Finset.sum_sub_distrib]
  let U (a b d e : I) := T a b d e - if d = z ∧ e = z then T a b z z else 0
  have hU (a b d e : I) : |U a b d e| ≤ c * Real.sqrt (1 + Real.log R + Real.log S) := by
    by_cases h : d = z ∧ e = z
    · rcases h with ⟨rfl,rfl⟩
      simpa [U] using mul_nonneg hc (Real.sqrt_nonneg (1 + Real.log R + Real.log S))
    · simpa [U, h, T] using hBound R S hR hS a b d e (not_and_or.mp h)
  have hUeq (a b : I) : (∑ d : I, ∑ e : I, U a b d e) =
      (∑ d : I, ∑ e : I, T a b d e) - T a b z z := by
    simp [U, Finset.sum_sub_distrib, ite_and, Finset.sum_ite_irrel]
  simp_rw [← Finset.sum_sub_distrib, ← hUeq]
  calc
    _ ≤ ∑ a : I, ∑ b : I, ∑ d : I, ∑ e : I, |U a b d e| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : I, ∑ b : I, ∑ d : I, ∑ e : I, c * Real.sqrt (1 + Real.log R + Real.log S) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun d _ =>
        Finset.sum_le_sum fun e _ => hU a b d e
    _ = _ := by simp; ring

noncomputable abbrev wμ (R : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo 1 R)

noncomputable def wDecay (x : ℝ) : ℝ := 1 / (1 + x)

noncomputable def wFlat (R : ℝ) : ℝ := (Real.sqrt (R-1))⁻¹

noncomputable def wRank (R : ℝ) (_x y : ℝ) : ℝ := wFlat R * wDecay y

theorem wPi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]

theorem wFlat_sq (R : ℝ) (hR : 1 < R) : (∫ _ : ℝ, wFlat R ^ 2 ∂wμ R) = 1 := by
  rw [MeasureTheory.integral_const, MeasureTheory.Measure.real, MeasureTheory.Measure.restrict_apply_univ,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, wFlat, inv_pow,
    Real.sq_sqrt (by linarith), mul_inv_cancel₀ (by linarith)]

theorem wDecay_sq (R : ℝ) (hR : 1 ≤ R) : (∫ x, wDecay x ^ 2 ∂wμ R) ≤ 1 := by
  have h := SphereLib.Internal.CapLaw.CauchyOscillatoryKernelBound.p160_weight_integral R hR
  exact (by simpa only [wDecay, one_div] using h : (∫ x, wDecay x ^ 2 ∂wμ R) ≤ 1/2).trans (by norm_num)

theorem wDecay_lp (R : ℝ) : MeasureTheory.MemLp wDecay 2 (wμ R) := by
  haveI : MeasureTheory.IsFiniteMeasure (wμ R) := ⟨by simp [wμ, Real.volume_Ioo]⟩
  have hm : Measurable wDecay := by unfold wDecay; fun_prop
  refine MeasureTheory.MemLp.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) (measurableSet_Ioo (a := (1:ℝ)) (b := R))] with x hx
  change x ∈ Set.Ioo (1:ℝ) R at hx
  have hx' := hx.1
  rw [Real.norm_eq_abs, wDecay, abs_of_nonneg (by positivity), div_le_one₀ (by positivity)]
  linarith

theorem wΓ_hs (R S : ℝ) : SphereLib.Analysis.IsHS (Set.Ioo 1 R) (Set.Ioo 1 S) wΓ := by
  haveI : MeasureTheory.IsFiniteMeasure (wμ R) := ⟨by simp [wμ, Real.volume_Ioo]⟩
  haveI : MeasureTheory.IsFiniteMeasure (wμ S) := ⟨by simp [wμ, Real.volume_Ioo]⟩
  apply (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cy_hs_prod _ _ _).mpr
  change MeasureTheory.MemLp (Function.uncurry wΓ) 2 ((wμ R).prod (wμ S))
  refine MeasureTheory.MemLp.of_bound wΓ_meas.aestronglyMeasurable 1 ?_
  have hx : ∀ᵐ x ∂wμ R, x ∈ Set.Ioo (1:ℝ) R := MeasureTheory.ae_restrict_mem measurableSet_Ioo
  have hy : ∀ᵐ y ∂wμ S, y ∈ Set.Ioo (1:ℝ) S := MeasureTheory.ae_restrict_mem measurableSet_Ioo
  filter_upwards [(MeasureTheory.Measure.quasiMeasurePreserving_fst).ae hx,
    (MeasureTheory.Measure.quasiMeasurePreserving_snd).ae hy] with p hp₁ hp₂
  rw [Real.norm_eq_abs]
  exact wΓ_le p.1 p.2 hp₁.1 hp₂.1

theorem wRank_hs (R S : ℝ) : SphereLib.Analysis.IsHS (Set.Ioo 1 R) (Set.Ioo 1 S) (wRank R) := by
  haveI : MeasureTheory.IsFiniteMeasure (wμ R) := ⟨by simp [wμ, Real.volume_Ioo]⟩
  exact SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.memLp_pair _ _ (fun _ => wFlat R) wDecay
    (MeasureTheory.memLp_const (wFlat R)) (wDecay_lp S)

theorem wRank_norm (R S : ℝ) (hR : 1 < R) (hS : 1 ≤ S) :
    SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS (Set.Ioo 1 R) (Set.Ioo 1 S) (wRank R) ≤ 1 := by
  unfold SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS SphereLib.Analysis.hsNormSq
  change Real.sqrt (∫ p : ℝ × ℝ, wRank R p.1 p.2 ^ 2 ∂
    ((MeasureTheory.volume.prod MeasureTheory.volume).restrict (Set.Ioo 1 R ×ˢ Set.Ioo 1 S))) ≤ 1
  rw [← MeasureTheory.Measure.prod_restrict]
  have he := MeasureTheory.integral_prod_mul (μ := wμ R) (ν := wμ S)
    (fun _ : ℝ => wFlat R ^ 2) (fun x => wDecay x ^ 2)
  simp only [wRank, mul_pow, he]
  change Real.sqrt ((∫ _ : ℝ, wFlat R ^ 2 ∂wμ R) * (∫ x, wDecay x ^ 2 ∂wμ S)) ≤ 1
  rw [wFlat_sq R hR, one_mul, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (wDecay_sq S hS)

-- OSC is used on the one integrated vertex, before taking absolute values on the other vertices.
theorem wOsc_slice (R a b : ℝ) (hR : 1 ≤ R) (ha : 1 < a) (hb : 1 < b) (c d : Bool) :
    |∫ x, wΓ x a * wΓ x b * wO c d x ∂wμ R| ≤ wDecay a * wDecay b := by
  have hosc := words_l3_merged R a b hR (by linarith) (by linarith)
  rw [← SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity.kform_interval_eq_set _ _ _ hR]
  have he (f : ℝ → ℝ) : (∫ x in (1:ℝ)..R, wΓ x a * wΓ x b * (f x / 2)) =
      ∫ x in (1:ℝ)..R, (f x / 2) / (Real.pi ^ 2 * (x + a) * (x + b)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' := (words_l2_uIcc R hR x hx).1
    unfold wΓ
    have h₁ : x + a ≠ 0 := by linarith
    have h₂ : x + b ≠ 0 := by linarith
    field_simp [Real.pi_ne_zero, h₁, h₂] <;> ring
  have hfac : 1 / (2 * Real.pi ^ 2 * (1 + a) * (1 + b)) ≤ wDecay a * wDecay b := by
    unfold wDecay
    have hp := wPi_ge
    have h₁ : 0 < 1 + a := by linarith
    have h₂ : 0 < 1 + b := by linarith
    rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le (mul_pos h₁ h₂)
    have hpi : 1 ≤ 2 * Real.pi ^ 2 := by nlinarith [sq_nonneg (Real.pi-1)]
    calc
      _ = 1 * (1+a) * (1+b) := by ring
      _ ≤ _ := by gcongr
  refine le_trans ?_ hfac
  cases c <;> cases d <;> simp only [wO, Bool.false_eq_true, Bool.true_eq_false,
    ite_eq_left, ite_eq_right, ite_true, ite_false, one_mul, neg_one_mul] <;>
    simp only [mul_neg, intervalIntegral.integral_neg, abs_neg, he] <;>
    first | exact hosc.1 | exact hosc.2

noncomputable def wMix {n : ℕ} (r : Equiv.Perm (Fin n)) (A B : Fin n → ℝ → ℝ → ℝ)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∏ i, A i (w.1 i) (w.2 i) * B i (w.1 i) (w.2 (r i))

theorem wMix_int {n : ℕ} (s t : Set ℝ) (r : Equiv.Perm (Fin n)) (A B : Fin n → ℝ → ℝ → ℝ)
    (hA : ∀ i, SphereLib.Analysis.IsHS s t (A i)) (hB : ∀ i, SphereLib.Analysis.IsHS s t (B i)) :
    MeasureTheory.Integrable (wMix r A B) (wBox n s t) := by
  have h := (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cy_match_mem s t (Equiv.refl (Fin n)) A hA).mul (r := 1)
    (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cy_match_mem s t r B hB)
  apply MeasureTheory.memLp_one_iff_integrable.mp
  convert h using 1
  funext w
  simp [wMix, Finset.prod_mul_distrib, Pi.mul_apply]

noncomputable def wEdge {n : ℕ} (i : Fin n) (K : ℝ → ℝ → ℝ) (j : Fin n) : ℝ → ℝ → ℝ :=
  if j = i then K else wΓ

theorem wRow_compare {n : ℕ} (R S : ℝ) (hR : 1 < R)
    (r : Equiv.Perm (Fin (n+1))) (f g : Fin (n+1) → ℝ → ℝ) (i : Fin (n+1))
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (bf : ∀ j x, |f j x| ≤ 1) (bg : ∀ j x, |g j x| ≤ 1)
    (osc : ∀ a b : ℝ, 1 < a → 1 < b →
      |∫ x, wΓ x a * wΓ x b * f i x ∂wμ R| ≤ wDecay a * wDecay b) :
    |∫ w, wGraph r f g w ∂wBox (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S)| ≤
      ∫ w, wMix r (wEdge i (wRank R)) (wEdge i (wRank R)) w
        ∂wBox (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S) := by
  haveI : MeasureTheory.IsFiniteMeasure (wμ R) := ⟨by simp [wμ, Real.volume_Ioo]⟩
  haveI : MeasureTheory.IsFiniteMeasure (wμ S) := ⟨by simp [wμ, Real.volume_Ioo]⟩
  haveI : MeasureTheory.IsFiniteMeasure (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi n (Set.Ioo 1 R)) := by
    change MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.pi (fun _ : Fin n => wμ R))
    infer_instance
  haveI : MeasureTheory.IsFiniteMeasure (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi (n+1) (Set.Ioo 1 S)) := by
    change MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.pi (fun _ : Fin (n+1) => wμ S))
    infer_instance
  haveI : MeasureTheory.SigmaFinite (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi n (Set.Ioo 1 R)) :=
    MeasureTheory.IsFiniteMeasure.toSigmaFinite _
  haveI : MeasureTheory.SigmaFinite (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi (n+1) (Set.Ioo 1 S)) :=
    MeasureTheory.IsFiniteMeasure.toSigmaFinite _
  haveI : MeasureTheory.SFinite (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi n (Set.Ioo 1 R)) :=
    inferInstance
  haveI : MeasureTheory.SFinite (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi (n+1) (Set.Ioo 1 S)) :=
    inferInstance
  let T (p : ℝ × ((Fin n → ℝ) × (Fin (n+1) → ℝ))) :=
    (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2.1, p.2.2)
  let νrest := (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi n (Set.Ioo 1 R)).prod
    (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi (n+1) (Set.Ioo 1 S))
  have m₁ := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => wμ R) i).symm
  have m₂ := MeasureTheory.measurePreserving_prodAssoc (wμ R)
    (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi n (Set.Ioo 1 R))
    (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi (n+1) (Set.Ioo 1 S))
  have mp := (m₁.prod (MeasureTheory.MeasurePreserving.id
    (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi (n+1) (Set.Ioo 1 S)))).comp m₂.symm
  have me : MeasurableEmbedding T :=
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm.prodCongr
      (MeasurableEquiv.refl (Fin (n+1) → ℝ))).measurableEmbedding.comp
      (MeasurableEquiv.prodAssoc : (ℝ × (Fin n → ℝ)) × (Fin (n+1) → ℝ) ≃ᵐ
        ℝ × ((Fin n → ℝ) × (Fin (n+1) → ℝ))).symm.measurableEmbedding
  have mp' : MeasureTheory.MeasurePreserving T ((wμ R).prod νrest)
      (wBox (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S)) := mp
  let A := wEdge i (wRank R)
  have hs : ∀ j, SphereLib.Analysis.IsHS (Set.Ioo 1 R) (Set.Ioo 1 S) (A j) := by
    intro j
    by_cases h : j = i <;> simp [A, wEdge, h, wRank_hs, wΓ_hs]
  let F := wGraph r f g ∘ T
  let G := wMix r A A ∘ T
  have hF : MeasureTheory.Integrable F ((wμ R).prod νrest) :=
    (mp'.integrable_comp_emb me).mpr (wGraph_int R S r f g hf hg bf bg)
  have hG : MeasureTheory.Integrable G ((wμ R).prod νrest) :=
    (mp'.integrable_comp_emb me).mpr (wMix_int _ _ r A A hs hs)
  rw [← mp'.integral_comp me, ← mp'.integral_comp me]
  change |∫ z, F z ∂(wμ R).prod νrest| ≤ ∫ z, G z ∂(wμ R).prod νrest
  rw [MeasureTheory.integral_prod_symm F hF, MeasureTheory.integral_prod_symm G hG]
  refine le_trans (MeasureTheory.abs_integral_le_integral_abs (μ := νrest) (f := fun p => ∫ x, F (x,p) ∂wμ R)) ?_
  apply MeasureTheory.integral_mono_ae hF.integral_prod_right.abs hG.integral_prod_right
  have hbox : ∀ᵐ p ∂νrest, (∀ j, p.1 j ∈ Set.Ioo (1:ℝ) R) ∧ ∀ j, p.2 j ∈ Set.Ioo (1:ℝ) S :=
    ((MeasureTheory.Measure.quasiMeasurePreserving_fst).ae (wAePi (n := n) R)).and
      ((MeasureTheory.Measure.quasiMeasurePreserving_snd).ae (wAePi (n := n+1) S))
  filter_upwards [hbox] with p hp
  let H := ∏ j : Fin n, wΓ (p.1 j) (p.2 (i.succAbove j)) * wΓ (p.1 j) (p.2 (r (i.succAbove j)))
  let M := (∏ j : Fin n, f (i.succAbove j) (p.1 j)) * ∏ j : Fin (n+1), g j (p.2 j)
  let a := p.2 i
  let b := p.2 (r i)
  have hleft (x : ℝ) : F (x,p) = H * M * (wΓ x a * wΓ x b * f i x) := by
    simp only [F, T, wGraph, Function.comp_apply]
    rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove (fun j => f j _) i]
    simp only [Function.comp_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    change _ * H * (_ * _ * _) = _
    dsimp [a,b,M]
    ring
  have hright (x : ℝ) : G (x,p) = (H * (wDecay a * wDecay b)) * wFlat R ^ 2 := by
    simp only [G, T, wMix, Function.comp_apply]
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Function.comp_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hnot (j : Fin n) : i.succAbove j ≠ i := Fin.succAbove_ne _ _
    simp only [A, wEdge, ite_true, hnot, ite_false]
    change _ * H = _
    unfold wRank
    ring
  simp only [hleft, hright, MeasureTheory.integral_const_mul, wFlat_sq R hR, mul_one, Real.norm_eq_abs,
    abs_mul]
  have Hpos : 0 ≤ H := Finset.prod_nonneg fun j _ =>
    mul_nonneg (wΓ_pos _ _ (hp.1 j).1 (hp.2 _).1) (wΓ_pos _ _ (hp.1 j).1 (hp.2 _).1)
  have Mbd : |M| ≤ 1 := by
    simp only [M, abs_mul, Finset.abs_prod]
    exact mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => bf _ _))
      (by positivity) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => bg _ _))
  rw [abs_of_nonneg Hpos]
  calc
    _ ≤ (H * 1) * |∫ x, wΓ x a * wΓ x b * f i x ∂wμ R| := by gcongr
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (osc a b (hp.2 _).1 (hp.2 _).1) Hpos

theorem wRank_form (R S : ℝ) (hR : 1 < R) (hS : 1 ≤ S) :
    SphereLib.Analysis.FormBound (Set.Ioo 1 R) (Set.Ioo 1 S) (wRank R) 1 := by
  intro f g hf hg
  haveI : MeasureTheory.IsFiniteMeasure (wμ R) := ⟨by simp [wμ, Real.volume_Ioo]⟩
  have h₁ := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cy_cs_measure (wμ R) f
    (fun _ => wFlat R) hf (MeasureTheory.memLp_const (wFlat R))
  have h₂ := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cy_cs_measure (wμ S) g wDecay hg (wDecay_lp S)
  unfold SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyL2 at h₁ h₂
  rw [wFlat_sq R hR, Real.sqrt_one, mul_one] at h₁
  have h₃ : |∫ y, g y * wDecay y ∂wμ S| ≤ Real.sqrt (∫ y, g y ^ 2 ∂wμ S) :=
    h₂.trans ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (wDecay_sq S hS)).trans_eq Real.sqrt_one)
      (Real.sqrt_nonneg _)).trans_eq (mul_one _))
  have he : (∫ p : ℝ × ℝ in Set.Ioo 1 R ×ˢ Set.Ioo 1 S, f p.1 * wRank R p.1 p.2 * g p.2) =
      (∫ x, f x * wFlat R ∂wμ R) * (∫ y, g y * wDecay y ∂wμ S) := by
    change (∫ p : ℝ × ℝ, _ ∂((MeasureTheory.volume.prod MeasureTheory.volume).restrict _)) = _
    rw [← MeasureTheory.Measure.prod_restrict, ← MeasureTheory.integral_prod_mul]
    congr 1
    funext p
    unfold wRank
    ring
  rw [he, abs_mul, one_mul]
  exact mul_le_mul h₁ h₃ (abs_nonneg _) (Real.sqrt_nonneg _)

theorem wΓ_symm (x y : ℝ) : wΓ x y = wΓ y x := by unfold wΓ; rw [add_comm x y]

theorem wGraph_swap {n : ℕ} (r : Equiv.Perm (Fin n)) (f g : Fin n → ℝ → ℝ)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    wGraph r f g w = wGraph r.symm g f w.swap := by
  have he := Equiv.prod_comp r (fun i => wΓ (w.2 i) (w.1 (r.symm i)))
  simp only [Equiv.symm_apply_apply] at he
  simp only [wGraph, Finset.prod_mul_distrib, Prod.fst_swap, Prod.snd_swap, ← he]
  have h1 : (∏ i, wΓ (w.1 i) (w.2 i)) = ∏ i, wΓ (w.2 i) (w.1 i) :=
    Finset.prod_congr rfl (fun i _ => wΓ_symm ..)
  have h2 : (∏ i, wΓ (w.1 i) (w.2 (r i))) = ∏ i, wΓ (w.2 (r i)) (w.1 i) :=
    Finset.prod_congr rfl (fun i _ => wΓ_symm ..)
  rw [h1, h2, mul_comm (∏ i, f i (w.1 i))]

theorem wMix_swap {n : ℕ} (r : Equiv.Perm (Fin n)) (i : Fin n) (K : ℝ → ℝ → ℝ)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    wMix r.symm (wEdge i K) (wEdge i K) w.swap =
      wMix r (wEdge i (fun x y => K y x)) (fun j => wEdge i (fun x y => K y x) (r j)) w := by
  unfold wMix
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [wEdge, hj, wΓ_symm]
  · simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← Equiv.prod_comp r (fun j => wEdge i K j (w.2 j) (w.1 (r.symm j)))]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Equiv.symm_apply_apply, Prod.fst_swap, Prod.snd_swap]
    by_cases hj : r j = i <;> simp [wEdge, hj, wΓ_symm]

theorem wRank_trans_norm (R S : ℝ) (hR : 1 < R) (hS : 1 ≤ S) :
    SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS (Set.Ioo 1 S) (Set.Ioo 1 R)
      (fun x y => wRank R y x) ≤ 1 := by
  have h := wRank_norm R S hR hS
  unfold SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS SphereLib.Analysis.hsNormSq at h ⊢
  change Real.sqrt (∫ p : ℝ × ℝ, wRank R p.2 p.1 ^ 2 ∂
    ((MeasureTheory.volume.prod MeasureTheory.volume).restrict (Set.Ioo 1 S ×ˢ Set.Ioo 1 R))) ≤ 1
  change Real.sqrt (∫ p : ℝ × ℝ, wRank R p.1 p.2 ^ 2 ∂
    ((MeasureTheory.volume.prod MeasureTheory.volume).restrict (Set.Ioo 1 R ×ˢ Set.Ioo 1 S))) ≤ 1 at h
  rw [← MeasureTheory.Measure.prod_restrict] at h ⊢
  rw [← MeasureTheory.integral_prod_swap]
  exact h

theorem wΓ_norm (R S : ℝ) (hR : 1 ≤ R) (hS : 1 ≤ S) :
    SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS (Set.Ioo 1 R) (Set.Ioo 1 S) wΓ ≤
      Real.sqrt (1 + Real.log R + Real.log S) := by
  apply Real.sqrt_le_sqrt
  exact (words_l2_gamma_hs R S hR hS).trans (mul_le_of_le_one_left
    (by linarith [Real.log_nonneg hR, Real.log_nonneg hS]) (by
      apply (div_le_one₀ (sq_pos_of_pos Real.pi_pos)).mpr
      nlinarith [wPi_ge, sq_nonneg (Real.pi - 1)]))

theorem wGraph_bound {n : ℕ} (R S : ℝ) (hR : 1 < R) (hS : 1 < S)
    (f g : Fin (n+1) → ℝ → ℝ)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (bf : ∀ j x, |f j x| ≤ 1) (bg : ∀ j x, |g j x| ≤ 1)
    (osc : (∃ i a b, f i = wO a b) ∨ (∃ i a b, g i = wO a b)) :
    |∫ w, wGraph (finRotate (n+1)) f g w ∂wBox (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S)| ≤
      Real.sqrt (1 + Real.log R + Real.log S) := by
  let r := finRotate (n+1)
  let s := Set.Ioo (1:ℝ) R
  let t := Set.Ioo (1:ℝ) S
  have hΓ := wΓ_hs R S
  have hform : SphereLib.Analysis.FormBound s t wΓ 1 := words_l5_formbound R S (by linarith) (by linarith)
  have hlog : 1 ≤ Real.sqrt (1 + Real.log R + Real.log S) := by
    calc
      _ = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [Real.log_nonneg hR.le, Real.log_nonneg hS.le])
  rcases osc with ⟨i,a,b,h⟩ | ⟨i,a,b,h⟩
  · refine (wRow_compare R S hR r f g i hf hg bf bg (by
      rw [h]; exact fun x y hx hy => wOsc_slice R x y hR.le hx hy a b)).trans ?_
    let A := wEdge i (wRank R)
    have ha (j : Fin (n+1)) : SphereLib.Analysis.IsHS s t (A j) := by
      by_cases hj : j = i <;> simp [A, wEdge, hj, hΓ, s, t, wRank_hs]
    have hb (j : Fin (n+1)) (hj : j ≠ i) : SphereLib.Analysis.FormBound s t (A j) 1 := by
      simpa only [A, wEdge, ite_eq_right hj] using hform
    change SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixed s t A A ≤ _
    refine (le_abs_self _).trans ((SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixed_bound
      s t i A A ha ha hb hb).trans ?_)
    have hn := wRank_norm R S hR hS.le
    have hh : SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS s t (A i) ≤ 1 := by
      simpa only [s, t, A, wEdge, ite_true, eq_self] using hn
    exact (mul_le_one₀ hh (Real.sqrt_nonneg _) hh).trans hlog
  · let K : ℝ → ℝ → ℝ := fun x y => wRank S y x
    let A := wEdge i K
    let B := fun j => A (r j)
    have he (w : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := wGraph_swap r f g w
    have heq : (∫ w, wGraph r f g w ∂wBox (n+1) s t) =
        ∫ w, wGraph r.symm g f w ∂wBox (n+1) t s := by
      simp_rw [he]
      exact MeasureTheory.integral_prod_swap (wGraph r.symm g f)
    change |∫ w, wGraph r f g w ∂wBox (n+1) s t| ≤ _
    rw [heq]
    refine (wRow_compare S R hS r.symm g f i hg hf bg bf (by
      rw [h]; exact fun x y hx hy => wOsc_slice S x y hS.le hx hy a b)).trans ?_
    have hw : (∫ w, wMix r.symm (wEdge i (wRank S)) (wEdge i (wRank S)) w ∂wBox (n+1) t s) =
        SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixed s t A B := by
      have hswap := (MeasureTheory.integral_prod_swap
        (μ := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi (n+1) t)
        (ν := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyPi (n+1) s)
        (wMix r.symm (wEdge i (wRank S)) (wEdge i (wRank S)))).symm
      refine hswap.trans ?_
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with w
      exact wMix_swap r i (wRank S) w
    rw [hw]
    have hK := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cy_hs_transpose t s (wRank S) (wRank_hs S R)
    have hFK := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cy_form_transpose t s (wRank S)
      (wRank_form S R hS hR.le)
    have ha (j : Fin (n+1)) : SphereLib.Analysis.IsHS s t (A j) := by
      by_cases hj : j = i
      · simpa only [A, wEdge, ite_eq_left hj] using hK
      · simpa only [A, wEdge, ite_eq_right hj] using hΓ
    have hb (j : Fin (n+1)) : SphereLib.Analysis.FormBound s t (A j) 1 := by
      by_cases hj : j = i
      · simpa only [A, wEdge, ite_eq_left hj] using hFK
      · simpa only [A, wEdge, ite_eq_right hj] using hform
    refine (le_abs_self _).trans ((SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyMixed_bound
      s t i A B ha (fun j => ha (r j)) (fun j _ => hb j) (fun j _ => hb (r j))).trans ?_)
    have hA : SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS s t (A i) ≤ 1 := by
      simpa only [A, wEdge, ite_true, eq_self] using wRank_trans_norm S R hS hR.le
    have hB : SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS s t (B i) ≤
        Real.sqrt (1 + Real.log R + Real.log S) := by
      by_cases hi : r i = i
      · simpa only [B, hi] using hA.trans hlog
      · simpa only [B, A, wEdge, ite_eq_right hi] using wΓ_norm R S hR.le hS.le
    exact (mul_le_mul hA hB (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
    |SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) SphereLib.Slepian.sincKernel -
        2 / 4 ^ n * SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
          (fun u v => 1 / (Real.pi * (u + v)))| ≤
      C * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    change ∃ C : ℝ, ∀ R S : ℝ, 1 ≤ R → 1 ≤ S →
      |SphereLib.Analysis.cycMoment (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S) SphereLib.Slepian.sincKernel -
        2 / 4 ^ (n+1) * SphereLib.Analysis.cycMoment (n+1) (Set.Ioo 1 R) (Set.Ioo 1 S) wΓ| ≤
      C * Real.sqrt (1 + Real.log R + Real.log S)
    apply wAssemble n 1 zero_le_one
    intro R S hR hS a b d e hnz
    simp only [one_mul]
    have hpi : (Set.pi Set.univ (fun _ : Fin (n+1) => Set.Ioo (1:ℝ) 1)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact lt_irrefl _ (lt_trans (hw 0 trivial).1 (hw 0 trivial).2)
    rcases hR.eq_or_lt with h | hR
    · subst R
      rw [wBox, SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyBox_eq, hpi, Set.empty_prod]
      simp
    rcases hS.eq_or_lt with h | hS
    · subst S
      rw [wBox, SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyBox_eq, hpi, Set.prod_empty]
      simp
    apply wGraph_bound R S hR hS _ _ (fun _ => wP_meas ..) (fun _ => wP_meas ..)
      (fun _ _ => wP_bound ..) (fun _ _ => wP_bound ..)
    rcases hnz with hd | he
    · left
      obtain ⟨i, hi⟩ : ∃ i, d i = true := by
        by_contra h
        apply hd
        funext i
        cases hv : d i
        · rfl
        · exact False.elim (h ⟨i, hv⟩)
      exact ⟨i, a i, b i, by simp only [wF, hi]; rfl⟩
    · right
      obtain ⟨i, hi⟩ : ∃ i, e i = true := by
        by_contra h
        apply he
        funext i
        cases hv : e i
        · rfl
        · exact False.elim (h ⟨i, hv⟩)
      exact ⟨i, !(a i), !(b ((finRotate (n+1)).symm i)), by simp only [wG, hi]; rfl⟩


end SphereLib.Internal.CapLaw.SincCycleMomentLaw
