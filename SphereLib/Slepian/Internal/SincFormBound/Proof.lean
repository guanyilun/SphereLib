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
import SphereLib.Analysis.Internal.HilbertInequality.Proof

/-! The proof of `SincFormBound`. -/

namespace SphereLib.Slepian.Internal.SincFormBound.Proof

theorem sincKernel_isHS (R₁ R₂ : ℝ) (_hR₁ : 0 < R₁) (_hR₂ : 0 < R₂) :
    SphereLib.Analysis.IsHS (Set.Ioo 0 R₁) (Set.Ioo 0 R₂)
      SphereLib.Slepian.sincKernel := by
  classical
  let s : Set ℝ := Set.Ioo 0 R₁
  let t : Set ℝ := Set.Ioo 0 R₂
  let μ : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.restrict (s ×ˢ t)
  have hμ : MeasureTheory.IsFiniteMeasure μ := by
    change MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (s ×ˢ t))
    rw [MeasureTheory.isFiniteMeasure_restrict]
    have hv : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
        MeasureTheory.volume.prod MeasureTheory.volume := rfl
    rw [hv, MeasureTheory.Measure.prod_prod]
    simp only [s, t, Real.volume_Ioo, sub_zero]
    apply ENNReal.mul_ne_top <;> simp
  have hk (p : ℝ × ℝ) :
      SphereLib.Slepian.sincKernel p.1 p.2 = Real.sinc (p.1 + p.2) / Real.pi := by
    by_cases h : p.1 + p.2 = 0
    · simp [SphereLib.Slepian.sincKernel, h, Real.sinc_zero]
    · rw [SphereLib.Slepian.sincKernel, ite_eq_right h, Real.sinc_of_ne_zero h]
      field_simp [h, Real.pi_ne_zero]
  have hcont : Continuous (fun p : ℝ × ℝ => Real.sinc (p.1 + p.2) / Real.pi) := by
    exact (Real.continuous_sinc.comp (continuous_fst.add continuous_snd)).div_const Real.pi
  have hkcont : Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.sincKernel p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ => SphereLib.Slepian.sincKernel p.1 p.2) =
        (fun p => Real.sinc (p.1 + p.2) / Real.pi) := funext hk
    rw [heq]
    exact hcont
  have hbound : ∀ᵐ p ∂μ, ‖SphereLib.Slepian.sincKernel p.1 p.2‖ ≤ 1 / Real.pi := by
    filter_upwards [] with p
    rw [Real.norm_eq_abs, hk p, abs_div, abs_of_pos Real.pi_pos]
    exact (div_le_div_iff₀ Real.pi_pos Real.pi_pos).2
      (mul_le_mul_of_nonneg_right
        (Real.abs_sinc_le_one (p.1 + p.2)) (le_of_lt Real.pi_pos))
  change MeasureTheory.MemLp
    (fun p : ℝ × ℝ => SphereLib.Slepian.sincKernel p.1 p.2) 2 μ
  exact @MeasureTheory.MemLp.of_bound (ℝ × ℝ) ℝ inferInstance 2 μ
    inferInstance hμ _ hkcont.aestronglyMeasurable (1 / Real.pi) hbound

theorem sincKernel_uncurry_cont :
    Continuous (Function.uncurry (fun u v : ℝ => SphereLib.Slepian.sincKernel u v)) := by
  have hk (p : ℝ × ℝ) :
      SphereLib.Slepian.sincKernel p.1 p.2 = Real.sinc (p.1 + p.2) / Real.pi := by
    by_cases h : p.1 + p.2 = 0
    · simp [SphereLib.Slepian.sincKernel, h, Real.sinc_zero]
    · rw [SphereLib.Slepian.sincKernel, ite_eq_right h, Real.sinc_of_ne_zero h]
      field_simp [h, Real.pi_ne_zero]
  have heq : (fun p : ℝ × ℝ => SphereLib.Slepian.sincKernel p.1 p.2) =
      (fun p => Real.sinc (p.1 + p.2) / Real.pi) := funext hk
  have hcont : Continuous (fun p : ℝ × ℝ => Real.sinc (p.1 + p.2) / Real.pi) :=
    (Real.continuous_sinc.comp (continuous_fst.add continuous_snd)).div_const Real.pi
  have h : Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.sincKernel p.1 p.2) := by
    rw [heq]; exact hcont
  have heq2 : Function.uncurry (fun u v : ℝ => SphereLib.Slepian.sincKernel u v)
      = (fun p : ℝ × ℝ => SphereLib.Slepian.sincKernel p.1 p.2) := rfl
  rw [heq2]
  exact h

theorem sinc_bound (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    |SphereLib.Slepian.sincKernel u v| ≤ 1 / (Real.pi * (u + v)) := by
  have hpos : 0 < u + v := add_pos hu hv
  have hne : u + v ≠ 0 := ne_of_gt hpos
  have hden : 0 < Real.pi * (u + v) := mul_pos Real.pi_pos hpos
  have h : SphereLib.Slepian.sincKernel u v = Real.sin (u + v) / (Real.pi * (u + v)) := by
    simp [SphereLib.Slepian.sincKernel, hne]
  rw [h, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one (u + v)) (le_of_lt hden)

theorem sinc_abs_bound (f g : ℝ → ℝ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    |f u * SphereLib.Slepian.sincKernel u v * g v|
      ≤ |f u| * (1 / (Real.pi * (u + v))) * |g v| := by
  have h1 : |f u * SphereLib.Slepian.sincKernel u v * g v|
      = |f u| * |SphereLib.Slepian.sincKernel u v| * |g v| := by
    rw [abs_mul, abs_mul]
  have h2 : |SphereLib.Slepian.sincKernel u v| ≤ 1 / (Real.pi * (u + v)) :=
    sinc_bound u v hu hv
  rw [h1]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg (f u))) (abs_nonneg (g v))

theorem memLp_abs (s : Set ℝ) (f : ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s)) :
    MeasureTheory.MemLp (fun x => |f x|) 2 (MeasureTheory.volume.restrict s) := by
  have h1 : MeasureTheory.MemLp (fun x => ‖f x‖) 2 (MeasureTheory.volume.restrict s) :=
    MeasureTheory.MemLp.norm hf
  have h2 : (fun x => ‖f x‖) = (fun x => |f x|) := funext (fun x => Real.norm_eq_abs (f x))
  rw [← h2]
  exact h1

theorem main : ∀ R₁ R₂ : ℝ, 0 < R₁ → 0 < R₂ →
  SphereLib.Analysis.IsHS (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel ∧
    SphereLib.Analysis.FormBound (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel 1 := by
  intro R₁ R₂ hR₁ hR₂
  constructor
  · exact sincKernel_isHS R₁ R₂ hR₁ hR₂
  · intro f g hf hg
    have hprod : MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)
        = (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
            (MeasureTheory.volume.restrict (Set.Ioo 0 R₂)) := by
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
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
    have hKsm : MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × ℝ => SphereLib.Slepian.sincKernel p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
          (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) := by
      refine MeasureTheory.AEStronglyMeasurable.congr
        sincKernel_uncurry_cont.aestronglyMeasurable ?_
      filter_upwards with p
      rfl
    have hcore : MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × ℝ => f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2)
        ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
          (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) :=
      (hfm.mul hKsm).mul hgm
    have hsm_abs : MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × ℝ => |f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2|)
        (MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)) := by
      rw [hprod]
      refine MeasureTheory.AEStronglyMeasurable.congr
        (MeasureTheory.AEStronglyMeasurable.norm hcore) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
    have hsm_H : MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × ℝ => |f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|)
        (MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)) := by
      rw [hprod]
      have ha : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => |f p.1|)
          ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
            (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) := by
        refine MeasureTheory.AEStronglyMeasurable.congr hfm.norm ?_
        filter_upwards with p
        rw [Real.norm_eq_abs]
      have hb : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => |g p.2|)
          ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
            (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) := by
        refine MeasureTheory.AEStronglyMeasurable.congr hgm.norm ?_
        filter_upwards with p
        rw [Real.norm_eq_abs]
      have hk : MeasureTheory.AEStronglyMeasurable
          (fun p : ℝ × ℝ => 1 / (Real.pi * (p.1 + p.2)))
          ((MeasureTheory.volume.restrict (Set.Ioo 0 R₁)).prod
            (MeasureTheory.volume.restrict (Set.Ioo 0 R₂))) :=
        (by fun_prop : Measurable
          (Function.uncurry (fun u v : ℝ => 1 / (Real.pi * (u + v))))).aestronglyMeasurable
      exact (ha.mul hk).mul hb
    have hnn_H : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)]
        (fun p : ℝ × ℝ => |f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|) := by
      refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
      intro p hp
      have hp1 : 0 < p.1 := (Set.mem_prod.mp hp).1.1
      have hp2 : 0 < p.2 := (Set.mem_prod.mp hp).2.1
      have hK : 0 ≤ 1 / (Real.pi * (p.1 + p.2)) :=
        div_nonneg zero_le_one (le_of_lt (mul_pos Real.pi_pos (add_pos hp1 hp2)))
      exact mul_nonneg (mul_nonneg (abs_nonneg _) hK) (abs_nonneg _)
    have hnn_abs : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)]
        (fun p : ℝ × ℝ => |f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2|) :=
      MeasureTheory.ae_restrict_of_forall_mem (by measurability) (fun p _ => abs_nonneg _)
    -- pointwise AM-GM bound for the majorant kernel
    have hpt : ∀ p : ℝ × ℝ, p ∈ Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂ →
        ENNReal.ofReal (|f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|)
          ≤ ENNReal.ofReal (1 / 2) *
              ENNReal.ofReal (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
            + ENNReal.ofReal (1 / 2) *
              ENNReal.ofReal (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1)))) := by
      intro p hp
      have hp1 : 0 < p.1 := (Set.mem_prod.mp hp).1.1
      have hp2 : 0 < p.2 := (Set.mem_prod.mp hp).2.1
      have hK : 0 < 1 / (Real.pi * (p.1 + p.2)) := by positivity
      have hw : 0 < Real.sqrt (p.1 / p.2) := Real.sqrt_pos.mpr (div_pos hp1 hp2)
      have htwo := SphereLib.Analysis.Internal.HilbertInequality.Proof.two_mul_le
        (f p.1) (g p.2) 1 (Real.sqrt (p.1 / p.2)) (1 / (Real.pi * (p.1 + p.2)))
        (le_of_lt hK) (by norm_num) hw
      rw [SphereLib.Analysis.Internal.HilbertInequality.Proof.conv_row p.1 p.2,
        SphereLib.Analysis.Internal.HilbertInequality.Proof.conv_col p.1 p.2 hp1 hp2] at htwo
      have hsplit : (1 / (2 * 1)) = (1 / 2 : ℝ) := by norm_num
      rw [hsplit] at htwo
      have hnn1 : 0 ≤ (1 / 2 : ℝ) *
          (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2)))) := by positivity
      have hnn2 : 0 ≤ (1 / 2 : ℝ) *
          (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1)))) := by positivity
      refine le_trans (ENNReal.ofReal_le_ofReal htwo) ?_
      rw [ENNReal.ofReal_add hnn1 hnn2,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1 / 2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1 / 2)]
    -- integrate the AM-GM bound
    have hfsq : MeasureTheory.IntegrableOn (fun x : ℝ => f x ^ 2) (Set.Ioo 0 R₁)
        MeasureTheory.volume := MeasureTheory.MemLp.integrable_sq hf
    have hgsq : MeasureTheory.IntegrableOn (fun y : ℝ => g y ^ 2) (Set.Ioo 0 R₂)
        MeasureTheory.volume := MeasureTheory.MemLp.integrable_sq hg
    have hA : ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
        ≤ ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, f x ^ 2) :=
      SphereLib.Analysis.Internal.HilbertInequality.Proof.lintegral_row_bound (fun x => f x ^ 2) R₁ R₂ hR₁ hR₂
        hfsq (fun x _ => sq_nonneg _)
    have hB : ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1))))
        ≤ ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, g y ^ 2) :=
      SphereLib.Analysis.Internal.HilbertInequality.Proof.lintegral_col_bound (fun y => g y ^ 2) R₁ R₂ hR₁ hR₂
        hgsq (fun y _ => sq_nonneg _)
    have hmono : ∀ᵐ p ∂(MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)),
        ENNReal.ofReal (|f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|)
          ≤ ENNReal.ofReal (1 / 2) *
              ENNReal.ofReal (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
            + ENNReal.ofReal (1 / 2) *
              ENNReal.ofReal (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1)))) :=
      MeasureTheory.ae_restrict_of_forall_mem (by measurability) hpt
    have hle : ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal (|f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|)
        ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, f x ^ 2)
          + ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, g y ^ 2) := by
      refine le_trans (MeasureTheory.lintegral_mono_ae hmono) ?_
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
          · exact (MeasureTheory.MemLp.integrable_sq hf).aestronglyMeasurable.comp_quasiMeasurePreserving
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
          (fun p : ℝ × ℝ => ENNReal.ofReal (1 / 2) * ENNReal.ofReal
            (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2)))))
          (MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)) :=
        hAe.const_mul (ENNReal.ofReal (1 / 2))
      rw [MeasureTheory.lintegral_add_left' hAe1 _]
      rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hA' : ENNReal.ofReal (1 / 2) *
          ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
            ENNReal.ofReal (f p.1 ^ 2 * (Real.sqrt (p.1 / p.2) / (Real.pi * (p.1 + p.2))))
          ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∫ x in Set.Ioo 0 R₁, f x ^ 2) :=
        mul_le_mul_of_nonneg_left hA bot_le
      have hB' : ENNReal.ofReal (1 / 2) *
          ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
            ENNReal.ofReal (g p.2 ^ 2 * (Real.sqrt (p.2 / p.1) / (Real.pi * (p.2 + p.1))))
          ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∫ y in Set.Ioo 0 R₂, g y ^ 2) :=
        mul_le_mul_of_nonneg_left hB bot_le
      exact add_le_add hA' hB'
    have hne : (∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
        ENNReal.ofReal (|f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ hle
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
    -- step 1: absolute value of the integral
    have h1 : |∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2|
        ≤ ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          |f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2| :=
      MeasureTheory.abs_integral_le_integral_abs
    -- step 2: pointwise domination, integrated
    have h2 : ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          |f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2|
        ≤ ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          |f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2| := by
      have heq1 : ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          |f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2|
          = (∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
              ENNReal.ofReal |f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2|).toReal :=
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn_abs hsm_abs
      have heq2 : ∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          |f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|
          = (∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
              ENNReal.ofReal (|f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|)).toReal :=
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn_H hsm_H
      have hmono2 : ∀ᵐ p ∂(MeasureTheory.volume.restrict (Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂)),
          ENNReal.ofReal |f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2|
            ≤ ENNReal.ofReal (|f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|) := by
        refine MeasureTheory.ae_restrict_of_forall_mem (by measurability) ?_
        intro p hp
        have hp1 : 0 < p.1 := (Set.mem_prod.mp hp).1.1
        have hp2 : 0 < p.2 := (Set.mem_prod.mp hp).2.1
        exact ENNReal.ofReal_le_ofReal (sinc_abs_bound f g p.1 p.2 hp1 hp2)
      have hmono3 : (∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          ENNReal.ofReal |f p.1 * SphereLib.Slepian.sincKernel p.1 p.2 * g p.2|)
          ≤ ∫⁻ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
              ENNReal.ofReal (|f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|) :=
        MeasureTheory.lintegral_mono_ae hmono2
      rw [heq1, heq2]
      exact ENNReal.toReal_mono hne hmono3
    -- step 3: Hilbert form bound for the majorant kernel, applied to |f| and |g|
    have hmemf : MeasureTheory.MemLp (fun x => |f x|) 2
        (MeasureTheory.volume.restrict (Set.Ioo 0 R₁)) := memLp_abs _ _ hf
    have hmemg : MeasureTheory.MemLp (fun y => |g y|) 2
        (MeasureTheory.volume.restrict (Set.Ioo 0 R₂)) := memLp_abs _ _ hg
    have hH := SphereLib.Analysis.Internal.HilbertInequality.Proof.main R₁ R₂ hR₁ hR₂
    have h4 : |(∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          |f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|)|
        ≤ 1 * Real.sqrt (∫ x in Set.Ioo 0 R₁, |f x| ^ 2)
          * Real.sqrt (∫ y in Set.Ioo 0 R₂, |g y| ^ 2) := by
      have htmp := hH (fun x => |f x|) (fun y => |g y|) hmemf hmemg
      have hbeta : (fun p : ℝ × ℝ => (fun x => |f x|) p.1
            * (fun u v : ℝ => 1 / (Real.pi * (u + v))) p.1 p.2 * (fun y => |g y|) p.2)
          = (fun p : ℝ × ℝ => |f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|) := rfl
      rw [hbeta] at htmp
      exact htmp
    -- step 4: |f|^2 = f^2 under the integral
    have h5 : (∫ x in Set.Ioo 0 R₁, |f x| ^ 2) = ∫ x in Set.Ioo 0 R₁, f x ^ 2 := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [] with x
      exact sq_abs (f x)
    have h6 : (∫ y in Set.Ioo 0 R₂, |g y| ^ 2) = ∫ y in Set.Ioo 0 R₂, g y ^ 2 := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [] with y
      exact sq_abs (g y)
    -- step 5: the majorant integral is nonnegative
    have h3 : (∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          |f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|)
        = |(∫ p in Set.Ioo 0 R₁ ×ˢ Set.Ioo 0 R₂,
          |f p.1| * (1 / (Real.pi * (p.1 + p.2))) * |g p.2|)| :=
      (abs_of_nonneg (MeasureTheory.integral_nonneg_of_ae hnn_H)).symm
    refine le_trans h1 (le_trans h2 ?_)
    rw [h3]
    refine le_trans h4 ?_
    rw [h5, h6]


end SphereLib.Slepian.Internal.SincFormBound.Proof
