import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.PolarCrossingIntegral
import SphereLib.Internal.Crossing.CapStripIntegralBound
open Matrix

/-! leaf CAPCROSS_whole of blueprint CAPCROSS -/

namespace SphereLib.Internal.Crossing.CapCrossingBound.CapCrossingEstimate

noncomputable def myA (Θ t d : ℝ) : ℝ :=
  2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.crossingBound {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1}
    (2 * Real.pi * Real.sin Θ) := by
  intro Θ hΘ hΘ'
  intro g hg hg0 hgB
  let F : ℝ → ℝ := fun d => 2 * Real.pi * ∫ t in (0 : ℝ)..Θ, Real.sin t * myA Θ t d
  have h := SphereLib.Internal.Crossing.PolarCrossingIntegral.main Θ g hΘ hΘ' hg hg0 hgB
  change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
    ({p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} : Set (ℝ × ℝ)).indicator (fun _ => (1 : ℝ)) (θ,φ) *
    (1 - ({p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} : Set (ℝ × ℝ)).indicator
      (fun _ => (1 : ℝ)) (θ',φ')) *
    g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') =
      ∫ d in (0 : ℝ)..Real.pi, g d * F d * Real.sin d at h
  rw [h, ← intervalIntegral.integral_const_mul]
  obtain ⟨B, hB⟩ := hgB
  have hB0 : 0 ≤ B := le_trans (hg0 0) (hB 0)
  have hsin : 0 ≤ Real.sin Θ := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hΘ) (le_of_lt hΘ')
  have hP0 : 0 ≤ 2 * Real.pi * Real.sin Θ := mul_nonneg (by positivity) hsin
  have hc0 : 0 ≤ (4:ℝ) * (2 * Real.pi * Real.sin Θ) := mul_nonneg (by norm_num) hP0
  have hm : Measurable F := by
    have hc : Measurable (fun w : ℝ × ℝ => Real.sin w.2 * myA Θ w.2 w.1) := by
      unfold myA
      fun_prop
    have hh : (fun d => ∫ t in (0:ℝ)..Θ, Real.sin t * myA Θ t d) =
        fun d => ∫ t in Set.Ioc (0:ℝ) Θ, Real.sin t * myA Θ t d :=
      funext (fun _ => intervalIntegral.integral_of_le hΘ.le)
    change Measurable ((fun _ : ℝ => 2 * Real.pi) *
      (fun d => ∫ t in (0:ℝ)..Θ, Real.sin t * myA Θ t d))
    rw [hh]
    have hsm : MeasureTheory.StronglyMeasurable
        (fun z : ℝ => ∫ t in Set.Ioc (0:ℝ) Θ, Real.sin t * myA Θ t z) :=
      MeasureTheory.StronglyMeasurable.integral_prod_right
        (ν := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc 0 Θ))
        hc.stronglyMeasurable
    exact measurable_const.mul hsm.measurable
  have hFb (d : ℝ) : ‖F d‖ ≤ 2 * Real.pi * ((2 * Real.pi) * Θ) := by
    have hb : ∀ t ∈ Set.uIoc 0 Θ, ‖Real.sin t * myA Θ t d‖ ≤ 2 * Real.pi := by
      intro t _
      have h1 := Real.arccos_nonneg
        ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))
      have h2 := Real.arccos_le_pi
        ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))
      have hA : 0 ≤ myA Θ t d ∧ myA Θ t d ≤ 2 * Real.pi := by
        unfold myA
        constructor <;> linarith
      simp only [Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg hA.1]
      calc
        |Real.sin t| * myA Θ t d ≤ 1 * myA Θ t d :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) hA.1
        _ = myA Θ t d := one_mul _
        _ ≤ 2 * Real.pi := hA.2
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [abs_of_nonneg hΘ.le] using (show ‖∫ t in (0:ℝ)..Θ, Real.sin t * myA Θ t d‖ ≤ _ from
      intervalIntegral.norm_integral_le_of_norm_le_const hb)
  have hi (K : ℝ → ℝ) (hK : Measurable K) (C : ℝ) (hb : ∀ d ∈ Set.uIoc 0 Real.pi, ‖K d‖ ≤ C) :
      IntervalIntegrable K MeasureTheory.volume 0 Real.pi := by
    apply IntervalIntegrable.mono_fun (f := fun _ => C) (g := K)
      intervalIntegrable_const hK.aestronglyMeasurable
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with d hd
    exact (hb d hd).trans (le_abs_self C)
  have hfi : IntervalIntegrable (fun d => g d * F d * Real.sin d)
      MeasureTheory.volume 0 Real.pi := by
    refine hi _ ((hg.mul hm).mul Real.continuous_sin.measurable)
      (B * (2 * Real.pi * (2 * Real.pi * Θ))) (fun d _ => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hg0 d)]
    have hstep : g d * ‖F d‖ * ‖Real.sin d‖ ≤ g d * ‖F d‖ :=
      mul_le_of_le_one_right (mul_nonneg (hg0 d) (norm_nonneg (F d))) (Real.abs_sin_le_one d)
    exact hstep.trans (mul_le_mul (hB d) (hFb d) (norm_nonneg (F d)) hB0)
  have hgi : IntervalIntegrable
      (fun d => (4 * (2 * Real.pi * Real.sin Θ)) * (g d * d * Real.sin d))
      MeasureTheory.volume 0 Real.pi := by
    refine hi _ (by fun_prop) (4 * (2 * Real.pi * Real.sin Θ) * (B * Real.pi)) (fun d hd => ?_)
    rw [Set.uIoc_of_le Real.pi_pos.le] at hd
    rw [norm_mul, Real.norm_of_nonneg hc0]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hg0 d), Real.norm_of_nonneg hd.1.le]
    have hstep : g d * d * ‖Real.sin d‖ ≤ g d * d :=
      mul_le_of_le_one_right (mul_nonneg (hg0 d) hd.1.le) (Real.abs_sin_le_one d)
    exact mul_le_mul_of_nonneg_left
      (hstep.trans (mul_le_mul (hB d) hd.2 hd.1.le hB0)) hc0
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le]
  apply MeasureTheory.integral_mono_ae hfi.1 hgi.1
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc
    (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with d
    (hd : d ∈ Set.Ioo 0 Real.pi)
  have hd' : F d ≤ 4 * (2 * Real.pi * Real.sin Θ) * d := by
    simpa [F, myA] using
      SphereLib.Internal.Crossing.CapStripIntegralBound.main Θ d hΘ hΘ' hd.1 hd.2
  calc
    g d * F d * Real.sin d ≤ g d * (4 * (2 * Real.pi * Real.sin Θ) * d) * Real.sin d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (hg0 d))
        (Real.sin_nonneg_of_nonneg_of_le_pi hd.1.le hd.2.le)
    _ = _ := by ring


end SphereLib.Internal.Crossing.CapCrossingBound.CapCrossingEstimate
