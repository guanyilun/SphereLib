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
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Slepian.Internal.TotalVariance.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.SliceSwap`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.SliceSwap

lemma t2Arc_swap_aux (x y u : ℝ)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc
        (x * y) (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) u =
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc
        (x * u) (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho u) y := by
  have hx2 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x ^ 2 = 1 - x ^ 2 := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    rw [Real.sq_sqrt]
    nlinarith [hx.1, hx.2]
  have hy2 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ 2 = 1 - y ^ 2 := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    rw [Real.sq_sqrt]
    nlinarith [hy.1, hy.2]
  have hu2 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho u ^ 2 = 1 - u ^ 2 := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    rw [Real.sq_sqrt]
    nlinarith [hu.1, hu.2]
  have hrad : (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ 2 - (u - x * y) ^ 2 =
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho u) ^ 2 - (y - x * u) ^ 2 := by
    rw [mul_pow, mul_pow, hx2, hy2, hu2]
    ring
  have hp : (u - x * y) ^ 2 < (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ 2 ↔
      (y - x * u) ^ 2 < (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho u) ^ 2 := by
    constructor
    · intro hh
      have hpos : 0 < (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ 2 - (u - x * y) ^ 2 := sub_pos.mpr hh
      rw [hrad] at hpos
      exact sub_pos.mp hpos
    · intro hh
      have hpos : 0 < (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho u) ^ 2 - (y - x * u) ^ 2 := sub_pos.mpr hh
      rw [← hrad] at hpos
      exact sub_pos.mp hpos
  unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc
  by_cases hc : (u - x * y) ^ 2 < (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ 2
  · have hc' := hp.mp hc
    rw [if_pos hc, if_pos hc']
    rw [hrad]
  · have hc' : ¬ (y - x * u) ^ 2 < (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho u) ^ 2 := by
      intro hh
      exact hc (hp.mpr hh)
    simp [hc, hc']

lemma t2Arc_zero_outside_aux (x y u : ℝ)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hu : u ∉ Set.Icc (-1 : ℝ) 1) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc
      (x * y) (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) u = 0 := by
  have hx2 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x ^ 2 = 1 - x ^ 2 := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    rw [Real.sq_sqrt]
    nlinarith [hx.1, hx.2]
  have hy2 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ 2 = 1 - y ^ 2 := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    rw [Real.sq_sqrt]
    nlinarith [hy.1, hy.2]
  have hb0 : 0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb1sq : (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ 2 ≤ (1 - x * y) ^ 2 := by
    rw [mul_pow, hx2, hy2]
    nlinarith [sq_nonneg (x - y)]
  have hb2sq : (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ 2 ≤ (1 + x * y) ^ 2 := by
    rw [mul_pow, hx2, hy2]
    nlinarith [sq_nonneg (x + y)]
  have hxylo : -1 ≤ x * y := by
    have hx' : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hprod : |x| * |y| ≤ 1 := by
      have h := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')
      nlinarith [abs_nonneg x, abs_nonneg y]
    have hprodAbs : |x * y| ≤ 1 := by rw [abs_mul]; exact hprod
    exact (abs_le.mp hprodAbs).1
  have hxyhi : x * y ≤ 1 := by
    have hx' : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hprod : |x| * |y| ≤ 1 := by
      have h := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')
      nlinarith [abs_nonneg x, abs_nonneg y]
    have hprodAbs : |x * y| ≤ 1 := by rw [abs_mul]; exact hprod
    exact (abs_le.mp hprodAbs).2
  have hb1 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ≤ 1 - x * y := by
    have hc : 0 ≤ 1 - x * y := by linarith
    by_contra h
    have hlt : 1 - x * y < SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y := lt_of_not_ge h
    have hp : 0 < (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y - (1 - x * y)) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y + (1 - x * y)) :=
      mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg (by nlinarith [hb0, hlt]) hc)
    nlinarith [hb1sq, hp]
  have hb2 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ≤ 1 + x * y := by
    have hc : 0 ≤ 1 + x * y := by linarith
    by_contra h
    have hlt : 1 + x * y < SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y := lt_of_not_ge h
    have hp : 0 < (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y - (1 + x * y)) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y + (1 + x * y)) :=
      mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg (by nlinarith [hb0, hlt]) hc)
    nlinarith [hb2sq, hp]
  unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc
  by_cases hc : (u - x * y) ^ 2 < (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ 2
  · exfalso
    have hzlo : -(SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) < u - x * y := by
      by_contra h
      have hle : u - x * y ≤ -(SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) := le_of_not_gt h
      have hp : 0 ≤ (u - x * y - (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y)) *
          (u - x * y + (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y)) :=
        mul_nonneg_of_nonpos_of_nonpos (by nlinarith [hle]) (by nlinarith [hle])
      nlinarith [hc, hp]
    have hzhi : u - x * y < SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y := by
      by_contra h
      have hle : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ≤ u - x * y := le_of_not_gt h
      have hp : 0 ≤ (u - x * y - (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y)) *
          (u - x * y + (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y)) :=
        mul_nonneg (by linarith [hle]) (by linarith [hle, hb0])
      nlinarith [hc, hp]
    have hu' : -1 < u ∧ u < 1 := by constructor <;> nlinarith [hzlo, hzhi, hb1, hb2]
    exact hu ⟨hu'.1.le, hu'.2.le⟩
  · simp [hc]

lemma integral_eq_interval_of_zero_outside (q : ℝ → ℝ)
    (hq : ∀ u, u ∉ Set.Icc (-1 : ℝ) 1 → q u = 0) :
    (∫ u, q u) = ∫ u in (-1 : ℝ)..1, q u := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (-1 : ℝ),
    MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with u hneL hneR
  by_cases hu : u ∈ Set.Ioc (-1 : ℝ) 1
  · simp [hu]
  · have huout : u ∉ Set.Icc (-1 : ℝ) 1 := by
      intro h
      rcases h with ⟨hl, hr⟩
      apply hu
      exact ⟨lt_of_le_of_ne hl (Ne.symm hneL), hr⟩
    simp [hu, hq u huout]

theorem main :
    (∀ (a b : ℝ) (f : ℝ → ℝ), 0 < b → Measurable f → (∃ M, ∀ u, |f u| ≤ M) →
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f (a + b * Real.cos φ)) = ∫ u, f u * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc a b u) →
    ∀ (x : ℝ) (f g : ℝ → ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → Measurable f → Measurable g →
      (∃ M, ∀ u, |f u| ≤ M ∧ |g u| ≤ M) →
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f y * g (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * g u := by
  intro hSlice x f g hx hf hg hfg
  rcases hfg with ⟨M, hM⟩
  let K : ℝ → ℝ → ℝ := fun y u =>
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc (x * y)
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) u
  let F : ℝ → ℝ → ℝ := fun y u => f y * g u * K y u
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hrx : 0 < SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    apply Real.sqrt_pos.2
    nlinarith [hx.1, hx.2]
  have hKnonneg : ∀ y u, 0 ≤ K y u := by
    intro y u
    dsimp [K]
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc
    split_ifs <;> positivity
  have hKmeas : Measurable (Function.uncurry K) := by
    dsimp [Function.uncurry, K]
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    refine Measurable.ite (by measurability) (by fun_prop) measurable_const
  have hmass : ∀ y, y ∈ Set.Ioo (-1 : ℝ) 1 → ∫ u, K y u = 2 * Real.pi := by
    intro y hy
    have hry : 0 < SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y := by
      unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
      apply Real.sqrt_pos.2
      nlinarith [hy.1, hy.2]
    have hb : 0 < SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y := mul_pos hrx hry
    have hs := hSlice (x * y) (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y)
      (fun _ : ℝ => (1 : ℝ)) hb measurable_const ⟨1, by intro u; simp⟩
    simpa [K, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot, mul_assoc] using hs.symm
  have hrowInt : ∀ y, y ∈ Set.Ioc (-1 : ℝ) 1 →
      MeasureTheory.Integrable (fun u => K y u) μ := by
    intro y hy
    by_cases hyl : y < 1
    · have hy' : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hy.1, hyl⟩
      have hm := hmass y hy'
      have hne : (∫ u, K y u) ≠ 0 := by rw [hm]; positivity
      have hfull : MeasureTheory.Integrable (fun u => K y u) :=
        MeasureTheory.Integrable.of_integral_ne_zero hne
      exact hfull.mono_measure MeasureTheory.Measure.restrict_le_self
    · have hyge : 1 ≤ y := by
        by_contra h
        exact hyl (lt_of_not_ge h)
      have hyEq : y = 1 := le_antisymm hy.2 hyge
      subst y
      have hzero : ∀ u, K 1 u = 0 := by
        intro u
        simp [K, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho,
          not_lt_of_ge (sq_nonneg (u - x))]
      simpa [hzero] using (MeasureTheory.integrable_zero : MeasureTheory.Integrable (fun _ : ℝ => (0 : ℝ)) μ)
  have hrowBound : ∀ y, y ∈ Set.Ioc (-1 : ℝ) 1 →
      (∫ u, ‖K y u‖ ∂μ) ≤ 2 * Real.pi := by
    intro y hy
    by_cases hyl : y < 1
    · have hy' : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hy.1, hyl⟩
      have hm := hmass y hy'
      have hfull : MeasureTheory.Integrable (fun u => K y u) := by
        apply MeasureTheory.Integrable.of_integral_ne_zero
        rw [hm]
        positivity
      have hnorm : (∫ u, ‖K y u‖ ∂μ) = ∫ u, K y u ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (hKnonneg y u)]
      rw [hnorm]
      calc
        (∫ u, K y u ∂μ) ≤ ∫ u, K y u :=
          MeasureTheory.integral_mono_measure MeasureTheory.Measure.restrict_le_self
            (Filter.Eventually.of_forall (hKnonneg y)) hfull
        _ = 2 * Real.pi := hm
    · have hyge : 1 ≤ y := by
        by_contra h
        exact hyl (lt_of_not_ge h)
      have hyEq : y = 1 := le_antisymm hy.2 hyge
      subst y
      have hzero : ∀ u, K 1 u = 0 := by
        intro u
        simp [K, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho,
          not_lt_of_ge (sq_nonneg (u - x))]
      simp [hzero]
      positivity
  have hrowNormSM : MeasureTheory.StronglyMeasurable (fun y => ∫ u, ‖K y u‖ ∂μ) := by
    have ht := hKmeas.stronglyMeasurable.norm
    simpa [Function.uncurry] using ht.integral_prod_right'
  have hrowNormInt : MeasureTheory.Integrable (fun y => ∫ u, ‖K y u‖ ∂μ) μ := by
    refine ⟨hrowNormSM.aestronglyMeasurable, ?_⟩
    apply MeasureTheory.HasFiniteIntegral.of_bounded (C := 2 * Real.pi)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    have hb := hrowBound y hy
    have hnn : 0 ≤ (∫ u, ‖K y u‖ ∂μ) := MeasureTheory.integral_nonneg (fun u => norm_nonneg _)
    calc
      ‖∫ u, ‖K y u‖ ∂μ‖ = ∫ u, ‖K y u‖ ∂μ := by
        rw [Real.norm_eq_abs]
        exact abs_of_nonneg hnn
      _ ≤ 2 * Real.pi := hb
  have hKprod : MeasureTheory.Integrable (Function.uncurry K) (μ.prod μ) := by
    apply (MeasureTheory.integrable_prod_iff hKmeas.aestronglyMeasurable).2
    constructor
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
      exact hrowInt y hy
    · exact hrowNormInt
  have hfprod : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) (μ.prod μ) :=
    (hf.comp measurable_fst).aestronglyMeasurable
  have hgprod : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) (μ.prod μ) :=
    (hg.comp measurable_snd).aestronglyMeasurable
  have hfbound : ∀ᵐ p ∂(μ.prod μ), ‖f p.1‖ ≤ M := by
    filter_upwards with p
    simpa [Real.norm_eq_abs] using (hM p.1).1
  have hgbound : ∀ᵐ p ∂(μ.prod μ), ‖g p.2‖ ≤ M := by
    filter_upwards with p
    simpa [Real.norm_eq_abs] using (hM p.2).2
  have hFprod : MeasureTheory.Integrable (Function.uncurry F) (μ.prod μ) := by
    have h₁ := hKprod.mul_bdd hfprod hfbound
    have h₂ := h₁.mul_bdd hgprod hgbound
    change MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.1 * g p.2 * K p.1 p.2) (μ.prod μ)
    simpa [Function.uncurry, mul_assoc, mul_comm, mul_left_comm] using h₂
  have hFOn : MeasureTheory.IntegrableOn (Function.uncurry F)
      (Set.uIoc (-1 : ℝ) 1 ×ˢ Set.uIoc (-1 : ℝ) 1) MeasureTheory.volume := by
    rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    simpa [μ, Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hFprod
  have hswap : (∫ y in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, F y u) =
      ∫ u in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, F y u :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap hFOn
  have hleft : (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      f y * g (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) =
      ∫ y in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, F y u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with y hy1
    intro hyI
    have hyoc : y ∈ Set.Ioc (-1 : ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hyI
    have hylt : y < 1 := lt_of_le_of_ne hyoc.2 hy1
    have hyint : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hyoc.1, hylt⟩
    have hb : 0 < SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y := by
      apply mul_pos hrx
      unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
      apply Real.sqrt_pos.2
      nlinarith [hyint.1, hyint.2]
    have hs := hSlice (x * y) (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y)
      g hb hg ⟨M, fun u => (hM u).2⟩
    have hs' : (∫ φ in (0 : ℝ)..(2 * Real.pi), g (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) =
        ∫ u in (-1 : ℝ)..1, g u * K y u := by
      calc
        (∫ φ in (0 : ℝ)..(2 * Real.pi), g (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) =
            ∫ u, g u * K y u := by simpa [K, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot, mul_assoc] using hs
        _ = ∫ u in (-1 : ℝ)..1, g u * K y u :=
            integral_eq_interval_of_zero_outside _ (by
              intro u hu
              simp only [K]
              rw [t2Arc_zero_outside_aux x y u hx hyint hu]
              ring)
    calc
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f y * g (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) =
          f y * ∫ φ in (0 : ℝ)..(2 * Real.pi), g (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ) := by
            rw [intervalIntegral.integral_const_mul]
      _ = f y * ∫ u in (-1 : ℝ)..1, g u * K y u := by rw [hs']
      _ = ∫ u in (-1 : ℝ)..1, F y u := by
            rw [← intervalIntegral.integral_const_mul]
            simp [F, K, mul_assoc]
  have hsymm_inner (u : ℝ) (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
      (∫ y in (-1 : ℝ)..1, f y * K u y) = ∫ y in (-1 : ℝ)..1, f y * K y u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with y hy1
    intro hyI
    have hyoc : y ∈ Set.Ioc (-1 : ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hyI
    have hylt : y < 1 := lt_of_le_of_ne hyoc.2 hy1
    have hyint : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hyoc.1, hylt⟩
    dsimp [K]
    rw [← t2Arc_swap_aux x y u hx hyint hu]
  have hright : (∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      f (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * g u) =
      ∫ u in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, F y u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with u hu1
    intro huI
    have huoc : u ∈ Set.Ioc (-1 : ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using huI
    have hult : u < 1 := lt_of_le_of_ne huoc.2 hu1
    have hint : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨huoc.1, hult⟩
    have hb : 0 < SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho u := by
      apply mul_pos hrx
      unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
      apply Real.sqrt_pos.2
      nlinarith [hint.1, hint.2]
    have hs := hSlice (x * u) (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho u)
      f hb hf ⟨M, fun y => (hM y).1⟩
    have hs' : (∫ φ in (0 : ℝ)..(2 * Real.pi), f (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ)) =
        ∫ y in (-1 : ℝ)..1, f y * K u y := by
      calc
        (∫ φ in (0 : ℝ)..(2 * Real.pi), f (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ)) =
            ∫ y, f y * K u y := by simpa [K, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot, mul_assoc] using hs
        _ = ∫ y in (-1 : ℝ)..1, f y * K u y :=
            integral_eq_interval_of_zero_outside _ (by
              intro y hy
              simp only [K]
              rw [t2Arc_zero_outside_aux x u y hx hint hy]
              ring)
    calc
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * g u) =
          (∫ φ in (0 : ℝ)..(2 * Real.pi), f (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ)) * g u := by
            rw [intervalIntegral.integral_mul_const]
      _ = (∫ y in (-1 : ℝ)..1, f y * K u y) * g u := by rw [hs']
      _ = (∫ y in (-1 : ℝ)..1, f y * K y u) * g u := by rw [hsymm_inner u hint]
      _ = ∫ y in (-1 : ℝ)..1, F y u := by
            rw [← intervalIntegral.integral_mul_const]
            simp [F, mul_assoc, mul_comm, mul_left_comm]
  calc
    (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      f y * g (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) =
        ∫ y in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, F y u := hleft
    _ = ∫ u in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, F y u := hswap
    _ = ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      f (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * g u := hright.symm


end SphereLib.Slepian.Internal.TotalVariance.SliceSwap
