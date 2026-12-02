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

/-! The proof of `TotalVariance.WeightShape`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.WeightShape

lemma t2_sin_small_bounds (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    r / 4 ≤ Real.sin (r / 2) ∧ Real.sin (r / 2) ≤ r / 2 ∧
      |r - 2 * Real.sin (r / 2)| ≤ r ^ 3 / 24 := by
  have hx : 0 < r / 2 := by positivity
  have hxpi : r / 2 < Real.pi := by nlinarith [hr1, Real.pi_gt_three]
  have hspos : 0 < Real.sin (r / 2) := Real.sin_pos_of_pos_of_lt_pi hx hxpi
  have hmul := Real.mul_abs_le_abs_sin (x := r / 2) (by
    rw [abs_of_nonneg (by positivity : 0 ≤ r / 2)]
    nlinarith [hr1, Real.pi_gt_three])
  have hlow : r / Real.pi ≤ Real.sin (r / 2) := by
    rw [abs_of_pos hspos, abs_of_nonneg (by positivity : 0 ≤ r / 2)] at hmul
    have heq : 2 / Real.pi * (r / 2) = r / Real.pi := by
      field_simp [Real.pi_ne_zero]
    rw [heq] at hmul
    exact hmul
  have hlow' : r / 4 ≤ r / Real.pi := by
    have hp := Real.pi_le_four
    have hp0 := Real.pi_pos
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hp0]
    have hpi4 : 0 ≤ 4 - Real.pi := by linarith [Real.pi_le_four]
    nlinarith [mul_nonneg hr.le hpi4]
  have hupp : Real.sin (r / 2) ≤ r / 2 := Real.sin_le (by positivity)
  have hdev0 := Real.abs_sub_sin_le (r / 2)
  have hdev : |r - 2 * Real.sin (r / 2)| ≤ r ^ 3 / 24 := by
    have hrewrite : r - 2 * Real.sin (r / 2) = 2 * ((r / 2) - Real.sin (r / 2)) := by ring
    rw [hrewrite, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [abs_of_nonneg (by positivity : 0 ≤ r / 2)] at hdev0
    nlinarith [hdev0]
  exact ⟨hlow'.trans hlow, hupp, hdev⟩


lemma t2_positive_cos_integral :
    (∫ φ in (0 : ℝ)..(Real.pi), max 0 (-Real.cos φ)) = 1 := by
  let h : ℝ → ℝ := fun φ => max 0 (-Real.cos φ)
  have hcont : Continuous h := by dsimp [h]; fun_prop
  have hint (a b : ℝ) : IntervalIntegrable h MeasureTheory.volume a b := hcont.intervalIntegrable _ _
  have hzero : (∫ φ in (0 : ℝ)..(Real.pi / 2), h φ) = 0 := by
    have heq : Set.EqOn h (fun _ => 0) (Set.uIcc (0 : ℝ) (Real.pi / 2)) := by
      intro φ hφ
      have hφ' : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
        simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] using hφ
      have hc : 0 ≤ Real.cos φ := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor <;> nlinarith [hφ'.1, hφ'.2, Real.pi_pos]
      simp [h, max_eq_left (by linarith : -Real.cos φ ≤ 0)]
    rw [intervalIntegral.integral_congr heq]
    simp
  have hsecond : (∫ φ in (Real.pi / 2)..Real.pi, h φ) = 1 := by
    have hfun : Set.EqOn h (fun φ => -Real.cos φ) (Set.uIcc (Real.pi / 2) Real.pi) := by
      intro φ hφ
      have hφ' : φ ∈ Set.Icc (Real.pi / 2) Real.pi := by
        simpa [Set.uIcc_of_le (by nlinarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] using hφ
      have hc : Real.cos φ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hφ'.1
        (by linarith [hφ'.2, Real.pi_pos])
      dsimp [h]
      rw [max_eq_right (by linarith)]
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_neg, integral_cos]
    simp [Real.sin_pi, Real.sin_pi_div_two]
  calc
    (∫ φ in (0 : ℝ)..Real.pi, h φ) =
        (∫ φ in (0 : ℝ)..(Real.pi / 2), h φ) +
          (∫ φ in (Real.pi / 2)..Real.pi, h φ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
        (hint (Real.pi / 2) Real.pi)]
    _ = 1 := by rw [hzero, hsecond]; ring

lemma t2_positive_cos_integral_full (A : ℝ) (hA : 0 ≤ A) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), max 0 (-A * Real.cos φ)) = 2 * A := by
  have hscaled : (∫ φ in (0 : ℝ)..(2 * Real.pi), max 0 (-A * Real.cos φ)) =
      A * (∫ φ in (0 : ℝ)..(2 * Real.pi), max 0 (-Real.cos φ)) := by
    have hpt : (fun φ : ℝ => max 0 (-A * Real.cos φ)) =
        fun φ => A * max 0 (-Real.cos φ) := by
      funext φ
      by_cases hc : Real.cos φ ≤ 0
      · rw [max_eq_right (by nlinarith [hA, hc]), max_eq_right (by linarith)]
        ring
      · have hc' : 0 ≤ Real.cos φ := le_of_not_ge hc
        rw [max_eq_left (by nlinarith [hA, hc']), max_eq_left (by linarith)]
        ring
    rw [hpt, intervalIntegral.integral_const_mul]
  have hfull : (∫ φ in (0 : ℝ)..(2 * Real.pi), max 0 (-Real.cos φ)) = 2 := by
    let h : ℝ → ℝ := fun φ => max 0 (-Real.cos φ)
    have hcont : Continuous h := by dsimp [h]; fun_prop
    have hint (a b : ℝ) : IntervalIntegrable h MeasureTheory.volume a b := hcont.intervalIntegrable _ _
    have hsym : ∀ φ, h (2 * Real.pi - φ) = h φ := by
      intro φ
      simp [h, Real.cos_two_pi_sub]
    have hreflect : (∫ φ in Real.pi..(2 * Real.pi), h φ) =
        ∫ φ in (0 : ℝ)..Real.pi, h φ := by
      calc
        (∫ φ in Real.pi..(2 * Real.pi), h φ) =
            ∫ φ in Real.pi..(2 * Real.pi), h (2 * Real.pi - φ) := by
          apply intervalIntegral.integral_congr
          intro φ _
          exact (hsym φ).symm
        _ = ∫ φ in (0 : ℝ)..Real.pi, h φ := by
          simpa only [show 2 * Real.pi - 2 * Real.pi = 0 by ring,
            show 2 * Real.pi - Real.pi = Real.pi by ring] using
            (intervalIntegral.integral_comp_sub_left (f := h) (a := Real.pi)
              (b := 2 * Real.pi) (d := 2 * Real.pi))
    have hsplit : (∫ φ in (0 : ℝ)..(2 * Real.pi), h φ) =
        2 * (∫ φ in (0 : ℝ)..Real.pi, h φ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 Real.pi) (hint Real.pi (2 * Real.pi))]
      rw [hreflect]
      ring
    calc
      (∫ φ in (0 : ℝ)..(2 * Real.pi), h φ) = 2 * (∫ φ in (0 : ℝ)..Real.pi, h φ) := hsplit
      _ = 2 := by rw [t2_positive_cos_integral]; ring
  calc
    (∫ φ in (0 : ℝ)..(2 * Real.pi), max 0 (-A * Real.cos φ)) =
        A * (∫ φ in (0 : ℝ)..(2 * Real.pi), max 0 (-Real.cos φ)) := hscaled
    _ = 2 * A := by rw [hfull]; ring

lemma t2Area_phi_swap (c r : ℝ) (hc1 : c ≤ 1) :
    t2Area c r = ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ) := by
  let F : ℝ → ℝ → ℝ := fun x φ => t2Cut c (t2Dot x (Real.cos r) φ)
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc c 1)
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  haveI : MeasureTheory.IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  haveI : MeasureTheory.IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hcut : Measurable (fun y : ℝ => t2Cut c y) := by
    unfold t2Cut
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hdot : Continuous (fun p : ℝ × ℝ => t2Dot p.1 (Real.cos r) p.2) := by
    fun_prop [t2Dot, t2Rho]
  have hFm : Measurable (Function.uncurry F) := hcut.comp hdot.measurable
  have hFbound : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖ ≤ 1 := by
    intro p
    have hb : 0 ≤ t2Cut c (t2Dot p.1 (Real.cos r) p.2) ∧
        t2Cut c (t2Dot p.1 (Real.cos r) p.2) ≤ 1 := by
      unfold t2Cut
      split_ifs <;> norm_num
    change |t2Cut c (t2Dot p.1 (Real.cos r) p.2)| ≤ 1
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hFprod : MeasureTheory.Integrable (Function.uncurry F) (μ.prod ν) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    apply MeasureTheory.HasFiniteIntegral.of_bounded (C := 1)
    exact Filter.Eventually.of_forall hFbound
  have hFOn : MeasureTheory.IntegrableOn (Function.uncurry F)
      (Set.uIoc c 1 ×ˢ Set.uIoc (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume := by
    rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
      ← MeasureTheory.Measure.prod_restrict]
    simpa [μ, Set.uIoc_of_le hc1, Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      using hFprod
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hFOn
  simpa [F, t2Area] using hswap

lemma t2_slice_inner_measurable (c y : ℝ) (hc1 : c ≤ 1) :
    Measurable (fun φ : ℝ => ∫ x in c..1, t2Cut c (t2Dot x y φ)) := by
  let F : ℝ → ℝ → ℝ := fun x φ => t2Cut c (t2Dot x y φ)
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc c 1)
  haveI : MeasureTheory.IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hcut : Measurable (fun z : ℝ => t2Cut c z) := by
    unfold t2Cut
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hdot : Continuous (fun p : ℝ × ℝ => t2Dot p.1 y p.2) := by
    fun_prop [t2Dot, t2Rho]
  have hFm : Measurable (Function.uncurry F) := hcut.comp hdot.measurable
  have hsm : MeasureTheory.StronglyMeasurable (fun φ : ℝ => ∫ x, F x φ ∂μ) :=
    hFm.stronglyMeasurable.integral_prod_left'
  have heq : (fun φ : ℝ => ∫ x in c..1, F x φ) = fun φ => ∫ x, F x φ ∂μ := by
    funext φ
    simp [μ, F, intervalIntegral.integral_of_le hc1]
  rw [heq]
  exact hsm.measurable

lemma t2Area_bound_from_slices (c rho r C : ℝ) (hc1 : c ≤ 1) (hρ : 0 ≤ rho)
    (hA : rho * r ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hSlice : ∀ φ : ℝ,
      |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
        max 0 (-rho * r * Real.cos φ)| ≤ C * r ^ 2) :
    |t2Area c r - 2 * rho * r| ≤ 2 * Real.pi * C * r ^ 2 := by
  let g : ℝ → ℝ := fun φ => ∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)
  let m : ℝ → ℝ := fun φ => max 0 (-rho * r * Real.cos φ)
  have hgmeas : Measurable g := t2_slice_inner_measurable c (Real.cos r) hc1
  have hMcont : Continuous m := by dsimp [m]; fun_prop
  have hMInt : IntervalIntegrable m MeasureTheory.volume 0 (2 * Real.pi) := hMcont.intervalIntegrable _ _
  have hgBound (φ : ℝ) : |g φ| ≤ 1 + C * r ^ 2 := by
    have hm0 : 0 ≤ m φ := le_max_left _ _
    have hm1 : m φ ≤ rho * r := by
      dsimp [m]
      have hApos : 0 ≤ rho * r := mul_nonneg hρ hr.le
      apply max_le hApos
      have hcφ : -(1 : ℝ) ≤ Real.cos φ := (abs_le.mp (Real.abs_cos_le_one φ)).1
      calc
        -rho * r * Real.cos φ = -(rho * r) * Real.cos φ := by ring
        _ ≤ rho * r := by
          have hcplus : 0 ≤ 1 + Real.cos φ := by linarith [hcφ]
          nlinarith [mul_nonneg hApos hcplus]
    have hmabs : |m φ| ≤ rho * r := by rw [abs_of_nonneg hm0]; exact hm1
    have htriangle : |g φ| ≤ |g φ - m φ| + |m φ| := by
      calc
        |g φ| = |(g φ - m φ) + m φ| := by congr 1 <;> ring
        _ ≤ |g φ - m φ| + |m φ| := abs_add_le _ _
    have hge : |g φ - m φ| ≤ C * r ^ 2 := by simpa [g, m] using hSlice φ
    nlinarith
  have hgIntOn : MeasureTheory.IntegrableOn g (Set.Ioc (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume := by
    apply MeasureTheory.Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hgmeas.aestronglyMeasurable
    filter_upwards with φ
    rw [Real.norm_eq_abs]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [mul_self_le_mul_self hr.le hr1]
    calc
      |g φ| ≤ 1 + C * r ^ 2 := hgBound φ
      _ ≤ 1 + C := by nlinarith [mul_le_mul_of_nonneg_left hr2 hC]
  have hgInt : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact hgIntOn
  have harea : t2Area c r = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
    simpa [g] using t2Area_phi_swap c r hc1
  have hmain : (∫ φ in (0 : ℝ)..(2 * Real.pi), m φ) = 2 * rho * r := by
    calc
      (∫ φ in (0 : ℝ)..(2 * Real.pi), m φ) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), max 0 (-rho * r * Real.cos φ) := by rfl
      _ = ∫ φ in (0 : ℝ)..(2 * Real.pi), max 0 (-(rho * r) * Real.cos φ) := by
        apply intervalIntegral.integral_congr
        intro φ _
        congr 2 <;> ring
      _ = 2 * rho * r := by
        rw [t2_positive_cos_integral_full (rho * r) (mul_nonneg hρ hr.le)]
        ring
  have hident : t2Area c r - 2 * rho * r =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (g φ - m φ) := by
    calc
      t2Area c r - 2 * rho * r =
          (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) -
            (∫ φ in (0 : ℝ)..(2 * Real.pi), m φ) := by rw [harea, hmain]
      _ = ∫ φ in (0 : ℝ)..(2 * Real.pi), (g φ - m φ) :=
        (intervalIntegral.integral_sub hgInt hMInt).symm
  have hdiffbound : ∀ φ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖g φ - m φ‖ ≤ C * r ^ 2 := by
    intro φ _
    rw [Real.norm_eq_abs]
    simpa [g, m] using hSlice φ
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hdiffbound
  rw [Real.norm_eq_abs] at hnorm
  calc
    |t2Area c r - 2 * rho * r| =
        |∫ φ in (0 : ℝ)..(2 * Real.pi), (g φ - m φ)| := congrArg abs hident
    _ ≤ C * r ^ 2 * |2 * Real.pi - 0| := hnorm
    _ = 2 * Real.pi * C * r ^ 2 := by
      rw [show 2 * Real.pi - 0 = 2 * Real.pi by ring, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      ring


lemma t2_ratio_curvature_bound (rho r s : ℝ) (hρ0 : 0 ≤ rho) (hρ1 : rho ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hslo : r / 4 ≤ s) (hsup : s ≤ r / 2)
    (hdev : |r - 2 * s| ≤ r ^ 3 / 24) :
    |(2 * rho * r) / (4 * Real.pi ^ 2 * s ^ 2) -
      2 * rho / (Real.pi ^ 2 * r)| ≤ 4 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hslo
  have hp2 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hsq : r ^ 2 / 16 ≤ s ^ 2 := by
    have hprod : 0 ≤ (s - r / 4) * (s + r / 4) :=
      mul_nonneg (sub_nonneg.mpr hslo) (by positivity)
    nlinarith [hprod]
  have hpProd : r ^ 2 / 16 ≤ Real.pi ^ 2 * s ^ 2 := by
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [mul_nonneg (sub_nonneg.mpr hp2) hs2]
  have hden : 0 < 2 * Real.pi ^ 2 * r * s ^ 2 := by positivity
  have hdenlow : r ^ 3 / 8 ≤ 2 * Real.pi ^ 2 * r * s ^ 2 := by
    calc
      r ^ 3 / 8 = (2 * r) * (r ^ 2 / 16) := by ring
      _ ≤ (2 * r) * (Real.pi ^ 2 * s ^ 2) :=
        mul_le_mul_of_nonneg_left hpProd (by positivity)
      _ = 2 * Real.pi ^ 2 * r * s ^ 2 := by ring
  have hnum : |r ^ 2 - 4 * s ^ 2| ≤ r ^ 4 / 12 := by
    have hsum : |r + 2 * s| ≤ 2 * r := by
      rw [abs_of_nonneg (by nlinarith [hslo])]
      nlinarith [hsup]
    have hprod : |r - 2 * s| * |r + 2 * s| ≤ (r ^ 3 / 24) * (2 * r) := by
      calc
        |r - 2 * s| * |r + 2 * s| ≤ (r ^ 3 / 24) * |r + 2 * s| :=
          mul_le_mul_of_nonneg_right hdev (abs_nonneg _)
        _ ≤ (r ^ 3 / 24) * (2 * r) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    calc
      |r ^ 2 - 4 * s ^ 2| = |(r - 2 * s) * (r + 2 * s)| := by congr 1 <;> ring
      _ = |r - 2 * s| * |r + 2 * s| := abs_mul _ _
      _ ≤ r ^ 4 / 12 := by nlinarith [hprod]
  have hr4 : r ^ 4 ≤ r ^ 3 := by
    have hr3 : 0 ≤ r ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hr1 hr3]
  have hcurvEq : (2 * rho * r) / (4 * Real.pi ^ 2 * s ^ 2) -
      2 * rho / (Real.pi ^ 2 * r) =
        rho * (r ^ 2 - 4 * s ^ 2) / (2 * Real.pi ^ 2 * r * s ^ 2) := by
    field_simp [Real.pi_ne_zero, ne_of_gt hr, ne_of_gt hs0]
    <;> ring
  rw [hcurvEq, abs_div, abs_mul, abs_of_nonneg hρ0, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  calc
    rho * |r ^ 2 - 4 * s ^ 2| ≤ 1 * |r ^ 2 - 4 * s ^ 2| :=
      mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)
    _ ≤ r ^ 4 / 12 := by simpa using hnum
    _ ≤ 4 * (2 * Real.pi ^ 2 * r * s ^ 2) := by nlinarith [hdenlow, hr4]



theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    (∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
      |(∫ x in Real.cos Θ..1, t2Cut (Real.cos Θ) (t2Dot x (Real.cos r) φ)) -
        max 0 (-t2Rho (Real.cos Θ) * r * Real.cos φ)| ≤ C * r ^ 2) →
    ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ r ∈ Set.Ioc (0 : ℝ) a,
      |t2Weight (Real.cos Θ) r| ≤ C * r ^ 2 ∧
      |t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r / 2) ^ 2) -
        2 * t2K Θ / r| ≤ C := by
  intro Θ hΘ hΘpi hSlice
  rcases hSlice with ⟨a, ha, C₀, hC₀, hS⟩
  let c : ℝ := Real.cos Θ
  let rho : ℝ := t2Rho c
  have hc0 : 0 ≤ c := by
    dsimp [c]
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [hΘ, hΘpi, Real.pi_pos]
  have hc1 : c ≤ 1 := by dsimp [c]; exact Real.cos_le_one Θ
  have hsin0 : 0 ≤ Real.sin Θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hΘ.le (by nlinarith [hΘpi, Real.pi_pos])
  have hrhoEq : rho = Real.sin Θ := by
    have hsq : 1 - Real.cos Θ ^ 2 = Real.sin Θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq Θ]
    dsimp [rho, c, t2Rho]
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hsin0]
  have hrho0 : 0 ≤ rho := by rw [hrhoEq]; exact hsin0
  have hrho1 : rho ≤ 1 := by
    rw [hrhoEq]
    exact Real.sin_le_one Θ
  have hK : t2K Θ = rho / Real.pi ^ 2 := by
    dsimp [t2K]
    rw [← hrhoEq]
  refine ⟨a, ha, 10 + 8 * Real.pi * C₀, by positivity, ?_⟩
  intro r hr
  have hr0 : 0 < r := hr.1
  have hrA : r ≤ a := hr.2
  have hr1 : r ≤ 1 := hrA.trans ha.2
  have hCpos : 0 < C₀ := hC₀
  have hCnonneg : 0 ≤ C₀ := hCpos.le
  have hρr : rho * r ≤ 1 := by
    calc
      rho * r ≤ 1 * r := mul_le_mul_of_nonneg_right hrho1 hr0.le
      _ ≤ 1 := by nlinarith [hr1]
  have hslice : ∀ φ : ℝ,
      |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
        max 0 (-rho * r * Real.cos φ)| ≤ C₀ * r ^ 2 := by
    intro φ
    simpa [c, rho] using hS r hr φ
  have hAreaErr := t2Area_bound_from_slices c rho r C₀ hc1 hrho0 hρr hr0 hr1
    hCnonneg hslice
  let E : ℝ := 2 * Real.pi * C₀
  let B : ℝ := 10 + 8 * Real.pi * C₀
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hEeq : E = 2 * Real.pi * C₀ := rfl
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBbig : E + 2 ≤ B := by dsimp [E, B]; nlinarith [Real.pi_pos, hCnonneg]
  have hBbig' : 4 * E + 4 ≤ B := by dsimp [E, B]; nlinarith [Real.pi_pos, hCnonneg]
  have hsBounds := t2_sin_small_bounds r hr0 hr1
  let s : ℝ := Real.sin (r / 2)
  have hslo : r / 4 ≤ s := by simpa [s] using hsBounds.1
  have hsup : s ≤ r / 2 := by simpa [s] using hsBounds.2.1
  have hdev : |r - 2 * s| ≤ r ^ 3 / 24 := by simpa [s] using hsBounds.2.2
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hslo
  let D : ℝ := 4 * Real.pi ^ 2 * s ^ 2
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hp2 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hs2 : r ^ 2 / 16 ≤ s ^ 2 := by
    have hprod : 0 ≤ (s - r / 4) * (s + r / 4) :=
      mul_nonneg (sub_nonneg.mpr hslo) (by positivity)
    nlinarith [hprod]
  have hpProd : r ^ 2 / 16 ≤ Real.pi ^ 2 * s ^ 2 := by
    have hsSq : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [mul_nonneg (sub_nonneg.mpr hp2) hsSq]
  have hDlow : r ^ 2 / 4 ≤ D := by
    dsimp [D]
    nlinarith [hpProd]
  have hfirst : |(t2Area c r - 2 * rho * r) / D| ≤ 4 * E := by
    rw [abs_div, abs_of_pos hDpos]
    apply (div_le_iff₀ hDpos).2
    calc
      |t2Area c r - 2 * rho * r| ≤ E * r ^ 2 := by simpa [E] using hAreaErr
      _ = (4 * E) * (r ^ 2 / 4) := by ring
      _ ≤ (4 * E) * D := mul_le_mul_of_nonneg_left hDlow (by positivity)
  have hcurv := t2_ratio_curvature_bound rho r s hrho0 hrho1 hr0 hr1 hslo hsup hdev
  have hdecomp : t2Area c r / D - 2 * rho / (Real.pi ^ 2 * r) =
      (t2Area c r - 2 * rho * r) / D +
        ((2 * rho * r) / D - 2 * rho / (Real.pi ^ 2 * r)) := by
    dsimp [D]
    field_simp [Real.pi_ne_zero, ne_of_gt hr0, ne_of_gt hspos]
    <;> ring
  have hratio : |t2Area c r / D - 2 * rho / (Real.pi ^ 2 * r)| ≤ 4 * E + 4 := by
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add hfirst hcurv)
  have hratioK : |t2Area c r / D - 2 * t2K Θ / r| ≤ B := by
    have hKform : 2 * t2K Θ / r = 2 * rho / (Real.pi ^ 2 * r) := by
      rw [hK]
      field_simp [Real.pi_ne_zero, ne_of_gt hr0]
      <;> ring
    rw [hKform]
    exact hratio.trans hBbig'
  have hsinAbs : |Real.sin r| ≤ r := by
    calc
      |Real.sin r| ≤ |r| := Real.abs_sin_le_abs
      _ = r := abs_of_pos hr0
  have hareaAbsGeneric : ∀ z : ℝ, |z - 2 * rho * r| ≤ E * r ^ 2 →
      |z| ≤ (E + 2) * r := by
    intro z hz
    have hρrnonneg : 0 ≤ 2 * rho * r := by positivity
    have habsρr : |2 * rho * r| = 2 * rho * r := abs_of_nonneg hρrnonneg
    have hρrle : rho * r ≤ r := by
      simpa using (mul_le_mul_of_nonneg_right hrho1 hr0.le)
    have hr2le : r ^ 2 ≤ r := by nlinarith [hr0, hr1]
    have hEr : E * r ^ 2 ≤ E * r := mul_le_mul_of_nonneg_left hr2le hE
    calc
      |z| = |(z - 2 * rho * r) + 2 * rho * r| := by congr 1 <;> ring
      _ ≤ |z - 2 * rho * r| + |2 * rho * r| := abs_add_le _ _
      _ ≤ E * r ^ 2 + 2 * r := by
        rw [habsρr]
        calc
          |z - 2 * rho * r| + 2 * rho * r ≤ E * r ^ 2 + 2 * rho * r :=
            add_le_add hz le_rfl
          _ ≤ E * r ^ 2 + 2 * r := add_le_add le_rfl (by
            have hm := mul_le_mul_of_nonneg_left hρrle (by norm_num : (0 : ℝ) ≤ 2)
            simpa [mul_assoc] using hm)
      _ ≤ (E + 2) * r := by
        calc
          E * r ^ 2 + 2 * r ≤ E * r + 2 * r := add_le_add hEr le_rfl
          _ = (E + 2) * r := by ring
  have hareaAbs : |t2Area c r| ≤ (E + 2) * r :=
    hareaAbsGeneric (t2Area c r) (by simpa [E] using hAreaErr)
  have hweight : |t2Weight c r| ≤ B * r ^ 2 := by
    change |t2Area c r * Real.sin r / (8 * Real.pi)| ≤ B * r ^ 2
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
    have hden : 1 ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
    have hprod0 : 0 ≤ |t2Area c r| * |Real.sin r| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hdiv : |t2Area c r| * |Real.sin r| / (8 * Real.pi) ≤
        |t2Area c r| * |Real.sin r| := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).2
      have hgap : 0 ≤ 8 * Real.pi - 1 := by linarith only [Real.pi_gt_three]
      have hprod := mul_nonneg hprod0 hgap
      nlinarith only [hprod]
    calc
      |t2Area c r| * |Real.sin r| / (8 * Real.pi) ≤
          |t2Area c r| * |Real.sin r| := hdiv
      _ ≤ ((E + 2) * r) * r := by
        calc
          |t2Area c r| * |Real.sin r| ≤ ((E + 2) * r) * |Real.sin r| :=
            mul_le_mul_of_nonneg_right hareaAbs (abs_nonneg _)
          _ ≤ ((E + 2) * r) * r :=
            mul_le_mul_of_nonneg_left hsinAbs (by positivity)
      _ ≤ B * r ^ 2 := by
        calc
          ((E + 2) * r) * r = (E + 2) * r ^ 2 := by ring
          _ ≤ B * r ^ 2 := mul_le_mul_of_nonneg_right hBbig (sq_nonneg r)
  have hrhoeq : rho = t2Rho (Real.cos Θ) := by rfl
  have hweight' : |t2Weight (Real.cos Θ) r| ≤ B * r ^ 2 := by
    simpa [c] using hweight
  have hratio' :
      |t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r / 2) ^ 2) -
        2 * t2K Θ / r| ≤ B := by
    change |t2Area c r / D - 2 * t2K Θ / r| ≤ B
    exact hratioK
  exact ⟨hweight', hratio'⟩


end SphereLib.Slepian.Internal.TotalVariance.WeightShape
