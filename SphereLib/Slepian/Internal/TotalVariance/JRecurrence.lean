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

/-! The proof of `TotalVariance.JRecurrence`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.JRecurrence

theorem t2_kernel_integrable (r : ℝ) (hr0 : 0 < r) (hrpi : r < Real.pi) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (Real.cos t - Real.cos r))
      MeasureTheory.volume 0 r := by
  let q : ℝ → ℝ := fun t => Real.sin ((r + t) / 2) * Real.cos ((r - t) / 2)
  have hqcont : Continuous q := by
    fun_prop
  have hqpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) r) : 0 < q t := by
    dsimp [q]
    apply mul_pos
    · apply Real.sin_pos_of_pos_of_lt_pi
      · linarith [ht.1, hr0]
      · linarith [ht.2, hrpi]
    · apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [ht.1, ht.2, hrpi, Real.pi_pos]
  have hne : (Set.Icc (0 : ℝ) r).Nonempty := ⟨0, ⟨le_rfl, hr0.le⟩⟩
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn hne hqcont.continuousOn
  let c : ℝ := q u
  have hc : 0 < c := hqpos u hu
  have hqbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) r) : c ≤ q t := hmin ht
  have hDlower (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) r) :
      c * (r - t) ≤ Real.cos t - Real.cos r := by
    let x : ℝ := (r - t) / 2
    let y : ℝ := (r + t) / 2
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [ht.2]
    have hxpi : |x| < Real.pi / 2 := by
      rw [abs_of_nonneg hx0]
      dsimp [x]
      linarith [ht.1, hrpi]
    have hcosle : Real.cos x ≤ Real.sinc x := Real.cos_le_sinc hxpi
    have hsin_eq : Real.sin x = x * Real.sinc x := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [Real.sinc_of_ne_zero hx]
        field_simp
    have hsinlower : x * Real.cos x ≤ Real.sin x := by
      calc
        x * Real.cos x ≤ x * Real.sinc x := mul_le_mul_of_nonneg_left hcosle hx0
        _ = Real.sin x := hsin_eq.symm
    have hypos : 0 < Real.sin y := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · dsimp [y]
        linarith [ht.1, hr0]
      · dsimp [y]
        linarith [ht.2, hrpi]
    have htrig : Real.cos t - Real.cos r =
        2 * Real.sin y * Real.sin x := by
      calc
        Real.cos t - Real.cos r =
            -2 * Real.sin ((t + r) / 2) * Real.sin ((t - r) / 2) := Real.cos_sub_cos t r
        _ = 2 * Real.sin y * Real.sin x := by
          rw [show (t - r) / 2 = -x by dsimp [x]; ring, Real.sin_neg,
            show (t + r) / 2 = y by dsimp [y]; ring]
          dsimp [x, y]
          ring
    calc
      c * (r - t) ≤ q t * (r - t) :=
        mul_le_mul_of_nonneg_right (hqbound t ht) (sub_nonneg.mpr ht.2)
      _ = 2 * Real.sin y * (x * Real.cos x) := by dsimp [q, x, y]; ring
      _ ≤ 2 * Real.sin y * Real.sin x :=
        mul_le_mul_of_nonneg_left hsinlower (by positivity [hypos])
      _ = Real.cos t - Real.cos r := htrig.symm
  have hpow0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (by norm_num)
  have hpow : IntervalIntegrable (fun t : ℝ => (r - t) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 r := by
    simpa using hpow0.comp_sub_left r |>.symm
  let C : ℝ := 1 / Real.sqrt c
  have hmajor : IntervalIntegrable (fun t : ℝ => C * (r - t) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 r := hpow.const_mul C
  have hmeas : Measurable (fun t : ℝ => 1 / Real.sqrt (Real.cos t - Real.cos r)) := by
    fun_prop
  apply IntervalIntegrable.mono_fun' hmajor hmeas.aestronglyMeasurable
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
  have htu : t ∈ Set.Ioc (0 : ℝ) r := by
    rw [Set.uIoc_of_le hr0.le] at ht
    exact ht
  have htcc : t ∈ Set.Icc (0 : ℝ) r := ⟨le_of_lt htu.1, htu.2⟩
  by_cases htr : t = r
  · subst t
    simp [C]
  · have htrlt : t < r := lt_of_le_of_ne htu.2 htr
    have hdiff : 0 < r - t := sub_pos.mpr htrlt
    have hDpos : 0 < Real.cos t - Real.cos r :=
      lt_of_lt_of_le (mul_pos hc hdiff) (hDlower t htcc)
    have hroot : Real.sqrt c * Real.sqrt (r - t) ≤
        Real.sqrt (Real.cos t - Real.cos r) := by
      calc
        Real.sqrt c * Real.sqrt (r - t) = Real.sqrt (c * (r - t)) := by
          rw [Real.sqrt_mul hc.le (r - t)]
        _ ≤ Real.sqrt (Real.cos t - Real.cos r) := Real.sqrt_le_sqrt (hDlower t htcc)
    have hrootpos : 0 < Real.sqrt c * Real.sqrt (r - t) :=
      mul_pos (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 hdiff)
    have hrecip : 1 / Real.sqrt (Real.cos t - Real.cos r) ≤
        1 / (Real.sqrt c * Real.sqrt (r - t)) :=
      one_div_le_one_div_of_le hrootpos hroot
    have hpow_eq : (r - t) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (r - t) := by
      rw [Real.sqrt_eq_rpow]
      simpa [div_eq_mul_inv] using (Real.rpow_neg hdiff.le (1 / 2 : ℝ))
    have hrecip_eq : 1 / (Real.sqrt c * Real.sqrt (r - t)) =
        C * (r - t) ^ (-(1 / 2 : ℝ)) := by
      rw [← one_div_mul_one_div]
      simp only [C]
      rw [← hpow_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
    exact hrecip.trans_eq hrecip_eq

theorem t2_j_integrable (l : ℕ) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) Real.pi) :
    IntervalIntegrable
      (fun t : ℝ => Real.cos (((l : ℝ) + 1 / 2) * t) / Real.sqrt (Real.cos t - Real.cos r))
      MeasureTheory.volume 0 r := by
  have hk := t2_kernel_integrable r hr.1 hr.2
  have hc : ContinuousOn (fun t : ℝ => Real.cos (((l : ℝ) + 1 / 2) * t)) (Set.uIcc 0 r) := by
    fun_prop
  have h := hk.continuousOn_mul hc
  simpa [div_eq_mul_inv] using h

theorem t2_div_sqrt (x : ℝ) (hx : 0 ≤ x) : x / Real.sqrt x = Real.sqrt x := by
  by_cases h : x = 0
  · simp [h]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    have hs : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
    field_simp [hs]
    nlinarith [Real.sq_sqrt hx]

theorem main :
    ∀ (l : ℕ) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) Real.pi →
      ((l : ℝ) + 2) * SphereLib.Slepian.Internal.TotalVariance.Defs.t2J (l+2) r =
        (2 * (l : ℝ) + 3) * Real.cos r * SphereLib.Slepian.Internal.TotalVariance.Defs.t2J (l+1) r - ((l : ℝ) + 1) * SphereLib.Slepian.Internal.TotalVariance.Defs.t2J l r := by
  intro l r hr
  let A : ℝ := (l : ℝ) + 3 / 2
  let D : ℝ → ℝ := fun t => Real.cos t - Real.cos r
  let F : ℝ → ℝ := fun t => 2 * Real.sqrt (D t) * Real.sin (A * t)
  let g : ℝ → ℝ := fun t =>
    -(Real.sin t * Real.sin (A * t) / Real.sqrt (D t)) +
      2 * A * Real.sqrt (D t) * Real.cos (A * t)
  let w : ℕ → ℝ → ℝ := fun n t =>
    Real.cos (((n : ℝ) + 1 / 2) * t) / Real.sqrt (D t)
  let a : ℝ := (2 * (l : ℝ) + 3) * Real.cos r
  let b : ℝ := (l : ℝ) + 1
  let c : ℝ := (l : ℝ) + 2
  let E : ℝ → ℝ := fun t => a * w (l + 1) t - b * w l t - c * w (l + 2) t
  have hkernel := t2_kernel_integrable r hr.1 hr.2
  have hsincont : ContinuousOn (fun t : ℝ => Real.sin t * Real.sin (A * t)) (Set.uIcc 0 r) := by
    fun_prop
  have hsing : IntervalIntegrable
      (fun t : ℝ => Real.sin t * Real.sin (A * t) / Real.sqrt (D t))
      MeasureTheory.volume 0 r := by
    have h := hkernel.continuousOn_mul hsincont
    simpa [D, div_eq_mul_inv] using h
  have hcont : ContinuousOn (fun t : ℝ => 2 * A * Real.sqrt (D t) * Real.cos (A * t))
      (Set.uIcc 0 r) := by
    fun_prop
  have hcontInt : IntervalIntegrable
      (fun t : ℝ => 2 * A * Real.sqrt (D t) * Real.cos (A * t))
      MeasureTheory.volume 0 r := hcont.intervalIntegrable
  have hg : IntervalIntegrable g MeasureTheory.volume 0 r := by
    dsimp [g]
    exact hsing.neg.add hcontInt
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) r) := by
    fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) r, HasDerivAt F (g t) t := by
    intro t ht
    have hct : Real.cos r < Real.cos t :=
      Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le hr.2.le ht.2
    have hD : 0 < D t := by dsimp [D]; linarith
    have hcosD : HasDerivAt D (-Real.sin t) t := by
      dsimp [D]
      convert (Real.hasDerivAt_cos t).sub_const (Real.cos r) using 1 <;> simp
    have hroot : HasDerivAt (fun x : ℝ => Real.sqrt (D x))
        ((-Real.sin t) / (2 * Real.sqrt (D t))) t := hcosD.sqrt (ne_of_gt hD)
    have hlinear : HasDerivAt (fun x : ℝ => A * x) A t := by
      convert (hasDerivAt_id t).const_mul A using 1
      · ext x
        simp [id]
      · ring
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (A * x))
        (A * Real.cos (A * t)) t := by
      convert (Real.hasDerivAt_sin (A * t)).comp t hlinear using 1
      · rfl
      · ring
    have hprod := (hroot.mul hsin).const_mul 2
    dsimp only [F]
    convert hprod using 1
    · ext x
      dsimp
      ring
    · dsimp [g]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hD)]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hFcont hderiv hg
  have hI : (∫ t in (0 : ℝ)..r, g t) = 0 := by
    rw [hFTC]
    simp [F, D]
  have hf0 := t2_j_integrable l r hr
  have hf1 := t2_j_integrable (l + 1) r hr
  have hf2 := t2_j_integrable (l + 2) r hr
  have ha : IntervalIntegrable (fun t : ℝ => a * w (l + 1) t) MeasureTheory.volume 0 r := by
    have hh := hf1.const_mul a
    simpa [a, w, D] using hh
  have hb : IntervalIntegrable (fun t : ℝ => b * w l t) MeasureTheory.volume 0 r := by
    have hh := hf0.const_mul b
    simpa [b, w, D] using hh
  have hc2 : IntervalIntegrable (fun t : ℝ => c * w (l + 2) t) MeasureTheory.volume 0 r := by
    have hh := hf2.const_mul c
    simpa [c, w, D] using hh
  have hE : IntervalIntegrable E MeasureTheory.volume 0 r := by
    dsimp [E]
    exact (ha.sub hb).sub hc2
  have hfreq0 : ((l : ℝ) + 1 / 2) = A - 1 := by dsimp [A]; ring
  have hfreq1 : (((l + 1 : ℕ) : ℝ) + 1 / 2) = A := by
    dsimp [A]
    push_cast
    ring
  have hfreq2 : (((l + 2 : ℕ) : ℝ) + 1 / 2) = A + 1 := by
    dsimp [A]
    push_cast
    ring
  have hcoeff1 : (2 * (l : ℝ) + 3) = 2 * A := by dsimp [A]; ring
  have hcoeff2 : (l : ℝ) + 1 = A - 1 / 2 := by dsimp [A]; ring
  have hcoeff3 : (l : ℝ) + 2 = A + 1 / 2 := by dsimp [A]; ring
  have hEpoint : ∀ t ∈ Set.uIcc (0 : ℝ) r, E t = -g t := by
    intro t ht
    rw [Set.uIcc_of_le hr.1.le] at ht
    have htlo : 0 ≤ t := ht.1
    have hthi : t ≤ r := ht.2
    by_cases htr : t = r
    · subst t
      simp [E, w, g, A, D, a, b, c]
    · have htlt : t < r := lt_of_le_of_ne hthi htr
      have hD : 0 < D t := by
        dsimp [D]
        have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi htlo hr.2.le htlt
        linarith
      have hnum : 2 * A * Real.cos r * Real.cos (A * t) -
          (A - 1 / 2) * Real.cos ((A - 1) * t) -
          (A + 1 / 2) * Real.cos ((A + 1) * t) =
          2 * A * (Real.cos r - Real.cos t) * Real.cos (A * t) +
            Real.sin (A * t) * Real.sin t := by
        rw [show (A - 1) * t = A * t - t by ring,
          show (A + 1) * t = A * t + t by ring, Real.cos_sub, Real.cos_add]
        ring
      have hratio : (Real.cos r - Real.cos t) / Real.sqrt (D t) = -Real.sqrt (D t) := by
        have hDneg : Real.cos r - Real.cos t = -(D t) := by dsimp [D]; ring
        rw [hDneg, neg_div, t2_div_sqrt (D t) hD.le]
      dsimp [E, w, g, a, b, c]
      rw [hfreq0, hfreq1, hfreq2, hcoeff1, hcoeff2, hcoeff3]
      have hrootne : Real.sqrt (D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hD)
      have hsum :
          2 * A * Real.cos r * (Real.cos (A * t) / Real.sqrt (D t)) -
            (A - 1 / 2) * (Real.cos ((A - 1) * t) / Real.sqrt (D t)) -
            (A + 1 / 2) * (Real.cos ((A + 1) * t) / Real.sqrt (D t)) =
          (2 * A * Real.cos r * Real.cos (A * t) -
            (A - 1 / 2) * Real.cos ((A - 1) * t) -
            (A + 1 / 2) * Real.cos ((A + 1) * t)) / Real.sqrt (D t) := by
        field_simp [hrootne]
      rw [hsum, hnum, show Real.cos r - Real.cos t = -(D t) by dsimp [D]; ring, add_div]
      field_simp [hrootne]
      rw [Real.sq_sqrt hD.le]
      ring
  have hEzero : (∫ t in (0 : ℝ)..r, E t) = 0 := by
    rw [intervalIntegral.integral_congr hEpoint]
    rw [intervalIntegral.integral_neg, hI]
    norm_num
  have hwJ (n : ℕ) : (∫ t in (0 : ℝ)..r, w n t) =
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2J n r := by
    dsimp [w, D]
    rfl
  have hEval : (∫ t in (0 : ℝ)..r, E t) =
      a * SphereLib.Slepian.Internal.TotalVariance.Defs.t2J (l + 1) r -
        b * SphereLib.Slepian.Internal.TotalVariance.Defs.t2J l r -
        c * SphereLib.Slepian.Internal.TotalVariance.Defs.t2J (l + 2) r := by
    dsimp [E]
    rw [intervalIntegral.integral_sub (ha.sub hb) hc2,
      intervalIntegral.integral_sub ha hb,
      intervalIntegral.integral_const_mul a (w (l + 1)),
      intervalIntegral.integral_const_mul b (w l),
      intervalIntegral.integral_const_mul c (w (l + 2)),
      hwJ, hwJ, hwJ]
  dsimp [a, b, c] at hEzero hEval ⊢
  linarith [hEzero, hEval]


end SphereLib.Slepian.Internal.TotalVariance.JRecurrence
