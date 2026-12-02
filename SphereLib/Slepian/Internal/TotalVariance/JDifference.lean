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

/-! The proof of `TotalVariance.JDifference`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.JDifference

lemma t2_kernel_integrable (r : ℝ) (hr0 : 0 < r) (hrpi : r < Real.pi) :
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

theorem main : ∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) Real.pi →
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2J L r -
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2J (L+1) r =
      2 * SphereLib.Slepian.Internal.TotalVariance.Defs.t2I
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L) r := by
  intro L r hr
  let f : ℝ → ℝ := fun t => Real.cos (((L : ℝ) + 1 / 2) * t) /
      Real.sqrt (Real.cos t - Real.cos r)
  let g : ℝ → ℝ := fun t => Real.cos ((((L+1 : ℕ) : ℝ) + 1 / 2) * t) /
      Real.sqrt (Real.cos t - Real.cos r)
  let h : ℝ → ℝ := fun t => Real.sin (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L * t) *
      Real.sin (t / 2) / Real.sqrt (Real.cos t - Real.cos r)
  have hk := t2_kernel_integrable r hr.1 hr.2
  have hf : IntervalIntegrable f MeasureTheory.volume 0 r := by
    have hc : ContinuousOn (fun t : ℝ => Real.cos (((L : ℝ) + 1 / 2) * t)) (Set.uIcc 0 r) := by
      fun_prop
    have hi := hk.continuousOn_mul hc
    simpa [f, div_eq_mul_inv, one_div] using hi
  have hg : IntervalIntegrable g MeasureTheory.volume 0 r := by
    have hc : ContinuousOn (fun t : ℝ => Real.cos ((((L+1 : ℕ) : ℝ) + 1 / 2) * t)) (Set.uIcc 0 r) := by
      fun_prop
    have hi := hk.continuousOn_mul hc
    simpa [g, div_eq_mul_inv, one_div] using hi
  have hh : IntervalIntegrable h MeasureTheory.volume 0 r := by
    have hc : ContinuousOn (fun t : ℝ => Real.sin (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L * t) *
        Real.sin (t / 2)) (Set.uIcc 0 r) := by
      fun_prop
    have hi := hk.continuousOn_mul hc
    simpa [h, div_eq_mul_inv, one_div] using hi
  change (∫ t in (0 : ℝ)..r, f t) - (∫ t in (0 : ℝ)..r, g t) =
    2 * (∫ t in (0 : ℝ)..r, h t)
  rw [← intervalIntegral.integral_sub hf hg]
  rw [← intervalIntegral.integral_const_mul 2 h]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp [f, g, h]
  have hcast : (((L+1 : ℕ) : ℝ) + 1 / 2) = ((L : ℝ) + 1 / 2) + 1 := by
    push_cast
    ring
  rw [hcast]
  have hnum : Real.cos (((L : ℝ) + 1 / 2) * t) -
      Real.cos ((((L : ℝ) + 1 / 2) + 1) * t) =
      2 * Real.sin (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L * t) * Real.sin (t / 2) := by
    rw [Real.cos_sub_cos]
    have hm : ((((L : ℝ) + 1 / 2) * t + (((L : ℝ) + 1 / 2) + 1) * t) / 2) =
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L * t := by
      simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2N]
      push_cast
      ring
    rw [show (((L : ℝ) + 1 / 2) * t - (((L : ℝ) + 1 / 2) + 1) * t) / 2 = -t / 2 by ring,
      show (-t) / 2 = -(t / 2) by ring, Real.sin_neg, hm]
    ring
  calc
    Real.cos (((L : ℝ) + 1 / 2) * t) / Real.sqrt (Real.cos t - Real.cos r) -
        Real.cos ((((L : ℝ) + 1 / 2) + 1) * t) / Real.sqrt (Real.cos t - Real.cos r) =
        (Real.cos (((L : ℝ) + 1 / 2) * t) -
          Real.cos ((((L : ℝ) + 1 / 2) + 1) * t)) / Real.sqrt (Real.cos t - Real.cos r) := by
            rw [sub_div]
    _ = (2 * Real.sin (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L * t) *
        Real.sin (t / 2)) / Real.sqrt (Real.cos t - Real.cos r) := by rw [hnum]
    _ = 2 * (Real.sin (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L * t) *
        Real.sin (t / 2) / Real.sqrt (Real.cos t - Real.cos r)) := by ring


end SphereLib.Slepian.Internal.TotalVariance.JDifference
