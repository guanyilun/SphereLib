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
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! The proof of `TotalVariance.Fresnel.TailBound`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Fresnel.TailBound

theorem h2f_exp_hasDeriv (b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (-b * (y : ℂ) ^ 2))
      (-2 * b * (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2)) x := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (-b * z ^ 2))
      (-2 * b * (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2)) (x : ℂ) := by
    convert (((hasDerivAt_pow 2 (x : ℂ)).const_mul (-b)).cexp) using 1 <;> ring
  exact h.comp_ofReal

theorem h2f_inv_hasDeriv (c : ℂ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c * (y : ℂ)⁻¹) (-c * (x : ℂ)⁻¹ ^ 2) x := by
  have hz : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have h : HasDerivAt (fun z : ℂ => c * z⁻¹) (-c * (x : ℂ)⁻¹ ^ 2) (x : ℂ) := by
    convert (hasDerivAt_inv hz).const_mul c using 1 <;> field_simp [hz] <;> ring
  exact h.comp_ofReal

theorem main : SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs.h2fTailBound := by
  intro b hb
  have hb0 : b ≠ 0 := by
    intro h
    rw [h] at hb
    norm_num at hb
  let c : ℂ := (2 * b)⁻¹
  let C : ℝ := ‖c‖
  let f : ℝ → ℂ := fun x => Complex.exp (-b * (x : ℂ) ^ 2)
  let g : ℝ → ℂ := fun x => c * (x : ℂ)⁻¹
  let fD : ℝ → ℂ := fun x => -2 * b * (x : ℂ) * f x
  let gD : ℝ → ℂ := fun x => -c * (x : ℂ)⁻¹ ^ 2
  let q : ℝ → ℂ := fun x => c * (x : ℂ)⁻¹ ^ 2 * f x
  have hcNorm : ‖c‖ = 1 / (2 * ‖b‖) := by
    dsimp [c]
    rw [norm_inv, norm_mul]
    norm_num
  have hCNorm : C = 1 / (2 * ‖b‖) := by
    dsimp [C]
    exact hcNorm
  have hfInt : MeasureTheory.Integrable f := by
    simpa [f] using (integrable_cexp_neg_mul_sq hb)
  have hfDeriv : ∀ x : ℝ, HasDerivAt f (fD x) x := by
    intro x
    simpa [f, fD] using h2f_exp_hasDeriv b x
  have hgDeriv : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt g (gD x) x := by
    intro x hx
    dsimp [gD, g]
    apply h2f_inv_hasDeriv c x
    exact ne_of_gt (lt_trans zero_lt_one hx)
  have hInvLim : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hInvNorm : Filter.Tendsto (fun x : ℝ => ‖(x : ℂ)⁻¹‖) Filter.atTop (nhds 0) := by
    simpa [norm_inv, RCLike.norm_ofReal, Real.norm_eq_abs] using hInvLim.norm
  have hZero : Filter.Tendsto (fun x : ℝ => g x * f x)
      (nhdsWithin 1 (Set.Ioi (1 : ℝ))) (nhds (g 1 * f 1)) := by
    have hOf : ContinuousAt (fun x : ℝ => (x : ℂ)) 1 := Complex.continuous_ofReal.continuousAt
    have hInv : ContinuousAt (fun x : ℝ => (x : ℂ)⁻¹) 1 := hOf.inv₀ (by norm_num)
    have hPoly : ContinuousAt (fun x : ℝ => -b * (x : ℂ) ^ 2) 1 :=
      continuousAt_const.mul (hOf.pow 2)
    have hF : ContinuousAt f 1 := by
      dsimp [f]
      exact Complex.continuous_exp.continuousAt.comp hPoly
    have hG : ContinuousAt g 1 := by
      dsimp [g]
      exact continuousAt_const.mul hInv
    have hcont : ContinuousAt (fun x : ℝ => g x * f x) 1 := hG.mul hF
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hUpper : Filter.Tendsto (fun x : ℝ => ‖c‖ * ‖(x : ℂ)⁻¹‖)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => ‖c‖) Filter.atTop (nhds ‖c‖)).mul hInvNorm
  have hNorm : Filter.Tendsto (fun x : ℝ => ‖g x * f x‖) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atTop (nhds 0)) hUpper
    · intro x
      exact norm_nonneg _
    · intro x
      dsimp [g, f]
      rw [norm_mul, norm_mul, norm_cexp_neg_mul_sq]
      calc
        ‖c‖ * ‖(x : ℂ)⁻¹‖ * Real.exp (-b.re * x ^ 2) =
            (‖c‖ * ‖(x : ℂ)⁻¹‖) * Real.exp (-b.re * x ^ 2) := by ring
        _ ≤ (‖c‖ * ‖(x : ℂ)⁻¹‖) * 1 :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg x)))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖c‖ * ‖(x : ℂ)⁻¹‖ := by ring
  have hInfinity : Filter.Tendsto (fun x : ℝ => g x * f x) Filter.atTop (nhds (0 : ℂ)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hNorm
  have hTailInt : MeasureTheory.IntegrableOn f (Set.Ioi (1 : ℝ)) := hfInt.integrableOn
  have hTailEq : ∀ x ∈ Set.Ioi (1 : ℝ), g x * fD x = -f x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans zero_lt_one hx))
    dsimp [g, fD, c]
    field_simp [hb0, hx0]
  have hLeftInt : MeasureTheory.IntegrableOn (g * fD) (Set.Ioi (1 : ℝ)) := by
    apply hTailInt.neg.congr_fun
    · intro x hx
      exact (hTailEq x hx).symm
    · exact measurableSet_Ioi
  have hPowInt : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hPowRel (x : ℝ) (hx : x ∈ Set.Ioi (1 : ℝ)) : x ^ (-2 : ℝ) = x⁻¹ ^ 2 := by
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    calc
      x ^ (-2 : ℝ) = (x ^ (2 : ℝ))⁻¹ := by rw [Real.rpow_neg (le_of_lt hxpos)]
      _ = (x ^ 2)⁻¹ := congrArg (fun y : ℝ => y⁻¹) (Real.rpow_natCast x 2)
      _ = x⁻¹ ^ 2 := (inv_pow x 2).symm
  have hqBound : ∀ x ∈ Set.Ioi (1 : ℝ), ‖q x‖ ≤ C * x ^ (-2 : ℝ) := by
    intro x hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    have hxRealNorm : ‖(x : ℂ)‖ = x := by
      exact (RCLike.norm_ofReal (K := ℂ) x).trans (abs_of_pos hxpos)
    have hxNorm : ‖(x : ℂ)⁻¹‖ = x⁻¹ := by
      rw [norm_inv, hxRealNorm]
    dsimp [q, f]
    rw [norm_mul, norm_mul, norm_pow, hxNorm, norm_cexp_neg_mul_sq]
    change ‖c‖ * x⁻¹ ^ 2 * Real.exp (-b.re * x ^ 2) ≤ ‖c‖ * x ^ (-2 : ℝ)
    calc
      ‖c‖ * x⁻¹ ^ 2 * Real.exp (-b.re * x ^ 2) ≤ (‖c‖ * x⁻¹ ^ 2) * 1 := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg x)))
          (mul_nonneg (norm_nonneg _) (sq_nonneg _))
      _ = ‖c‖ * x ^ (-2 : ℝ) := by
        rw [← hPowRel x hx]
        ring
  have hqMajor : MeasureTheory.Integrable (fun x : ℝ => C * x ^ (-2 : ℝ))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    exact hPowInt.integrable.const_mul C
  have hqMeas : MeasureTheory.AEStronglyMeasurable q
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    exact (show Measurable q by fun_prop).aestronglyMeasurable
  have hqInt : MeasureTheory.IntegrableOn q (Set.Ioi (1 : ℝ)) := by
    change MeasureTheory.Integrable q (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)))
    refine MeasureTheory.Integrable.mono' hqMajor hqMeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    exact hqBound x hx
  have hRightInt : MeasureTheory.IntegrableOn (gD * f) (Set.Ioi (1 : ℝ)) := by
    apply hqInt.neg.congr_fun
    · intro x hx
      dsimp [gD, q]
      ring
    · exact measurableSet_Ioi
  have hIP : (∫ x in Set.Ioi (1 : ℝ), g x * fD x) =
      (0 : ℂ) - g 1 * f 1 - (∫ x in Set.Ioi (1 : ℝ), gD x * f x) := by
    exact MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hgDeriv
      (fun x _ => hfDeriv x) hLeftInt hRightInt hZero hInfinity
  have hLeftEq : (∫ x in Set.Ioi (1 : ℝ), g x * fD x) =
      -(∫ x in Set.Ioi (1 : ℝ), f x) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    exact hTailEq x hx
  have hRightEq : (∫ x in Set.Ioi (1 : ℝ), gD x * f x) =
      -(∫ x in Set.Ioi (1 : ℝ), q x) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [gD, q]
    ring
  have hFormula : (∫ x in Set.Ioi (1 : ℝ), f x) =
      g 1 * f 1 - (∫ x in Set.Ioi (1 : ℝ), q x) := by
    rw [hLeftEq, hRightEq] at hIP
    have hneg := congrArg (fun z : ℂ => -z) hIP
    simpa [sub_eq_add_neg, add_comm] using hneg
  have hPowIntegral : (∫ x in Set.Ioi (1 : ℝ), x ^ (-2 : ℝ)) = 1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos]
    norm_num
  have hQBound : ‖∫ x in Set.Ioi (1 : ℝ), q x‖ ≤ C := by
    calc
      ‖∫ x in Set.Ioi (1 : ℝ), q x‖ ≤ ∫ x in Set.Ioi (1 : ℝ), ‖q x‖ :=
        MeasureTheory.norm_integral_le_integral_norm q
      _ ≤ ∫ x in Set.Ioi (1 : ℝ), C * x ^ (-2 : ℝ) := by
        exact MeasureTheory.setIntegral_mono_on hqInt.norm hqMajor
          measurableSet_Ioi (fun x hx => hqBound x hx)
      _ = ∫ x in Set.Ioi (1 : ℝ), C • x ^ (-2 : ℝ) := by
        simp only [smul_eq_mul]
      _ = C • (∫ x in Set.Ioi (1 : ℝ), x ^ (-2 : ℝ)) := by
        exact MeasureTheory.integral_smul C (fun x : ℝ => x ^ (-2 : ℝ))
      _ = C * (∫ x in Set.Ioi (1 : ℝ), x ^ (-2 : ℝ)) := by rw [smul_eq_mul]
      _ = C := by rw [hPowIntegral, mul_one]
  have hExpNorm : ‖Complex.exp (-b)‖ = Real.exp (-b.re) := by
    rw [Complex.norm_exp, Complex.neg_re]
  have hBoundaryEq : ‖g 1 * f 1‖ = C * Real.exp (-b.re) := by
    simp only [g, f, Complex.ofReal_one, inv_one, one_pow, mul_one, norm_mul]
    rw [hExpNorm]
  have hBoundaryBound : ‖g 1 * f 1‖ ≤ C := by
    calc
      ‖g 1 * f 1‖ = C * Real.exp (-b.re) := hBoundaryEq
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)) (norm_nonneg _)
      _ = C := by ring
  have hCsum : C + C = 1 / ‖b‖ := by
    rw [hCNorm]
    have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb0
    field_simp [hn]
    ring
  change ‖∫ x in Set.Ioi (1 : ℝ), f x‖ ≤ 1 / ‖b‖
  calc
    ‖∫ x in Set.Ioi (1 : ℝ), f x‖ =
        ‖g 1 * f 1 - (∫ x in Set.Ioi (1 : ℝ), q x)‖ := by rw [hFormula]
    _ ≤ ‖g 1 * f 1‖ + ‖∫ x in Set.Ioi (1 : ℝ), q x‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add hBoundaryBound hQBound
    _ = 1 / ‖b‖ := hCsum


end SphereLib.Slepian.Internal.TotalVariance.Fresnel.TailBound
