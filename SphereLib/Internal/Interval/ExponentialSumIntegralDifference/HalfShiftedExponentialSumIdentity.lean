import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.DirichletKernelIntegralApproximation

/-! leaf ECDIFF_whole of blueprint ECDIFF -/

namespace SphereLib.Internal.Interval.ExponentialSumIntegralDifference.HalfShiftedExponentialSumIdentity

-- ECDIFF_whole: midpoint exponential sum minus its integral, in closed form.
-- Reuses the staged lemmas of SphereLib.Internal.Interval.DirichletKernelIntegralApproximation
-- (mya, myz, mya_eq, mya_ne_zero, myz_ne_one, my_term, my_integral).

noncomputable def ecdH (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 * t : ℝ) : ℂ))

lemma ecd_cast_add (a b : ℝ) :
    ((a : ℝ) : ℂ) * Complex.I * ((b : ℝ) : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I := by
  rw [Complex.ofReal_mul]
  ring

lemma ecd_sin_ne_zero (t : ℝ) (ht0 : t ≠ 0) (ht1 : |t| < 1) : Real.sin (Real.pi * t) ≠ 0 := by
  have hlt : -1 < t ∧ t < 1 := abs_lt.mp ht1
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have h1 : Real.pi * t < 0 := mul_neg_of_pos_of_neg Real.pi_pos hneg
    have h2 : Real.pi * (-1) < Real.pi * t := mul_lt_mul_of_pos_left hlt.1 Real.pi_pos
    rw [show (Real.pi * (-1) : ℝ) = -Real.pi by ring] at h2
    exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt h1 h2)
  · have h1 : 0 < Real.pi * t := mul_pos Real.pi_pos hpos
    have h2 : Real.pi * t < Real.pi := by
      have h2a : Real.pi * t < Real.pi * 1 := mul_lt_mul_of_pos_left hlt.2 Real.pi_pos
      rw [mul_one] at h2a
      exact h2a
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1 h2)

lemma ecd_h_eq (t : ℝ) :
    ecdH t = Complex.exp (SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)) := rfl

lemma ecd_h_cos (t : ℝ) :
    ecdH t = ((Real.cos (Real.pi * t) : ℝ) : ℂ) + ((Real.sin (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
  have he : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)
      = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
    have hB : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)
        = ((2 * Real.pi * (1 / 2 * t) : ℝ) : ℂ) * Complex.I :=
      SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya_eq (1 / 2 * t)
    rw [hB, (show (2 * Real.pi * (1 / 2 * t) : ℝ) = Real.pi * t by ring)]
  rw [ecd_h_eq, he]
  exact Complex.exp_ofReal_mul_I (Real.pi * t)

lemma ecd_h_inv (t : ℝ) :
    (ecdH t)⁻¹ = ((Real.cos (Real.pi * t) : ℝ) : ℂ) - ((Real.sin (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
  have hexp : (ecdH t)⁻¹
      = Complex.exp (- SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)) := by
    rw [ecd_h_eq]
    exact (Complex.exp_neg (SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t))).symm
  have hneg : - SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)
      = ((- (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    have hB : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)
        = ((2 * Real.pi * (1 / 2 * t) : ℝ) : ℂ) * Complex.I :=
      SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya_eq (1 / 2 * t)
    rw [hB, (show (2 * Real.pi * (1 / 2 * t) : ℝ) = Real.pi * t by ring), Complex.ofReal_neg]
    ring
  rw [hexp, hneg, Complex.exp_ofReal_mul_I (-(Real.pi * t))]
  rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

lemma ecd_h_diff (t : ℝ) :
    ecdH t - (ecdH t)⁻¹ = 2 * Complex.I * ((Real.sin (Real.pi * t) : ℝ) : ℂ) := by
  rw [ecd_h_inv t, ecd_h_cos t]
  ring

lemma ecd_h_mul (t : ℝ) :
    SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t = ecdH t * ecdH t := by
  have hA : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya t
      = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I :=
    SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya_eq t
  have hB : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)
      = ((2 * Real.pi * (1 / 2 * t) : ℝ) : ℂ) * Complex.I :=
    SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya_eq (1 / 2 * t)
  have hsum : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)
        + SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)
      = SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya t := by
    rw [hB, hA, ← add_mul, ← Complex.ofReal_add,
      (show (2 * Real.pi * (1 / 2 * t) + 2 * Real.pi * (1 / 2 * t) : ℝ) = 2 * Real.pi * t by ring)]
  have hexp : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t
      = Complex.exp (SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t))
          * Complex.exp (SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya (1 / 2 * t)) := by
    have key : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t
        = Complex.exp (SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya t) := rfl
    rw [key, ← hsum, Complex.exp_add]
  rw [hexp, ecd_h_eq]

lemma ecd_z_sub_one (t : ℝ) :
    SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t - 1
      = ecdH t * (2 * Complex.I * ((Real.sin (Real.pi * t) : ℝ) : ℂ)) := by
  have hi : ecdH t * (ecdH t)⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
  rw [ecd_h_mul t, ← ecd_h_diff t, mul_sub, hi]

lemma ecd_a_eq (t : ℝ) :
    SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya t = 2 * Complex.I * ((Real.pi * t : ℝ) : ℂ) := by
  have hA : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya t
      = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I :=
    SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya_eq t
  rw [hA]
  push_cast
  ring

lemma ecd_exp_split (x y : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ((x + y : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((y : ℝ) : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma ecd_summand (t : ℝ) (u : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * t : ℝ))
      = ecdH t * SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t ^ u := by
  have key : ecdH t = Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 * t : ℝ) : ℂ)) := rfl
  rw [key]
  have hsplit : (((u : ℝ) + 1 / 2) * t : ℝ) = (u : ℝ) * t + 1 / 2 * t := by ring
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) * t : ℝ) : ℂ))
      = SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t ^ u := by
    have he : (2 * Real.pi * Complex.I * (((u : ℝ) * t : ℝ) : ℂ))
        = (2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) := by
      push_cast
      ring
    rw [he]
    exact SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.my_term t u
  rw [hsplit, ecd_exp_split ((u : ℝ) * t) (1 / 2 * t), hexp]
  ring

lemma ecd_sum (R : ℕ) (t : ℝ)
    (hz : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t ≠ 1) :
    (∑ u ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * t : ℝ)))
      = ecdH t * ((SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t ^ R - 1)
          / (SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t - 1)) := by
  have h1 : (∑ u ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * t : ℝ)))
      = ∑ u ∈ Finset.range R,
          ecdH t * SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t ^ u :=
    Finset.sum_congr rfl (fun u _ => ecd_summand t u)
  rw [h1, ← Finset.mul_sum, geom_sum_eq hz R]

lemma ecd_integrand (s t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ))
      = Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ)) := by
  congr 1
  push_cast
  ring

lemma ecd_integral (R : ℕ) (t : ℝ)
    (ha : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya t ≠ 0) :
    (∫ s in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ)))
      = (SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t ^ R - 1)
          / SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya t := by
  have hre : (∫ s in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ)))
      = ∫ s in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ)) :=
    intervalIntegral.integral_congr (fun s _ => ecd_integrand s t)
  rw [hre]
  exact SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.my_integral t R ha

lemma ecd_expR (R : ℕ) (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ((R * t : ℝ) : ℂ))
      = SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t ^ R := by
  have he : (2 * Real.pi * Complex.I * ((R * t : ℝ) : ℂ))
      = (2 * Real.pi * Complex.I * (R : ℂ) * (t : ℂ)) := by
    push_cast
    ring
  rw [he]
  exact SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.my_term t R

lemma ecd_cast_sub (t : ℝ) :
    ((1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t) : ℝ) : ℂ)
      = 1 / ((Real.sin (Real.pi * t) : ℝ) : ℂ) - 1 / ((Real.pi * t : ℝ) : ℂ) := by
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]

lemma ecd_alg (E h D s p : ℂ) (hh : h ≠ 0) (hD : D ≠ 0) (hs : s ≠ 0) (hp : p ≠ 0) :
    h * (E / (h * (D * s))) - E / (D * p) = E / D * (1 / s - 1 / p) := by
  have hne1 : h * (D * s) ≠ 0 := mul_ne_zero hh (mul_ne_zero hD hs)
  have hne2 : D * p ≠ 0 := mul_ne_zero hD hp
  field_simp [hh, hD, hs, hp, hne1, hne2]

theorem main (R : ℕ) (t : ℝ) (ht0 : t ≠ 0) (ht1 : |t| < 1) :
    (∑ u ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * t : ℝ))) -
      (∫ s in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ))) =
    (Complex.exp (2 * Real.pi * Complex.I * ((R * t : ℝ) : ℂ)) - 1) / (2 * Complex.I) *
      ((1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t) : ℝ) : ℂ) := by
  have hz : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t ≠ 1 :=
    SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz_ne_one t ht0 ht1
  have ha : SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya t ≠ 0 :=
    SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.mya_ne_zero t ht0
  rw [ecd_sum R t hz, ecd_integral R t ha, ecd_expR R t]
  rw [ecd_z_sub_one t, ecd_a_eq t, ecd_cast_sub t]
  have hh : ecdH t ≠ 0 := Complex.exp_ne_zero _
  have hD : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hs : ((Real.sin (Real.pi * t) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ecd_sin_ne_zero t ht0 ht1
  have hp : ((Real.pi * t : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero Real.pi_pos.ne' ht0)
  exact ecd_alg (SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.myz t ^ R - 1) (ecdH t)
    (2 * Complex.I) ((Real.sin (Real.pi * t) : ℝ) : ℂ) ((Real.pi * t : ℝ) : ℂ) hh hD hs hp


end SphereLib.Internal.Interval.ExponentialSumIntegralDifference.HalfShiftedExponentialSumIdentity
