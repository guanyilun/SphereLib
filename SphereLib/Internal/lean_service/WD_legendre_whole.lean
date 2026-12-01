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
import SphereLib.Internal.formalize_H0.H0

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Wigner

/-! leaf WD_legendre_whole of blueprint WD_legendre -/

namespace SphereLib.Internal.lean_service.WD_legendre_whole

theorem hcomp_test (l : ℕ) :
    (1 - (Polynomial.X : Polynomial ℤ)) ^ l =
      ((Polynomial.X : Polynomial ℤ) ^ l).comp (1 - (Polynomial.X : Polynomial ℤ)) := by
  calc
    (1 - (Polynomial.X : Polynomial ℤ)) ^ l =
        ((Polynomial.X : Polynomial ℤ).comp (1 - (Polynomial.X : Polynomial ℤ))) ^ l := by
      simp
    _ = ((Polynomial.X : Polynomial ℤ) ^ l).comp (1 - (Polynomial.X : Polynomial ℤ)) := by
      rw [Polynomial.pow_comp]

theorem choose_desc_coeff (l k : ℕ) (hk : k ≤ l) :
    l.choose k * l.descFactorial (l - k) * l.descFactorial k =
      l.factorial * l.choose k ^ 2 := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_symm hk]
  calc
    l.choose k * ((l - k).factorial * l.choose k) * (k.factorial * l.choose k) =
        l.choose k ^ 2 * (l.choose k * k.factorial * (l - k).factorial) := by
          rw [pow_two]; ac_rfl
    _ = l.factorial * l.choose k ^ 2 := by rw [Nat.choose_mul_factorial_mul_factorial hk]; ring

theorem shiftedLegendre_bernstein_int (l : ℕ) :
    Polynomial.shiftedLegendre l =
      ∑ k ∈ Finset.range (l + 1),
        Polynomial.C (((-1 : ℤ) ^ k) * (l.choose k : ℤ) ^ 2) * (Polynomial.X : Polynomial ℤ) ^ k *
          (1 - (Polynomial.X : Polynomial ℤ)) ^ (l - k) := by
  classical
  have hrod := Polynomial.factorial_mul_shiftedLegendre_eq l
  rw [Polynomial.iterate_derivative_mul] at hrod
  rw [hcomp_test] at hrod
  simp_rw [Polynomial.iterate_derivative_comp_one_sub_X,
    Polynomial.iterate_derivative_X_pow_eq_C_mul] at hrod
  simp_rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp] at hrod
  have hsum :
      (∑ k ∈ Finset.range (l + 1),
        l.choose k •
          (Polynomial.C (l.descFactorial (l - k) : ℤ) * (Polynomial.X : Polynomial ℤ) ^ (l - (l - k)) *
            ((-1 : Polynomial ℤ) ^ k *
              (Polynomial.C (l.descFactorial k : ℤ) * (1 - (Polynomial.X : Polynomial ℤ)) ^ (l - k))))) =
        (l.factorial : Polynomial ℤ) *
          ∑ k ∈ Finset.range (l + 1),
            Polynomial.C (((-1 : ℤ) ^ k) * (l.choose k : ℤ) ^ 2) * (Polynomial.X : Polynomial ℤ) ^ k *
              (1 - (Polynomial.X : Polynomial ℤ)) ^ (l - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' : k ≤ l := by simpa using (Finset.mem_range.mp hk)
    have hpow : l - (l - k) = k := by omega
    rw [hpow]
    have hcoeffNat := choose_desc_coeff l k hk'
    have hcoeff :
        (l.choose k : ℤ) * (l.descFactorial (l - k) : ℤ) * (l.descFactorial k : ℤ) =
          (l.factorial : ℤ) * (l.choose k : ℤ) ^ 2 := by exact_mod_cast hcoeffNat
    have hC :
        Polynomial.C (l.choose k : ℤ) * Polynomial.C (l.descFactorial (l - k) : ℤ) *
          Polynomial.C (l.descFactorial k : ℤ) =
          Polynomial.C (l.factorial : ℤ) * Polynomial.C (l.choose k : ℤ) ^ 2 := by
      simpa only [map_mul, map_pow] using congrArg Polynomial.C hcoeff
    have hsign : (-1 : Polynomial ℤ) ^ k = Polynomial.C ((-1 : ℤ) ^ k) := by
      calc
        (-1 : Polynomial ℤ) ^ k = (Polynomial.C (-1 : ℤ)) ^ k := by simp
        _ = Polynomial.C ((-1 : ℤ) ^ k) := (map_pow Polynomial.C (-1 : ℤ) k).symm
    simp only [nsmul_eq_mul]
    calc
      _ = Polynomial.C ((-1 : ℤ) ^ k) *
            (Polynomial.C (l.choose k : ℤ) * Polynomial.C (l.descFactorial (l - k) : ℤ) *
              Polynomial.C (l.descFactorial k : ℤ)) * (Polynomial.X : Polynomial ℤ) ^ k *
              (1 - (Polynomial.X : Polynomial ℤ)) ^ (l - k) := by
        simp only [← Polynomial.C_eq_natCast]
        rw [hsign]
        ring
      _ = Polynomial.C ((-1 : ℤ) ^ k) *
            (Polynomial.C (l.factorial : ℤ) * Polynomial.C (l.choose k : ℤ) ^ 2) *
              (Polynomial.X : Polynomial ℤ) ^ k * (1 - (Polynomial.X : Polynomial ℤ)) ^ (l - k) := by rw [hC]
      _ = (l.factorial : Polynomial ℤ) *
            (Polynomial.C (((-1 : ℤ) ^ k) * (l.choose k : ℤ) ^ 2) *
              (Polynomial.X : Polynomial ℤ) ^ k * (1 - (Polynomial.X : Polynomial ℤ)) ^ (l - k)) := by
        simp only [← Polynomial.C_eq_natCast, map_mul, map_pow]
        ring
  have hmul := hrod.trans hsum
  have hfac : (l.factorial : Polynomial ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  exact mul_left_cancel₀ hfac hmul

theorem shiftedLegendre_eval_bernstein (l : ℕ) (t : ℝ) :
    Polynomial.aeval t (Polynomial.shiftedLegendre l) =
      ∑ k ∈ Finset.range (l + 1),
        ((-1 : ℝ) ^ k) * (l.choose k : ℝ) ^ 2 * t ^ k * (1 - t) ^ (l - k) := by
  have h := congrArg (Polynomial.aeval t) (shiftedLegendre_bernstein_int l)
  simpa [Polynomial.aeval_def, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_pow, Polynomial.eval₂_sub] using h

theorem wgen_zonal (l : ℕ) (β : ℝ) :
    SphereLib.Wigner.smallD l 0 0 β =
      ∑ k ∈ Finset.range (l + 1),
        (l.choose k : ℝ) * Real.cos (β / 2) ^ k * Real.sin (β / 2) ^ (l - k) *
          ((l.choose (l - k) : ℝ) * (-Real.sin (β / 2)) ^ (l - k) *
            Real.cos (β / 2) ^ (l - (l - k))) := by
  have hm : |(0 : ℤ)| ≤ (l : ℤ) := by exact_mod_cast Nat.zero_le l
  have h := SphereLib.Wigner.Internal.Match.main l 0 0 β hm hm
  have hf : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have hsqrt : Real.sqrt ((l.factorial : ℝ) * (l.factorial : ℝ) /
      ((l.factorial : ℝ) * (l.factorial : ℝ))) = 1 := by
    rw [div_self (mul_ne_zero hf hf), Real.sqrt_one]
  simp [Int.toNat_natCast] at h
  rw [hsqrt] at h
  simpa [Nat.choose_symm, Nat.sub_sub_self] using h

theorem pow_sq_pow (x : ℝ) (n : ℕ) : (x ^ 2) ^ n = x ^ n * x ^ n := by
  calc
    (x ^ 2) ^ n = x ^ (2 * n) := by rw [← pow_mul]
    _ = x ^ (n + n) := by rw [Nat.two_mul]
    _ = x ^ n * x ^ n := by rw [pow_add]

theorem wgen_zonal_bernstein (l : ℕ) (β : ℝ) :
    SphereLib.Wigner.smallD l 0 0 β =
      ∑ k ∈ Finset.range (l + 1),
        ((-1 : ℝ) ^ k) * (l.choose k : ℝ) ^ 2 *
          (Real.sin (β / 2) ^ 2) ^ k * (Real.cos (β / 2) ^ 2) ^ (l - k) := by
  calc
    SphereLib.Wigner.smallD l 0 0 β =
        ∑ k ∈ Finset.range (l + 1),
          (l.choose k : ℝ) * Real.cos (β / 2) ^ k * Real.sin (β / 2) ^ (l - k) *
            ((l.choose (l - k) : ℝ) * (-Real.sin (β / 2)) ^ (l - k) *
              Real.cos (β / 2) ^ (l - (l - k))) := wgen_zonal l β
    _ = ∑ k ∈ Finset.range (l + 1),
          ((-1 : ℝ) ^ k) * (l.choose k : ℝ) ^ 2 *
            (Real.sin (β / 2) ^ 2) ^ k * (Real.cos (β / 2) ^ 2) ^ (l - k) := by
      rw [← Finset.sum_range_reflect]
      simp only [Nat.add_sub_cancel_right]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ l := by simpa using (Finset.mem_range.mp hk)
      have hsub : l - (l - k) = k := Nat.sub_sub_self hk'
      have hsub2 : l - (l - (l - k)) = l - k := Nat.sub_sub_self (Nat.sub_le l k)
      have hneg : (-Real.sin (β / 2)) ^ k = (-1 : ℝ) ^ k * Real.sin (β / 2) ^ k := by
        rw [neg_pow]
      have hchoose : (l.choose k : ℝ) ^ 2 = (l.choose k : ℝ) * (l.choose k : ℝ) := by
        rw [pow_two]
      simp only [hsub, hsub2, Nat.choose_symm hk']
      rw [hneg, pow_sq_pow (Real.sin (β / 2)) k,
        pow_sq_pow (Real.cos (β / 2)) (l - k), hchoose]
      ac_rfl

theorem main : ∀ (l : ℕ) (β : ℝ), SphereLib.Wigner.smallD l 0 0 β =
    (SphereLib.Slepian.legendrePoly l).eval (Real.cos β) := by
  intro l β
  have hdouble : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
    have hc := Real.cos_two_mul (β / 2)
    have harg : 2 * (β / 2) = β := by ring
    rw [harg] at hc
    nlinarith [Real.sin_sq_add_cos_sq (β / 2)]
  have hcomp : 1 - Real.sin (β / 2) ^ 2 = Real.cos (β / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (β / 2)]
  have hEval : (SphereLib.Slepian.legendrePoly l).eval (Real.cos β) =
      ∑ k ∈ Finset.range (l + 1),
        ((-1 : ℝ) ^ k) * (l.choose k : ℝ) ^ 2 *
          (Real.sin (β / 2) ^ 2) ^ k * (Real.cos (β / 2) ^ 2) ^ (l - k) := by
    calc
      _ = (SphereLib.Slepian.legendrePoly l).eval (1 - 2 * Real.sin (β / 2) ^ 2) := by rw [hdouble]
      _ = Polynomial.aeval (Real.sin (β / 2) ^ 2) (Polynomial.shiftedLegendre l) :=
        SphereLib.Internal.formalize_H0.H0.h0_legendre_affine_eval l (Real.sin (β / 2) ^ 2)
      _ = ∑ k ∈ Finset.range (l + 1),
          ((-1 : ℝ) ^ k) * (l.choose k : ℝ) ^ 2 * (Real.sin (β / 2) ^ 2) ^ k *
            (1 - Real.sin (β / 2) ^ 2) ^ (l - k) := shiftedLegendre_eval_bernstein l _
      _ = ∑ k ∈ Finset.range (l + 1),
          ((-1 : ℝ) ^ k) * (l.choose k : ℝ) ^ 2 *
            (Real.sin (β / 2) ^ 2) ^ k * (Real.cos (β / 2) ^ 2) ^ (l - k) := by
        simp_rw [hcomp]
  calc
    SphereLib.Wigner.smallD l 0 0 β =
        ∑ k ∈ Finset.range (l + 1),
          ((-1 : ℝ) ^ k) * (l.choose k : ℝ) ^ 2 *
            (Real.sin (β / 2) ^ 2) ^ k * (Real.cos (β / 2) ^ 2) ^ (l - k) :=
      wgen_zonal_bernstein l β
    _ = (SphereLib.Slepian.legendrePoly l).eval (Real.cos β) := hEval.symm


end SphereLib.Internal.lean_service.WD_legendre_whole
