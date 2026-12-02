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
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-! The proof of `BulkVariance.EquatorValues.DerivativeRelation`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorValues.DerivativeRelation

lemma h3ev_pow_deriv_zero (m : ℕ) :
    deriv (fun x : ℝ => (1 - x ^ 2) ^ ((m : ℝ) / 2)) 0 = 0 := by
  let u : ℝ → ℝ := fun x => 1 - x ^ 2
  have huD : DifferentiableAt ℝ u 0 := by fun_prop
  have hu0 : u 0 = 1 := by norm_num [u]
  have hu' : deriv u 0 = 0 := by simp [u]
  have h : deriv (fun x : ℝ => u x ^ ((m : ℝ) / 2)) 0 =
      deriv u 0 * ((m : ℝ) / 2) * u 0 ^ ((m : ℝ) / 2 - 1) := by
    exact deriv_rpow_const (f := u) (p := ((m : ℝ) / 2)) huD
      (Or.inl (by norm_num [u]))
  change deriv (fun x : ℝ => u x ^ ((m : ℝ) / 2)) 0 = 0
  rw [h, hu', hu0]
  simp

lemma h3ev_assoc_deriv_raw (l m : ℕ) :
    deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
      Real.sqrt ((2 * (l : ℝ) + 1) / 2 * ((l - m).factorial : ℝ) /
        ((l + m).factorial : ℝ)) *
        (Polynomial.derivative^[m + 1] (SphereLib.Slepian.legendrePoly l)).eval 0 := by
  let c : ℝ := Real.sqrt ((2 * (l : ℝ) + 1) / 2 * ((l - m).factorial : ℝ) /
    ((l + m).factorial : ℝ))
  let f : ℝ → ℝ := fun x => (1 - x ^ 2) ^ ((m : ℝ) / 2)
  let q : ℝ → ℝ := fun x => (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x
  have hc : DifferentiableAt ℝ (fun _ : ℝ => c) 0 := differentiableAt_const _
  have hf : DifferentiableAt ℝ f 0 := by
    have hbase : 1 - (0 : ℝ) ^ 2 ≠ 0 := by norm_num
    have hb : DifferentiableAt ℝ (fun x : ℝ => 1 - x ^ 2) 0 := by fun_prop
    have h := (Real.differentiableAt_rpow_const_of_ne ((m : ℝ) / 2) hbase).comp 0 hb
    convert h using 1 <;> funext x <;> rfl
  have hq : DifferentiableAt ℝ q 0 := by fun_prop
  have hqderiv : deriv q 0 =
      (Polynomial.derivative^[m + 1] (SphereLib.Slepian.legendrePoly l)).eval 0 := by
    change deriv (fun x : ℝ => (Polynomial.derivative^[m]
      (SphereLib.Slepian.legendrePoly l)).eval x) 0 = _
    rw [Polynomial.deriv]
    rw [show Polynomial.derivative ((Polynomial.derivative^[m]
      (SphereLib.Slepian.legendrePoly l))) =
        (Polynomial.derivative^[m + 1] (SphereLib.Slepian.legendrePoly l)) by
          rw [← Function.iterate_succ_apply' Polynomial.derivative m
            (SphereLib.Slepian.legendrePoly l)]]
  have hfzero : f 0 = 1 := by simp [f]
  have hfdzero : deriv f 0 = 0 := h3ev_pow_deriv_zero m
  have hinner : deriv (fun x : ℝ => c * f x) 0 = c * deriv f 0 := by
    change deriv ((fun _ : ℝ => c) * f) 0 = c * deriv f 0
    rw [deriv_mul hc hf]
    simp
  have hprod : deriv (fun x : ℝ => (c * f x) * q x) 0 = c * deriv q 0 := by
    change deriv (((fun _ : ℝ => c) * f) * q) 0 = c * deriv q 0
    rw [deriv_mul (hc.mul hf) hq]
    have hinner' : deriv ((fun _ : ℝ => c) * f) 0 = c * deriv f 0 := by
      exact hinner
    rw [hinner']
    simp [hfzero, hfdzero]
  change deriv (fun x : ℝ =>
    (Real.sqrt ((2 * (l : ℝ) + 1) / 2 * ((l - m).factorial : ℝ) /
      ((l + m).factorial : ℝ)) * (1 - x ^ 2) ^ ((m : ℝ) / 2)) *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x) 0 = _
  simpa [c, f, q, hqderiv] using hprod

lemma h3ev_poly_ratio (hEv : evValue) (l m : ℕ) (hml : m ≤ l)
    (hn : ¬ Even (l - m)) :
    (Polynomial.derivative^[m + 1] (SphereLib.Slepian.legendrePoly l)).eval 0 =
      ((l + m : ℕ) : ℝ) *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly (l - 1))).eval 0 := by
  have hod : Odd (l - m) := Nat.not_even_iff_odd.mp hn
  rcases hod with ⟨k, hk⟩
  have hform : l = m + 2 * k + 1 := by omega
  have hm1 : m + 1 ≤ l := by omega
  have hl1m : m ≤ l - 1 := by omega
  have he1 : Even (l - (m + 1)) := by use k; omega
  have he2 : Even ((l - 1) - m) := by use k; omega
  have hhalf1 : (l - (m + 1)) / 2 = k := by omega
  have hmid1 : (l + (m + 1)) / 2 = m + k + 1 := by omega
  have hnum1 : l + (m + 1) = l + m + 1 := by omega
  have hhalf2 : ((l - 1) - m) / 2 = k := by omega
  have hmid2 : ((l - 1) + m) / 2 = m + k := by omega
  have hnum2 : (l - 1) + m = 2 * (m + k) := by omega
  have hsum : l + m = 2 * (m + k) + 1 := by omega
  have hnumA : l + m + 1 = 2 * (m + k + 1) := by omega
  have hv1 := hEv l (m + 1) hm1 he1
  have hv2 := hEv (l - 1) m hl1m he2
  have hv1' :
      (Polynomial.derivative^[m + 1] (SphereLib.Slepian.legendrePoly l)).eval 0 =
        (-1 : ℝ) ^ k * ((2 * (m + k + 1)).factorial : ℝ) /
          ((2 : ℝ) ^ l * (k.factorial : ℝ) * ((m + k + 1).factorial : ℝ)) := by
    rw [hhalf1, hmid1, hnum1, hnumA] at hv1
    exact hv1
  have hv2' :
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly (l - 1))).eval 0 =
        (-1 : ℝ) ^ k * ((2 * (m + k)).factorial : ℝ) /
          ((2 : ℝ) ^ (l - 1) * (k.factorial : ℝ) * ((m + k).factorial : ℝ)) := by
    rw [hhalf2, hmid2, hnum2] at hv2
    simpa [hform, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hv2
  have hfacA : (2 * (m + k + 1)).factorial =
      (2 * (m + k) + 2) * (2 * (m + k) + 1) * (2 * (m + k)).factorial := by
    rw [show 2 * (m + k + 1) = (2 * (m + k) + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfacB : (m + k + 1).factorial = (m + k + 1) * (m + k).factorial := by
    rw [Nat.factorial_succ]
  rw [hv1', hv2', hfacA, hfacB, hsum]
  have hp : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
    calc
      (2 : ℝ) ^ l = (2 : ℝ) ^ ((l - 1) + 1) := by congr 1; omega
      _ = (2 : ℝ) ^ (l - 1) * 2 := by rw [pow_succ]
      _ = 2 * (2 : ℝ) ^ (l - 1) := by ring
  rw [hp]
  push_cast
  field_simp
  <;> ring

lemma h3ev_norm_ratio (l m : ℕ) (hml : m < l) :
    Real.sqrt ((2 * (l : ℝ) + 1) / 2 * ((l - m).factorial : ℝ) /
      ((l + m).factorial : ℝ)) * ((l + m : ℕ) : ℝ) =
    Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
      ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
      Real.sqrt ((2 * ((l - 1 : ℕ) : ℝ) + 1) / 2 *
        (((l - 1) - m).factorial : ℝ) / (((l - 1) + m).factorial : ℝ)) := by
  let c1 : ℝ := ((2 * (l : ℝ) + 1) / 2) * ((l - m).factorial : ℝ) /
    ((l + m).factorial : ℝ)
  let a : ℝ := ((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
    ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)
  let c2 : ℝ := ((2 * ((l - 1 : ℕ) : ℝ) + 1) / 2) *
    (((l - 1) - m).factorial : ℝ) / (((l - 1) + m).factorial : ℝ)
  have hlpos : 1 ≤ l := by omega
  have hlm : m ≤ l := by omega
  have hl1m : m ≤ l - 1 := by omega
  have hsub : l - m = ((l - 1) - m) + 1 := by omega
  have hsum : l + m = ((l - 1) + m) + 1 := by omega
  have hfac1 : (l - m).factorial = (l - m) * (((l - 1) - m).factorial) := by
    rw [hsub, Nat.factorial_succ]
  have hfac2 : (l + m).factorial = (l + m) * (((l - 1) + m).factorial) := by
    rw [hsum, Nat.factorial_succ]
  have hfac1R : ((l - m).factorial : ℝ) = ((l - m : ℕ) : ℝ) * (((l - 1) - m).factorial : ℝ) := by
    exact_mod_cast hfac1
  have hfac2R : ((l + m).factorial : ℝ) = ((l + m : ℕ) : ℝ) * (((l - 1) + m).factorial : ℝ) := by
    exact_mod_cast hfac2
  have hcast : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by exact_mod_cast Nat.sub_add_cancel hlpos
  have hsubcast : ((l - m : ℕ) : ℝ) = (l : ℝ) - (m : ℝ) := by
    exact Nat.cast_sub hlm
  have hsubcast2 : (((l - 1) - m : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) - (m : ℝ) := by
    exact Nat.cast_sub hl1m
  have hsumcast : ((l + m : ℕ) : ℝ) = (l : ℝ) + (m : ℝ) := by norm_num
  have htop : 2 * ((l - 1 : ℕ) : ℝ) + 1 = 2 * (l : ℝ) - 1 := by rw [← hcast]; ring
  have hC1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have hC2 : 0 ≤ c2 := by dsimp [c2]; positivity
  have hA : 0 ≤ a := by
    dsimp [a]
    have hden : 0 < 2 * (l : ℝ) - 1 := by nlinarith
    have hdiff : 0 < (l : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
    positivity
  have hsumR : 0 ≤ ((l + m : ℕ) : ℝ) := by positivity
  have hrad : c1 * ((l + m : ℕ) : ℝ) ^ 2 = a * c2 := by
    dsimp [c1, a, c2]
    rw [hfac1R, hfac2R, htop, hsubcast, hsumcast]
    have hden : 0 < 2 * (l : ℝ) - 1 := by nlinarith
    have hdenfac : 0 < (((l - 1) + m).factorial : ℝ) := by positivity
    have hsumpos : 0 < ((l + m : ℕ) : ℝ) := by positivity
    field_simp [ne_of_gt hden, ne_of_gt hdenfac, ne_of_gt hsumpos]
    <;> ring
  have hleft : Real.sqrt c1 * ((l + m : ℕ) : ℝ) = Real.sqrt (c1 * ((l + m : ℕ) : ℝ) ^ 2) := by
    rw [Real.sqrt_mul hC1, Real.sqrt_sq_eq_abs, abs_of_nonneg hsumR]
  have hmiddle : Real.sqrt (c1 * ((l + m : ℕ) : ℝ) ^ 2) = Real.sqrt (a * c2) := by rw [hrad]
  have hright : Real.sqrt (a * c2) = Real.sqrt a * Real.sqrt c2 := by rw [Real.sqrt_mul hA]
  calc
    Real.sqrt c1 * ((l + m : ℕ) : ℝ) = Real.sqrt (c1 * ((l + m : ℕ) : ℝ) ^ 2) := hleft
    _ = Real.sqrt (a * c2) := hmiddle
    _ = Real.sqrt a * Real.sqrt c2 := hright

theorem main : evValue → ∀ l m : ℕ, m ≤ l → ¬ Even (l - m) →
    deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
      Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
        ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
        SphereLib.Slepian.assocLegendreN (l - 1) m 0 := by
  intro hEv l m hml hn
  have hlt : m < l := by
    by_contra h
    have heq : l = m := by omega
    subst l
    apply hn
    simp
  calc
    deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
        (Real.sqrt ((2 * (l : ℝ) + 1) / 2 * ((l - m).factorial : ℝ) /
          ((l + m).factorial : ℝ)) * ((l + m : ℕ) : ℝ)) *
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly (l - 1))).eval 0 := by
      rw [h3ev_assoc_deriv_raw, h3ev_poly_ratio hEv l m hml hn]
      ring
    _ = Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
          ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
          (Real.sqrt ((2 * ((l - 1 : ℕ) : ℝ) + 1) / 2 *
            (((l - 1) - m).factorial : ℝ) / (((l - 1) + m).factorial : ℝ)) *
            (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly (l - 1))).eval 0) := by
      rw [← mul_assoc, h3ev_norm_ratio l m hlt]
    _ = Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
          ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
          SphereLib.Slepian.assocLegendreN (l - 1) m 0 := by
      simp [SphereLib.Slepian.assocLegendreN]


end SphereLib.Slepian.Internal.BulkVariance.EquatorValues.DerivativeRelation
