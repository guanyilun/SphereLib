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
import SphereLib.Internal.lean_service.T1Defs
import SphereLib.Internal.lean_service.T1_t1_shifted_coeff_step
import SphereLib.Internal.lean_service.T1_t1_shifted_ode
import SphereLib.Internal.lean_service.T1_t1_affine_ode
import SphereLib.Internal.lean_service.T1_t1_ratio_step
import SphereLib.Internal.lean_service.T1_t1_square_eval
import SphereLib.Internal.lean_service.T1_t1_trace_sum

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T1Defs

/-! node T1 assembled -/

namespace SphereLib.Internal.lean_service.T1

theorem t1_shifted_coeff_step : ∀ (l k : ℕ),
    ((k : ℝ) + 1) ^ 2 * (t1Shifted l).coeff (k + 1) +
      ((l : ℝ) * ((l : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) *
        (t1Shifted l).coeff k = 0 := SphereLib.Internal.lean_service.T1_t1_shifted_coeff_step.main

theorem t1_shifted_ode : ∀ (q : Polynomial ℝ) (a : ℝ),
    (∀ k : ℕ, ((k : ℝ) + 1) ^ 2 * q.coeff (k + 1) +
      (a - (k : ℝ) * ((k : ℝ) + 1)) * q.coeff k = 0) →
    Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative q) +
      Polynomial.C a * q = 0 := SphereLib.Internal.lean_service.T1_t1_shifted_ode.main

theorem t1_affine_ode : ∀ (q : Polynomial ℝ) (a : ℝ),
    Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative q) +
      Polynomial.C a * q = 0 →
    let p := q.comp (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X))
    t1Weight * Polynomial.derivative (Polynomial.derivative p) -
      Polynomial.C 2 * Polynomial.X * Polynomial.derivative p + Polynomial.C a * p = 0 := SphereLib.Internal.lean_service.T1_t1_affine_ode.main

theorem t1_ratio_step : ∀ (l m : ℕ), m < l →
    t1Ratio l (m + 1) * t1Lambda l m = t1Ratio l m := SphereLib.Internal.lean_service.T1_t1_ratio_step.main

theorem t1_square_eval : ∀ (l m : ℕ) (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
    SphereLib.Slepian.assocLegendreN l m x ^ 2 =
      ((2 * (l : ℝ) + 1) / 2) * (t1Square l m).eval x := SphereLib.Internal.lean_service.T1_t1_square_eval.main

theorem t1_trace_sum : ∀ (Θ : ℝ) (L m : ℕ),
    (Matrix.trace (SphereLib.Slepian.capBlock Θ L m)).re =
      ∑ l ∈ Finset.Ico m (L + 1), ∫ x in Real.cos Θ..1,
        SphereLib.Slepian.assocLegendreN l m x ^ 2 := SphereLib.Internal.lean_service.T1_t1_trace_sum.main

theorem t1_jet_succ (l m : ℕ) :
    Polynomial.derivative (t1Jet l m) = t1Jet l (m + 1) := by
  exact (Function.iterate_succ_apply' _ _ _).symm

theorem t1_weight_deriv : Polynomial.derivative t1Weight =
    -(Polynomial.C 2 * Polynomial.X) := by
  simp [t1Weight, pow_two, Polynomial.derivative_mul, map_ofNat]
  ring

theorem t1_lambda_succ (l m : ℕ) :
    t1Lambda l (m + 1) = t1Lambda l m - 2 * ((m : ℝ) + 1) := by
  push_cast [t1Lambda]
  ring

theorem t1_jet_ode (l m : ℕ) :
    t1Weight * t1Jet l (m + 2) -
      Polynomial.C (2 * ((m : ℝ) + 1)) * Polynomial.X * t1Jet l (m + 1) +
      Polynomial.C (t1Lambda l m) * t1Jet l m = 0 := by
  induction m with
  | zero =>
    have h := t1_affine_ode (t1Shifted l) ((l : ℝ) * ((l : ℝ) + 1))
      (t1_shifted_ode _ _ (t1_shifted_coeff_step l))
    simpa [t1Jet, t1Shifted, SphereLib.Slepian.legendrePoly, t1Lambda,
      Function.iterate_succ_apply'] using h
  | succ m ih =>
    have h := congrArg Polynomial.derivative ih
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, zero_mul, zero_add, t1_jet_succ,
      t1_weight_deriv, Polynomial.derivative_zero] at h
    rw [t1_lambda_succ, Polynomial.C_sub, Nat.cast_succ, mul_add,
      mul_one, Polynomial.C_add]
    linear_combination h

theorem t1_square_zero_deriv (l : ℕ) :
    Polynomial.derivative (t1Square l 0) = 2 * t1Flux l 0 := by
  simp only [t1Square, t1Flux, t1Ratio, Nat.sub_zero, Nat.add_zero, div_self (by positivity :
    (l.factorial : ℝ) ≠ 0), Polynomial.C_1, pow_zero, mul_one, one_mul, pow_two,
    Polynomial.derivative_mul, t1_jet_succ]
  ring

theorem t1_square_succ_deriv (l m : ℕ) (hm : m < l) :
    Polynomial.derivative (t1Square l (m + 1)) = t1Flux l (m + 1) - t1Flux l m := by
  have hr := congrArg Polynomial.C (t1_ratio_step l m hm)
  rw [Polynomial.C_mul] at hr
  have h := t1_jet_ode l m
  simp only [t1Square, t1Flux, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_sq, Polynomial.derivative_pow_succ, t1_weight_deriv, t1_jet_succ,
    zero_mul, zero_add, Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
  simp only [pow_succ]
  rw [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1] at h
  linear_combination
    (Polynomial.C (t1Ratio l (m + 1)) * t1Weight ^ m * t1Jet l (m + 1)) * h -
      (t1Weight ^ m * t1Jet l m * t1Jet l (m + 1)) * hr

theorem t1_kernel_deriv (l k : ℕ) (hk : k ≤ l) :
    Polynomial.derivative (t1Kernel l k) = 2 * t1Flux l k := by
  induction k with
  | zero => simpa [t1Kernel] using t1_square_zero_deriv l
  | succ k ih =>
    have he : t1Kernel l (k + 1) = t1Kernel l k + 2 * t1Square l (k + 1) := by
      simp only [t1Kernel, Finset.sum_range_succ, mul_add]
      ring
    rw [he, Polynomial.derivative_add, ← map_ofNat Polynomial.C 2,
      Polynomial.derivative_C_mul, ih (by omega), t1_square_succ_deriv l k (by omega),
      map_ofNat Polynomial.C 2]
    ring

theorem t1_degree_le (l : ℕ) : (SphereLib.Slepian.legendrePoly l).natDegree ≤ l := by
  unfold SphereLib.Slepian.legendrePoly
  refine Polynomial.natDegree_comp_le.trans ?_
  have hb : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree ≤ 1 := by compute_degree
  have hm : (t1Shifted l).natDegree ≤ l :=
    Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_shiftedLegendre l)
  simpa only [t1Shifted, mul_one] using Nat.mul_le_mul hm hb

theorem t1_endpoint (l : ℕ) : (SphereLib.Slepian.legendrePoly l).eval 1 = 1 := by
  unfold SphereLib.Slepian.legendrePoly
  simp [Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_shiftedLegendre]

theorem t1_kernel_eval (l : ℕ) (x : ℝ) : (t1Kernel l l).eval x = 1 := by
  have htop : t1Jet l (l + 1) = 0 :=
    Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt (t1_degree_le l) (Nat.lt_succ_self l))
  have hz : Polynomial.derivative (t1Kernel l l) = 0 := by
    rw [t1_kernel_deriv l l le_rfl]
    simp [t1Flux, htop]
  have he : (t1Kernel l l).eval 1 = 1 := by
    simp [t1Kernel, t1Square, t1Jet, t1Weight, t1Ratio, t1_endpoint,
      Polynomial.eval_finsetSum, Nat.factorial_ne_zero]
  rw [Polynomial.eq_C_of_derivative_eq_zero hz] at he ⊢
  simpa using he

theorem t1_pos_sum_range (l : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ico 1 (l + 1), f m) = ∑ m ∈ Finset.range l, f (m + 1) := by
  simpa [Nat.add_comm] using Finset.sum_Ico_eq_sum_range f 1 (l + 1)

theorem t1_unsold (l : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    SphereLib.Slepian.assocLegendreN l 0 x ^ 2 +
      2 * ∑ m ∈ Finset.Ico 1 (l + 1), SphereLib.Slepian.assocLegendreN l m x ^ 2 =
      (2 * (l : ℝ) + 1) / 2 := by
  rw [t1_pos_sum_range]
  simp_rw [t1_square_eval _ _ _ hx, ← Finset.mul_sum]
  have h := t1_kernel_eval l x
  simp only [t1Kernel, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_finsetSum] at h
  linear_combination ((2 * (l : ℝ) + 1) / 2) * h

theorem t1_row_integral (Θ : ℝ) (l : ℕ) :
    (∫ x in Real.cos Θ..1, SphereLib.Slepian.assocLegendreN l 0 x ^ 2) +
      2 * (∑ m ∈ Finset.Ico 1 (l + 1), ∫ x in Real.cos Θ..1,
        SphereLib.Slepian.assocLegendreN l m x ^ 2) =
      (1 - Real.cos Θ) * ((2 * (l : ℝ) + 1) / 2) := by
  have hc (m : ℕ) : Continuous (fun x : ℝ => SphereLib.Slepian.assocLegendreN l m x ^ 2) := by
    have hp := (t1Jet l m).continuous
    unfold SphereLib.Slepian.assocLegendreN
    exact ((continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity)))).mul hp).pow 2
  have hi : IntervalIntegrable (fun x : ℝ => (2 : ℝ) * ∑ m ∈ Finset.Ico 1 (l + 1),
      SphereLib.Slepian.assocLegendreN l m x ^ 2) MeasureTheory.volume (Real.cos Θ) 1 :=
    ((continuous_finsetSum _ fun m _ => hc m).const_mul 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum (fun m _ => (hc m).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hc 0).intervalIntegrable _ _) hi]
  calc
    _ = ∫ _ in Real.cos Θ..1, (2 * (l : ℝ) + 1) / 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (Real.cos_le_one Θ)] at hx
      exact t1_unsold l x ⟨(Real.neg_one_le_cos Θ).trans hx.1, hx.2⟩
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

theorem t1_sum_odd (L : ℕ) :
    (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / 2) = ((L : ℝ) + 1) ^ 2 / 2 := by
  induction L with
  | zero => norm_num [Finset.sum_range_succ]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem main : ∀ (Θ : ℝ) (L : ℕ),
  (Matrix.trace (SphereLib.Slepian.capBlock Θ L 0)).re
    + 2 * ∑ m ∈ Finset.Icc 1 L, (Matrix.trace (SphereLib.Slepian.capBlock Θ L m)).re
    = ((L : ℝ) + 1) ^ 2 * (1 - Real.cos Θ) / 2 := by
  intro Θ L
  simp_rw [t1_trace_sum, ← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_Ico_comm]
  let f : ℕ → ℝ := fun l =>
    ∑ m ∈ Finset.Ico 1 (l + 1), ∫ x in Real.cos Θ..1, SphereLib.Slepian.assocLegendreN l m x ^ 2
  have hpad : (∑ l ∈ Finset.Ico 0 (L + 1), f l) = ∑ l ∈ Finset.Ico 1 (L + 1), f l := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (show 0 < L + 1 by omega)]
    simp [f]
  change (∑ l ∈ Finset.Ico 0 (L + 1), ∫ x in Real.cos Θ..1,
    SphereLib.Slepian.assocLegendreN l 0 x ^ 2) + 2 * (∑ l ∈ Finset.Ico 1 (L + 1), f l) = _
  rw [← hpad, Finset.mul_sum, ← Finset.sum_add_distrib]
  dsimp only [f]
  simp_rw [t1_row_integral]
  rw [← Finset.mul_sum, Nat.Ico_zero_eq_range, t1_sum_odd]
  ring


end SphereLib.Internal.lean_service.T1
