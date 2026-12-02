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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.BinomialRate`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.BinomialRate

lemma t3binom_pos_test (n : ℕ) : 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n := by
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom
  have hc : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  exact div_pos (by exact_mod_cast hc) (by positivity)

lemma choose_factorial_identity_test (n : ℕ) :
    (Nat.choose (2 * n) n : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
  have hNat : Nat.choose (2 * n) n * n.factorial ^ 2 = (2 * n).factorial := by
    simpa [pow_two, Nat.mul_assoc, show 2 * n - n = n by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega))
  exact_mod_cast hNat

lemma wallis_relation_test (n : ℕ) :
    Real.Wallis.W n = 1 / (((2 * n + 1 : ℕ) : ℝ) *
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n) ^ 2) := by
  rw [Real.Wallis.W_eq_factorial_ratio]
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom
  have hfac := choose_factorial_identity_test n
  have hp : (2 : ℝ) ^ (4 * n) = (4 : ℝ) ^ (2 * n) := by
    norm_num [pow_mul]
  have hp2 : ((4 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ (2 * n) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hp, ← hp2, ← hfac]
  field_simp
  push_cast
  ring

noncomputable def t3R_test (n : ℕ) : ℝ :=
  Real.sqrt (Real.pi * (n : ℝ)) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n

lemma t3R_nonneg_test (n : ℕ) : 0 ≤ t3R_test n := by
  unfold t3R_test
  exact mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (t3binom_pos_test n))

lemma t3R_pos_test {n : ℕ} (hn : 0 < n) : 0 < t3R_test n := by
  unfold t3R_test
  apply mul_pos
  · exact Real.sqrt_pos.2 (mul_pos Real.pi_pos (by exact_mod_cast hn))
  · exact t3binom_pos_test n

lemma t3R_sq_test (n : ℕ) :
    t3R_test n ^ 2 = Real.pi * (n : ℝ) /
      (((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n) := by
  unfold t3R_test
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [wallis_relation_test]
  field_simp [ne_of_gt (t3binom_pos_test n)]

lemma t3R_sq_alt_test (n : ℕ) :
    t3R_test n ^ 2 =
      (Real.pi * ((n : ℝ) / (2 * (n : ℝ) + 1))) / Real.Wallis.W n := by
  rw [t3R_sq_test]
  field_simp [ne_of_gt (Real.Wallis.W_pos n)]
  push_cast
  ring

lemma t3R_sq_tendsto_test :
    Filter.Tendsto (fun n : ℕ => t3R_test n ^ 2) Filter.atTop (nhds 1) := by
  have hn := Stirling.tendsto_self_div_two_mul_self_add_one
  have hw := Real.Wallis.tendsto_W_nhds_pi_div_two
  have hbase : Filter.Tendsto
      (fun n : ℕ => (Real.pi * ((n : ℝ) / (2 * (n : ℝ) + 1))) / Real.Wallis.W n)
      Filter.atTop
      (nhds ((Real.pi * (1 / 2 : ℝ)) / (Real.pi / 2))) := by
    exact (tendsto_const_nhds.mul hn).div hw (ne_of_gt (by positivity))
  have hlim : (Real.pi * (1 / 2 : ℝ)) / (Real.pi / 2) = 1 := by
    field_simp
  rw [hlim] at hbase
  apply Filter.Tendsto.congr' (f₁ := fun n : ℕ =>
    (Real.pi * ((n : ℝ) / (2 * (n : ℝ) + 1))) / Real.Wallis.W n)
    (f₂ := fun n : ℕ => t3R_test n ^ 2) ?_ hbase
  filter_upwards [] with n
  exact (t3R_sq_alt_test n).symm

lemma t3R_tendsto_test :
    Filter.Tendsto t3R_test Filter.atTop (nhds 1) := by
  have hs := (Real.continuous_sqrt.continuousAt).tendsto.comp t3R_sq_tendsto_test
  have hs' : Filter.Tendsto (fun n : ℕ => Real.sqrt (t3R_test n ^ 2))
      Filter.atTop (nhds 1) := by
    convert hs using 1
    · rfl
    · rw [Real.sqrt_one]
  apply Filter.Tendsto.congr' (f₁ := fun n : ℕ => Real.sqrt (t3R_test n ^ 2))
    (f₂ := t3R_test) ?_ hs'
  filter_upwards [] with n
  simp [t3R_nonneg_test n]

lemma t3R_succ_sq_test {n : ℕ} (hn : 0 < n) :
    t3R_test (n + 1) ^ 2 = t3R_test n ^ 2 *
      (1 + 1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
  rw [t3R_sq_test (n + 1), t3R_sq_test n, Real.Wallis.W_succ]
  push_cast
  field_simp [ne_of_gt (Real.Wallis.W_pos n), ne_of_gt (by exact_mod_cast hn)]
  ring

lemma t3R_log_step_test {n : ℕ} (hn : 0 < n) :
    0 ≤ Real.log (t3R_test (n + 1)) - Real.log (t3R_test n) ∧
    Real.log (t3R_test (n + 1)) - Real.log (t3R_test n) ≤
      1 / (8 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  have hsq := t3R_succ_sq_test hn
  have hp := t3R_pos_test hn
  have hq : 0 < (1 : ℝ) + 1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by positivity
  have hlogsq := congrArg Real.log hsq
  rw [Real.log_pow,
    Real.log_mul (pow_ne_zero 2 (ne_of_gt hp)) (ne_of_gt hq),
    Real.log_pow] at hlogsq
  have hEq : Real.log (t3R_test (n + 1)) - Real.log (t3R_test n) =
      Real.log (1 + 1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) / 2 := by
    linarith
  have hx : 0 < 1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by positivity
  have hlognonneg : 0 ≤ Real.log (1 + 1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
    Real.log_nonneg (by linarith)
  have hlogbound : Real.log (1 + 1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) ≤
      1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos hq
    linarith
  constructor
  · rw [hEq]
    positivity
  · rw [hEq]
    calc
      _ ≤ (1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) / 2 := by
        exact div_le_div_of_nonneg_right hlogbound (by norm_num)
      _ = 1 / (8 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        field_simp
        norm_num

lemma t3R_log_telescope_test {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 ≤ Real.log (t3R_test (n + k)) - Real.log (t3R_test n) ∧
    Real.log (t3R_test (n + k)) - Real.log (t3R_test n) ≤
      1 / (8 * (n : ℝ)) - 1 / (8 * ((n + k : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j : ℕ := n + k
    have hj : 0 < j := by dsimp [j]; omega
    have hs := t3R_log_step_test hj
    have hidx : n + (k + 1) = j + 1 := by dsimp [j]; omega
    have hsplit :
        Real.log (t3R_test (n + (k + 1))) - Real.log (t3R_test n) =
          (Real.log (t3R_test (j + 1)) - Real.log (t3R_test j)) +
            (Real.log (t3R_test j) - Real.log (t3R_test n)) := by
      rw [hidx]
      ring
    constructor
    · rw [hsplit]
      linarith [hs.1, ih.1]
    · rw [hsplit]
      calc
        _ ≤ 1 / (8 * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) +
            (1 / (8 * (n : ℝ)) - 1 / (8 * ((n + k : ℕ) : ℝ))) :=
          add_le_add hs.2 (by simpa [j] using ih.2)
        _ = 1 / (8 * (n : ℝ)) - 1 / (8 * ((n + (k + 1) : ℕ) : ℝ)) := by
          rw [hidx]
          simp [j]
          push_cast
          field_simp
          ring

lemma t3R_log_tendsto_test :
    Filter.Tendsto (fun n : ℕ => Real.log (t3R_test n)) Filter.atTop (nhds 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp t3R_tendsto_test
  convert h using 1
  · rfl
  · rw [Real.log_one]

lemma t3R_log_bounds_test {n : ℕ} (hn : 0 < n) :
    -1 / (8 * (n : ℝ)) ≤ Real.log (t3R_test n) ∧
      Real.log (t3R_test n) ≤ 0 := by
  have hshift : Filter.Tendsto (fun k : ℕ => Real.log (t3R_test (n + k)))
      Filter.atTop (nhds 0) := by
    have h := t3R_log_tendsto_test.comp (Filter.tendsto_add_atTop_nat n)
    convert h using 1
    · ext k
      simp [Nat.add_comm]
  have hF : Filter.Tendsto
      (fun k : ℕ => Real.log (t3R_test (n + k)) - Real.log (t3R_test n))
      Filter.atTop (nhds (-Real.log (t3R_test n))) := by
    simpa using hshift.sub (tendsto_const_nhds :
      Filter.Tendsto (fun _ : ℕ => Real.log (t3R_test n)) Filter.atTop
        (nhds (Real.log (t3R_test n))))
  have hpoint (k : ℕ) :
      Real.log (t3R_test (n + k)) - Real.log (t3R_test n) ≤ 1 / (8 * (n : ℝ)) := by
    have ht := (t3R_log_telescope_test hn k).2
    have hnneg : 0 ≤ 1 / (8 * ((n + k : ℕ) : ℝ)) := by positivity
    linarith
  have hlo := le_of_tendsto_of_tendsto' hF
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => 1 / (8 * (n : ℝ)))
      Filter.atTop (nhds (1 / (8 * (n : ℝ))))) hpoint
  have hupoint (k : ℕ) : Real.log (t3R_test n) ≤ Real.log (t3R_test (n + k)) := by
    have ht := (t3R_log_telescope_test hn k).1
    linarith
  have hup := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => Real.log (t3R_test n))
      Filter.atTop (nhds (Real.log (t3R_test n)))) hshift hupoint
  constructor
  · simpa [neg_div] using neg_le_neg hlo
  · exact hup

theorem main : SphereLib.Slepian.Internal.BulkVariance.Defs.t3binomRate := by
  intro n hn
  change |t3R_test n - 1| ≤ 1 / (8 * (n : ℝ))
  have hb := t3R_log_bounds_test hn
  have hp := t3R_pos_test hn
  have hLowLog : -(1 / (8 * (n : ℝ))) ≤ Real.log (t3R_test n) := by
    simpa [neg_div] using hb.1
  have hLowExp : Real.exp (-(1 / (8 * (n : ℝ)))) ≤ t3R_test n := by
    calc
      Real.exp (-(1 / (8 * (n : ℝ)))) ≤ Real.exp (Real.log (t3R_test n)) :=
        Real.exp_le_exp.mpr hLowLog
      _ = t3R_test n := Real.exp_log hp
  have hUpper : t3R_test n ≤ 1 := by
    calc
      t3R_test n = Real.exp (Real.log (t3R_test n)) := (Real.exp_log hp).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hb.2
      _ = 1 := by simp
  have hExp : 1 - 1 / (8 * (n : ℝ)) ≤
      Real.exp (-(1 / (8 * (n : ℝ)))) := by
    have h := Real.add_one_le_exp (-(1 / (8 * (n : ℝ))))
    linarith
  have hLower : 1 - 1 / (8 * (n : ℝ)) ≤ t3R_test n := le_trans hExp hLowExp
  rw [abs_of_nonpos (sub_nonpos.mpr hUpper)]
  linarith


end SphereLib.Slepian.Internal.BulkVariance.BinomialRate
