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
import SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs

/-! The proof of `BulkVariance.WkbEnergy.EnergyDeriv`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.EnergyDeriv

theorem main : SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs.weEnergyDeriv := by
  intro B hB
  refine ⟨8 * B ^ 2 + 1, by positivity, ?_⟩
  intro k q r w t hk hw hq hqlo hqhi hqd hr hF
  have hkpos : 0 < k := by linarith
  have hqpos : 0 < q t := lt_of_lt_of_le (one_div_pos.mpr hB) hqlo
  have hwderiv : ContDiffAt ℝ 1 (deriv w) t := by
    exact hw.derivWithin (by norm_num)
  have hwd : HasDerivAt w (deriv w t) t :=
    (hw.differentiableAt (by simp)).hasDerivAt
  have hwdd : HasDerivAt (deriv w) (deriv (deriv w) t) t :=
    (hwderiv.differentiableAt (by simp)).hasDerivAt
  have hqd' : HasDerivAt q (deriv q t) t :=
    (hq.differentiableAt (by simp)).hasDerivAt
  have hden : HasDerivAt (fun s => k * q s) (k * deriv q t) t :=
    HasDerivAt.const_mul k hqd'
  have hden0 : k * q t ≠ 0 := ne_of_gt (mul_pos hkpos hqpos)
  have hquot : HasDerivAt (fun s => deriv w s / (k * q s))
      ((deriv (deriv w) t * (k * q t) - deriv w t * (k * deriv q t)) /
        (k * q t) ^ 2) t :=
    hwdd.div hden hden0
  have hwsq : HasDerivAt (w ^ 2) (2 * w t * deriv w t) t := by
    simpa using hwd.pow 2
  have hquotSq : HasDerivAt ((fun s => deriv w s / (k * q s)) ^ 2)
      (2 * (deriv w t / (k * q t)) *
        ((deriv (deriv w) t * (k * q t) - deriv w t * (k * deriv q t)) /
          (k * q t) ^ 2)) t := by
    simpa using hquot.pow 2
  have henergy : HasDerivAt
      (fun s => w s ^ 2 + (deriv w s / (k * q s)) ^ 2)
      (2 * w t * deriv w t + 2 * (deriv w t / (k * q t)) *
        ((deriv (deriv w) t * (k * q t) - deriv w t * (k * deriv q t)) /
          (k * q t) ^ 2)) t := by
    convert hwsq.add hquotSq using 1
  have hEd := henergy.deriv
  let x : ℝ := w t
  let p : ℝ := deriv w t / (k * q t)
  let F : ℝ := deriv (deriv w) t + (k ^ 2 * q t ^ 2 + r t) * w t
  have hformula : deriv (fun s => w s ^ 2 + (deriv w s / (k * q s)) ^ 2) t =
      2 * p * F / (k * q t) - 2 * (r t) * x * p / (k * q t) -
        2 * p ^ 2 * deriv q t / q t := by
    rw [hEd]
    dsimp [p, F, x]
    field_simp [ne_of_gt hkpos, ne_of_gt hqpos]
    <;> ring
  have hqinv : 0 < 1 / q t ∧ 1 / q t ≤ B := by
    constructor
    · exact one_div_pos.mpr hqpos
    · apply (div_le_iff₀ hqpos).2
      have hmul : B * (1 / B) ≤ B * q t := mul_le_mul_of_nonneg_left hqlo hB.le
      have hident : B * (1 / B) = (1 : ℝ) := by field_simp
      rw [← hident]
      simpa [mul_comm] using hmul
  have hkInv : 0 < 1 / k ∧ 1 / k ≤ 2 := by
    constructor
    · exact one_div_pos.mpr hkpos
    · apply (div_le_iff₀ hkpos).2
      nlinarith
  have hdenInv : 0 < 1 / (k * q t) ∧ 1 / (k * q t) ≤ B / k := by
    constructor
    · exact one_div_pos.mpr (mul_pos hkpos hqpos)
    · have hmul := mul_le_mul_of_nonneg_left hqinv.2 (le_of_lt (one_div_pos.mpr hkpos))
      have heq : (1 / k) * (1 / q t) = 1 / (k * q t) := by
        field_simp
      rw [← heq]
      convert hmul using 1 <;> ring
  have hdenInv2 : 1 / (k * q t) ≤ 2 * B := by
    calc
      1 / (k * q t) ≤ B / k := hdenInv.2
      _ = B * (1 / k) := by ring
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left hkInv.2 hB.le
      _ = 2 * B := by ring
  have hpabs : 0 ≤ |p| := abs_nonneg p
  have hxabs : 0 ≤ |x| := abs_nonneg x
  have hFabs : |F| ≤ B := by simpa [F, x] using hF
  have hterm1 : |2 * p * F / (k * q t)| ≤ B ^ 2 * (p ^ 2 + 1 / k ^ 2) := by
    have hrepr : |2 * p * F / (k * q t)| =
        (2 * |p| * |F|) * (1 / (k * q t)) := by
      simp [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos hkpos, abs_of_pos hqpos]
      ring
    rw [hrepr]
    have hA : 2 * |p| * |F| ≤ 2 * |p| * B := by
      exact mul_le_mul_of_nonneg_left hFabs (by positivity)
    have hbase : (2 * |p| * |F|) * (1 / (k * q t)) ≤
        (2 * |p| * B) * (B / k) :=
      mul_le_mul hA hdenInv.2 (by positivity) (by positivity)
    have hinvSq : (1 / k) ^ 2 = 1 / k ^ 2 := by
      field_simp [ne_of_gt hkpos]
    have hsquare' : 2 * |p| * (1 / k) ≤ p ^ 2 + (1 / k) ^ 2 := by
      nlinarith [sq_nonneg (|p| - 1 / k), sq_abs p]
    have hsquare : 2 * |p| / k ≤ p ^ 2 + 1 / k ^ 2 := by
      calc
        2 * |p| / k = 2 * |p| * (1 / k) := by field_simp [ne_of_gt hkpos]
        _ ≤ p ^ 2 + (1 / k) ^ 2 := hsquare'
        _ = p ^ 2 + 1 / k ^ 2 := by rw [hinvSq]
    calc
      (2 * |p| * |F|) * (1 / (k * q t)) ≤ (2 * |p| * B) * (B / k) := hbase
      _ = B ^ 2 * (2 * |p| / k) := by ring
      _ ≤ B ^ 2 * (p ^ 2 + 1 / k ^ 2) :=
        mul_le_mul_of_nonneg_left hsquare (sq_nonneg B)
  have hterm2 : |2 * (r t) * x * p / (k * q t)| ≤
      4 * B ^ 2 * (x ^ 2 + p ^ 2) := by
    have hrepr : |2 * (r t) * x * p / (k * q t)| =
        (2 * |r t| * |x| * |p|) * (1 / (k * q t)) := by
      simp [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos hkpos, abs_of_pos hqpos]
      ring
    rw [hrepr]
    have hA : 2 * |r t| * |x| * |p| ≤ 2 * B * |x| * |p| := by
      have hr2 : 2 * |r t| ≤ 2 * B := mul_le_mul_of_nonneg_left hr (by norm_num)
      calc
        2 * |r t| * |x| * |p| = (2 * |r t|) * (|x| * |p|) := by ring
        _ ≤ (2 * B) * (|x| * |p|) := mul_le_mul_of_nonneg_right hr2 (by positivity)
        _ = 2 * B * |x| * |p| := by ring
    have hbase : (2 * |r t| * |x| * |p|) * (1 / (k * q t)) ≤
        (2 * B * |x| * |p|) * (2 * B) :=
      mul_le_mul hA hdenInv2 (by positivity) (by positivity)
    have hab : |x| * |p| ≤ x ^ 2 + p ^ 2 := by
      nlinarith [sq_nonneg (|x| - |p|), sq_abs x, sq_abs p]
    calc
      (2 * |r t| * |x| * |p|) * (1 / (k * q t)) ≤
          (2 * B * |x| * |p|) * (2 * B) := hbase
      _ = 4 * B ^ 2 * (|x| * |p|) := by ring
      _ ≤ 4 * B ^ 2 * (x ^ 2 + p ^ 2) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
  have hterm3 : |2 * p ^ 2 * deriv q t / q t| ≤ 2 * B ^ 2 * p ^ 2 := by
    have hrepr : |2 * p ^ 2 * deriv q t / q t| =
        (2 * p ^ 2 * |deriv q t|) * (1 / q t) := by
      simp [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos hqpos]
      ring
    rw [hrepr]
    have hA : 2 * p ^ 2 * |deriv q t| ≤ 2 * p ^ 2 * B := by
      exact mul_le_mul_of_nonneg_left hqd (by positivity)
    calc
      (2 * p ^ 2 * |deriv q t|) * (1 / q t) ≤ (2 * p ^ 2 * B) * B :=
        mul_le_mul hA hqinv.2 (by positivity) (by positivity)
      _ = 2 * B ^ 2 * p ^ 2 := by ring
  have htri : |deriv (fun s => w s ^ 2 + (deriv w s / (k * q s)) ^ 2) t| ≤
      |2 * p * F / (k * q t)| +
        |2 * (r t) * x * p / (k * q t)| +
        |2 * p ^ 2 * deriv q t / q t| := by
    rw [hformula]
    calc
      |2 * p * F / (k * q t) - 2 * (r t) * x * p / (k * q t) -
          2 * p ^ 2 * deriv q t / q t| ≤
        |2 * p * F / (k * q t) - 2 * (r t) * x * p / (k * q t)| +
          |2 * p ^ 2 * deriv q t / q t| := abs_sub _ _
      _ ≤ |2 * p * F / (k * q t)| + |2 * (r t) * x * p / (k * q t)| +
          |2 * p ^ 2 * deriv q t / q t| := by
        have hsub := abs_sub (2 * p * F / (k * q t)) (2 * (r t) * x * p / (k * q t))
        linarith
  have hsum :
      |2 * p * F / (k * q t)| +
        |2 * (r t) * x * p / (k * q t)| +
        |2 * p ^ 2 * deriv q t / q t| ≤
      (8 * B ^ 2 + 1) * (x ^ 2 + p ^ 2 + 1 / k ^ 2) := by
    calc
      _ ≤ B ^ 2 * (p ^ 2 + 1 / k ^ 2) +
          4 * B ^ 2 * (x ^ 2 + p ^ 2) + 2 * B ^ 2 * p ^ 2 :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ (8 * B ^ 2 + 1) * (x ^ 2 + p ^ 2 + 1 / k ^ 2) := by
        have hBxx : 0 ≤ B ^ 2 * x ^ 2 := mul_nonneg (sq_nonneg B) (sq_nonneg x)
        have hBpp : 0 ≤ B ^ 2 * p ^ 2 := mul_nonneg (sq_nonneg B) (sq_nonneg p)
        have hkinv2 : 0 ≤ 1 / k ^ 2 := by positivity
        have hBkk : 0 ≤ B ^ 2 * (1 / k ^ 2) := mul_nonneg (sq_nonneg B) hkinv2
        nlinarith [hBxx, hBpp, hBkk, sq_nonneg x, sq_nonneg p, hkinv2]
  calc
    |deriv (fun s => w s ^ 2 + (deriv w s / (k * q s)) ^ 2) t| ≤
        |2 * p * F / (k * q t)| +
          |2 * (r t) * x * p / (k * q t)| +
          |2 * p ^ 2 * deriv q t / q t| := htri
    _ ≤ (8 * B ^ 2 + 1) * (x ^ 2 + p ^ 2 + 1 / k ^ 2) := hsum


end SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.EnergyDeriv
