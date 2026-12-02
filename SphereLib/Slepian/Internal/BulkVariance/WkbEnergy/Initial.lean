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

/-! The proof of `BulkVariance.WkbEnergy.Initial`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Initial

theorem main : SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs.weInitial := by
  intro B k qv w0 w1 hB hk hq hsum
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hk
  have hkne : k ≠ 0 := ne_of_gt hkpos
  have hw0abs : |w0| ≤ B / k := by
    have hw1nonneg : 0 ≤ |w1| / k := div_nonneg (abs_nonneg w1) hkpos.le
    nlinarith [abs_nonneg w0]
  have hw1div : |w1| / k ≤ B / k := by
    nlinarith [abs_nonneg w0]
  have hw1abs : |w1| ≤ B := by
    have hmul := mul_le_mul_of_nonneg_right hw1div hkpos.le
    calc
      |w1| = (|w1| / k) * k := by field_simp [hkne]
      _ ≤ (B / k) * k := hmul
      _ = B := by field_simp [hkne]
  have hqpos : 0 < qv := lt_of_lt_of_le (one_div_pos.mpr hB) hq
  have hBq : 1 ≤ B * qv := by
    have hmul := mul_le_mul_of_nonneg_left hq hB.le
    have hcancel : B * (1 / B) = 1 := by field_simp [ne_of_gt hB]
    nlinarith
  have hB2q : B ≤ B ^ 2 * qv := by
    have hmul := mul_le_mul_of_nonneg_left hBq hB.le
    nlinarith
  have hfrac : |w1| / (k * qv) ≤ B ^ 2 / k := by
    apply (div_le_iff₀ (mul_pos hkpos hqpos)).2
    calc
      |w1| ≤ B := hw1abs
      _ ≤ B ^ 2 * qv := hB2q
      _ = (B ^ 2 / k) * (k * qv) := by field_simp [hkne]
  have habsfrac : |w1 / (k * qv)| ≤ B ^ 2 / k := by
    calc
      |w1 / (k * qv)| = |w1| / (k * qv) := by
        rw [abs_div, abs_of_pos (mul_pos hkpos hqpos)]
      _ ≤ B ^ 2 / k := hfrac
  have hsq0 : w0 ^ 2 ≤ B ^ 2 / k ^ 2 := by
    have hsq : w0 ^ 2 ≤ (B / k) ^ 2 := by
      rw [← sq_abs w0, sq_le_sq₀ (abs_nonneg w0) (by positivity)]
      exact hw0abs
    calc
      w0 ^ 2 ≤ (B / k) ^ 2 := hsq
      _ = B ^ 2 / k ^ 2 := by field_simp [hkne]
  have hsq1 : (w1 / (k * qv)) ^ 2 ≤ B ^ 4 / k ^ 2 := by
    have hsq : (w1 / (k * qv)) ^ 2 ≤ (B ^ 2 / k) ^ 2 := by
      rw [← sq_abs (w1 / (k * qv))]
      rw [sq_le_sq₀ (abs_nonneg (w1 / (k * qv))) (by positivity)]
      exact habsfrac
    calc
      (w1 / (k * qv)) ^ 2 ≤ (B ^ 2 / k) ^ 2 := hsq
      _ = B ^ 4 / k ^ 2 := by field_simp [hkne]
  have hsum' : w0 ^ 2 + (w1 / (k * qv)) ^ 2 ≤ B ^ 2 / k ^ 2 + B ^ 4 / k ^ 2 :=
    add_le_add hsq0 hsq1
  have hnonneg : 0 ≤ B ^ 2 / k ^ 2 + B ^ 4 / k ^ 2 := by positivity
  calc
    w0 ^ 2 + (w1 / (k * qv)) ^ 2 ≤ B ^ 2 / k ^ 2 + B ^ 4 / k ^ 2 := hsum'
    _ ≤ 2 * (B ^ 2 / k ^ 2 + B ^ 4 / k ^ 2) := by nlinarith
    _ = (2 * B ^ 2 + 2 * B ^ 4) / k ^ 2 := by field_simp [hkne]


end SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Initial
