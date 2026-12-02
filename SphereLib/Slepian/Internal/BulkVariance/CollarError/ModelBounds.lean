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
import SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs

/-! The proof of `BulkVariance.CollarError.ModelBounds`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CollarError.ModelBounds

theorem sinc_abs_inv_bound (x : ℝ) (hx : x ≠ 0) :
    |Real.sinc x| ≤ 1 / |x| := by
  rw [Real.sinc_of_ne_zero hx, abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg x)

theorem main : SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.ceModelBounds := by
  intro B hB
  refine ⟨B + B ^ 2, ?_, ?_⟩
  · positivity
  · intro k q t s hk hts hq hcont
    have htI : t ∈ Set.Icc t s := ⟨le_rfl, hts⟩
    have hsI : s ∈ Set.Icc t s := ⟨hts, le_rfl⟩
    have hqt := hq t htI
    have hqs := hq s hsI
    have hqt0 : 0 ≤ q t := le_trans (by positivity) hqt.1
    have hqs0 : 0 ≤ q s := le_trans (by positivity) hqs.1
    have hprod : q t * q s ≤ B ^ 2 := by
      calc
        q t * q s ≤ B * B := mul_le_mul hqt.2 hqs.2 hqs0 hB.le
        _ = B ^ 2 := by ring
    have hroot : Real.sqrt (q t * q s) ≤ B := by
      rw [Real.sqrt_le_iff]
      exact ⟨hB.le, by nlinarith [hprod]⟩
    have hroot0 : 0 ≤ Real.sqrt (q t * q s) := Real.sqrt_nonneg _
    let z : ℝ := ∫ w in t..s, q w
    have hmodel : SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s =
        Real.sqrt (q t * q s) * (k / Real.pi) * Real.sinc (k * z) := by
      simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3model, z]
    have hkpi0 : 0 ≤ k / Real.pi := div_nonneg hk.le Real.pi_pos.le
    have hnear : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s| ≤ B * (k / Real.pi) := by
      rw [hmodel, abs_mul, abs_mul, abs_of_nonneg hroot0, abs_of_nonneg hkpi0]
      calc
        Real.sqrt (q t * q s) * (k / Real.pi) * |Real.sinc (k * z)| ≤
            Real.sqrt (q t * q s) * (k / Real.pi) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (mul_nonneg hroot0 hkpi0)
        _ ≤ B * (k / Real.pi) := by
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_right hroot (div_nonneg hk.le Real.pi_pos.le))
    have hnearC : B * (k / Real.pi) ≤ (B + B ^ 2) * k := by
      calc
        B * (k / Real.pi) ≤ B * k :=
          mul_le_mul_of_nonneg_left (div_le_self hk.le (by linarith [Real.two_le_pi])) hB.le
        _ ≤ (B + B ^ 2) * k := by
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) hk.le
    refine ⟨hnear.trans hnearC, ?_⟩
    intro htslt
    have hzlower : (s - t) / B ≤ z := by
      dsimp [z]
      calc
        (s - t) / B = ∫ w in t..s, (1 / B : ℝ) := by
          simp [intervalIntegral.integral_const, div_eq_mul_inv, mul_comm]
        _ ≤ ∫ w in t..s, q w := by
          apply intervalIntegral.integral_mono_on hts
          · exact intervalIntegrable_const
          · exact hcont.intervalIntegrable_of_Icc hts
          · intro w hw
            exact (hq w hw).1
    have hdz : 0 < s - t := sub_pos.mpr htslt
    have hzpos : 0 < z := lt_of_lt_of_le (div_pos hdz hB) hzlower
    have hargpos : 0 < k * z := mul_pos hk hzpos
    have hsincfar : |Real.sinc (k * z)| ≤ 1 / (k * z) := by
      calc
        |Real.sinc (k * z)| ≤ 1 / |k * z| := sinc_abs_inv_bound _ (ne_of_gt hargpos)
        _ = 1 / (k * z) := by rw [abs_of_pos hargpos]
    have hfar : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s| ≤
        B * (k / Real.pi) * (1 / (k * z)) := by
      rw [hmodel, abs_mul, abs_mul, abs_of_nonneg hroot0, abs_of_nonneg hkpi0]
      calc
        Real.sqrt (q t * q s) * (k / Real.pi) * |Real.sinc (k * z)| ≤
            Real.sqrt (q t * q s) * (k / Real.pi) * (1 / (k * z)) :=
          mul_le_mul_of_nonneg_left hsincfar (mul_nonneg hroot0 hkpi0)
        _ ≤ B * (k / Real.pi) * (1 / (k * z)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hroot hkpi0)
            (div_nonneg (by positivity) hargpos.le)
    have hcancel : B * (k / Real.pi) * (1 / (k * z)) = B / (Real.pi * z) := by
      field_simp [ne_of_gt hk, ne_of_gt hzpos, Real.pi_ne_zero]
      <;> ring
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hden : (s - t) / B ≤ Real.pi * z := by
      calc
        (s - t) / B ≤ z := hzlower
        _ ≤ Real.pi * z := by
          have := mul_le_mul_of_nonneg_right hpi1 hzpos.le
          simpa using this
    have hinv : 1 / (Real.pi * z) ≤ B / (s - t) := by
      have h := one_div_le_one_div_of_le (div_pos hdz hB) hden
      have hp : 1 / ((s - t) / B) = B / (s - t) := by
        field_simp [ne_of_gt hB, ne_of_gt hdz]
      rw [← hp]
      exact h
    have hfarC : B / (Real.pi * z) ≤ (B + B ^ 2) / (s - t) := by
      calc
        B / (Real.pi * z) ≤ B * (B / (s - t)) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hB.le
        _ = B ^ 2 / (s - t) := by ring
        _ ≤ (B + B ^ 2) / (s - t) := by
          apply div_le_div_of_nonneg_right ?_ hdz.le
          nlinarith [sq_nonneg B]
    exact hfar.trans (hcancel ▸ hfarC)


end SphereLib.Slepian.Internal.BulkVariance.CollarError.ModelBounds
