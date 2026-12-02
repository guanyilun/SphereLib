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
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs

/-! The proof of `BulkVariance.AdjacentPhase.QGap`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.QGap

theorem main : SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs.apQGap := by
  intro ρ hρ0 hρ1
  have hradρ : 0 < 1 - ρ ^ 2 := by
    have hprod : 0 < (1 - ρ) * (1 + ρ) :=
      mul_pos (sub_pos.mpr hρ1) (by positivity)
    nlinarith
  let s₀ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hs₀ : 0 < s₀ := by
    dsimp [s₀]
    exact Real.sqrt_pos.2 hradρ
  refine ⟨1 / s₀, ?_, ?_⟩
  · positivity
  · intro L m t hsin hratio
    let k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L
    let x : ℝ := (m : ℝ) / (k * Real.sin t)
    let y : ℝ := (m : ℝ) / ((k + 1) * Real.sin t)
    have hk : 0 < k := by
      dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
      positivity
    have hknext : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) = k + 1 := by
      simp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k, Nat.cast_add]
      ring
    have hs : 0 < Real.sin t := hsin
    have hx0 : 0 ≤ x := by
      dsimp [x]
      positivity
    have hxρ : x ≤ ρ := by
      simpa [x, k, div_div] using hratio
    have hf0 : 0 ≤ k / (k + 1) := div_nonneg (le_of_lt hk) (le_of_lt (by linarith))
    have hf1 : k / (k + 1) ≤ 1 := (div_le_iff₀ (by linarith : 0 < k + 1)).2 (by linarith)
    have hyrel : y = x * (k / (k + 1)) := by
      dsimp [y, x]
      field_simp [ne_of_gt hk, ne_of_gt hs, ne_of_gt (by linarith : 0 < k + 1)]
      <;> ring
    have hy0 : 0 ≤ y := by rw [hyrel]; positivity
    have hyx : y ≤ x := by
      rw [hyrel]
      calc
        x * (k / (k + 1)) ≤ x * 1 := mul_le_mul_of_nonneg_left hf1 hx0
        _ = x := mul_one x
    have hx2 : x ^ 2 ≤ ρ ^ 2 := by
      have hprod : 0 ≤ (ρ - x) * (ρ + x) :=
        mul_nonneg (sub_nonneg.mpr hxρ) (by positivity)
      nlinarith
    have hy2 : y ^ 2 ≤ ρ ^ 2 := by
      have hprod : 0 ≤ (x - y) * (x + y) :=
        mul_nonneg (sub_nonneg.mpr hyx) (by positivity)
      nlinarith
    have hradx : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hrady : 0 ≤ 1 - y ^ 2 := by nlinarith
    have hqx : s₀ ≤ Real.sqrt (1 - x ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have hqy : s₀ ≤ Real.sqrt (1 - y ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have hqmon : Real.sqrt (1 - x ^ 2) ≤ Real.sqrt (1 - y ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (by positivity : 0 ≤ x + y)]
    have hq0 : SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t = Real.sqrt (1 - x ^ 2) := by
      simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3q, x, k, div_div]
    have hq1 : SphereLib.Slepian.Internal.BulkVariance.Defs.t3q (L + 1) m t = Real.sqrt (1 - y ^ 2) := by
      simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3q, y, k, hknext, div_div]
    let d : ℝ := Real.sqrt (1 - y ^ 2) - Real.sqrt (1 - x ^ 2)
    have hd0 : 0 ≤ d := by
      dsimp [d]
      linarith
    have hdprod : d * (Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - x ^ 2)) = x ^ 2 - y ^ 2 := by
      dsimp [d]
      nlinarith [Real.sq_sqrt hradx, Real.sq_sqrt hrady]
    let f : ℝ := k / (k + 1)
    have hfactor0 : 0 ≤ 1 - f ^ 2 := by
      dsimp [f]
      have hp : 0 ≤ (1 - k / (k + 1)) * (1 + k / (k + 1)) :=
        mul_nonneg (sub_nonneg.mpr hf1) (by positivity)
      nlinarith
    have hfactor_eq : 1 - f ^ 2 = (2 * k + 1) / (k + 1) ^ 2 := by
      dsimp [f]
      field_simp [ne_of_gt (by linarith : 0 < k + 1)]
      <;> ring
    have hfactor_le : 1 - f ^ 2 ≤ 2 / (k + 1) := by
      rw [hfactor_eq]
      apply (div_le_div_iff₀ (by positivity : 0 < (k + 1) ^ 2) (by linarith : 0 < k + 1)).2
      nlinarith
    have hnum : x ^ 2 - y ^ 2 ≤ 2 / k := by
      have hdecomp : x ^ 2 - y ^ 2 = x ^ 2 * (1 - f ^ 2) := by
        rw [hyrel]
        dsimp [f]
        ring
      have hbound : x ^ 2 * (1 - f ^ 2) ≤ 2 / (k + 1) := by
        calc
          x ^ 2 * (1 - f ^ 2) ≤ 1 * (1 - f ^ 2) :=
            mul_le_mul_of_nonneg_right (by nlinarith) hfactor0
          _ = 1 - f ^ 2 := one_mul _
          _ ≤ 2 / (k + 1) := hfactor_le
      have hstep : 2 / (k + 1) ≤ 2 / k := by
        apply (div_le_div_iff₀ (by linarith : 0 < k + 1) hk).2
        nlinarith
      rw [hdecomp]
      exact le_trans hbound hstep
    have hsum : 2 * s₀ ≤ Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - x ^ 2) := by
      linarith
    have hmainprod : d * (2 * s₀) ≤ 2 / k := by
      calc
        d * (2 * s₀) ≤ d * (Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - x ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hd0
        _ = x ^ 2 - y ^ 2 := hdprod
        _ ≤ 2 / k := hnum
    have hcancel : (2 / k) * k = 2 := by
      field_simp [ne_of_gt hk]
    have hprodtarget : d * s₀ * k ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right hmainprod (le_of_lt hk)
      rw [hcancel] at hmul
      nlinarith only [hmul]
    have hfinal : d ≤ (1 / s₀) / k := by
      rw [div_div]
      apply (le_div_iff₀ (mul_pos hs₀ hk)).2
      nlinarith only [hprodtarget]
    rw [hq0, hq1]
    rw [abs_of_nonneg hd0]
    change d ≤ (1 / s₀) / k
    exact hfinal


end SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.QGap
