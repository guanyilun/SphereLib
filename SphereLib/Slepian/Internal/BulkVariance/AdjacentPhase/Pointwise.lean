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

/-! The proof of `BulkVariance.AdjacentPhase.Pointwise`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Pointwise

theorem main : SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs.apPointwise := by
  intro ρ hρ0 hρ1
  let a : ℝ := Real.sqrt (1 - ρ ^ 2)
  have ha : 0 < a := by
    dsimp [a]
    apply Real.sqrt_pos.2
    nlinarith
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
  have hρgap : 0 < 1 - ρ ^ 2 := by nlinarith
  refine ⟨1 / (2 * a ^ 3), by positivity, ?_⟩
  intro k ν hk hν0 hνρ
  let x : ℝ := Real.sqrt ((k + 1) ^ 2 - ν ^ 2)
  let y : ℝ := Real.sqrt (k ^ 2 - ν ^ 2)
  let d : ℝ := (k + 1) ^ 2 - k ^ 2
  have hd : d = 2 * k + 1 := by dsimp [d]; ring
  have hk0 : 0 < k := by linarith
  have hνsq : ν ^ 2 ≤ ρ ^ 2 * k ^ 2 := by
    nlinarith [sq_nonneg (ρ * k - ν)]
  have hρk : ρ ^ 2 * k ^ 2 ≤ k ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hρsq (sq_nonneg k)
  have hyrad : 0 ≤ k ^ 2 - ν ^ 2 := by linarith
  have hradx : 0 ≤ (k + 1) ^ 2 - ν ^ 2 := by nlinarith
  have hy_nonneg : 0 ≤ y := by dsimp [y]; positivity
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hy_sq : y ^ 2 = k ^ 2 - ν ^ 2 := by
    dsimp [y]
    rw [Real.sq_sqrt hyrad]
  have hx_sq : x ^ 2 = (k + 1) ^ 2 - ν ^ 2 := by
    dsimp [x]
    rw [Real.sq_sqrt hradx]
  have hYlo : a * k ≤ y := by
    apply (Real.le_sqrt (show 0 ≤ a * k by positivity) hyrad).2
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt hρgap.le]
    nlinarith [hνsq, hρk]
  have hνsqPlus : ν ^ 2 ≤ ρ ^ 2 * (k + 1) ^ 2 := by
    apply le_trans hνsq
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ρ)
    nlinarith
  have hXlo : a * (k + 1) ≤ x := by
    apply (Real.le_sqrt (show 0 ≤ a * (k + 1) by positivity) hradx).2
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt hρgap.le]
    nlinarith [hνsqPlus]
  have hypos : 0 < y := lt_of_lt_of_le (mul_pos ha hk0) hYlo
  have hxpos : 0 < x := lt_of_lt_of_le (mul_pos ha (by linarith)) hXlo
  have hsumPos : 0 < x + y := by linarith
  let u : ℝ := k * x + (k + 1) * y
  have huPos : 0 < u := by dsimp [u]; positivity
  have hxy : (x - y) * (x + y) = d := by
    calc
      (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
      _ = ((k + 1) ^ 2 - ν ^ 2) - (k ^ 2 - ν ^ 2) := by rw [hx_sq, hy_sq]
      _ = d := by dsimp [d]; ring
  have hdiff : x - y = d / (x + y) := by
    calc
      x - y = ((x - y) * (x + y)) / (x + y) := by field_simp [ne_of_gt hsumPos]
      _ = d / (x + y) := by rw [hxy]
  have hfrac : x - y - k / y = ((k + 1) * y - k * x) / (y * (x + y)) := by
    rw [hdiff, hd]
    field_simp [ne_of_gt hypos, ne_of_gt hsumPos]
    <;> ring
  have hnum : (k + 1) * y - k * x = -(ν ^ 2 * d) / u := by
    dsimp [u]
    field_simp [ne_of_gt huPos]
    calc
      ((k + 1) * y - k * x) * (k * x + (k + 1) * y) = (k + 1) ^ 2 * y ^ 2 - k ^ 2 * x ^ 2 := by ring
      _ = (k + 1) ^ 2 * ((k ^ 2 - ν ^ 2)) - k ^ 2 * ((k + 1) ^ 2 - ν ^ 2) := by rw [hy_sq, hx_sq]
      _ = -(ν ^ 2 * d) := by dsimp [d]; ring
  have hE : x - y - k / y = -(ν ^ 2 * d) / (u * y * (x + y)) := by
    rw [hfrac, hnum]
    field_simp [ne_of_gt huPos, ne_of_gt hypos, ne_of_gt hsumPos]
    <;> ring
  have hdenPos : 0 < u * y * (x + y) := by positivity
  have hdNonneg : 0 ≤ d := by rw [hd]; nlinarith [hk0]
  have habs : |x - y - k / y| = ν ^ 2 * d / (u * y * (x + y)) := by
    rw [hE]
    rw [abs_div]
    rw [abs_neg]
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg ν) hdNonneg)]
    rw [abs_of_pos hdenPos]
  have huLower : 2 * a * k * (k + 1) ≤ u := by
    have hxmul : k * (a * (k + 1)) ≤ k * x :=
      mul_le_mul_of_nonneg_left hXlo (le_of_lt hk0)
    have hymul : (k + 1) * (a * k) ≤ (k + 1) * y :=
      mul_le_mul_of_nonneg_left hYlo (by linarith)
    dsimp [u]
    nlinarith [hxmul, hymul]
  have hwLower : a * (2 * k + 1) ≤ x + y := by
    nlinarith [hXlo, hYlo]
  have hdenLower : 2 * a ^ 3 * k ^ 2 * (k + 1) * (2 * k + 1) ≤ u * y * (x + y) := by
    have hAKpos : 0 < a * k := mul_pos ha hk0
    have hKplus : 0 < 2 * k + 1 := by
      have htwo : 0 < (2 : ℝ) * k := mul_pos (by norm_num) hk0
      have hone : 0 < (1 : ℝ) := by norm_num
      linarith
    have hWpos : 0 < a * (2 * k + 1) := mul_pos ha hKplus
    have hUYpos : 0 < u * y := mul_pos huPos hypos
    have hxyLower : (2 * a * k * (k + 1)) * (a * k) ≤ u * y :=
      mul_le_mul huLower hYlo (le_of_lt hAKpos) (le_of_lt huPos)
    have hdenLower' : ((2 * a * k * (k + 1)) * (a * k)) * (a * (2 * k + 1)) ≤ (u * y) * (x + y) :=
      mul_le_mul hxyLower hwLower (le_of_lt hWpos) (le_of_lt hUYpos)
    calc
      2 * a ^ 3 * k ^ 2 * (k + 1) * (2 * k + 1) = ((2 * a * k * (k + 1)) * (a * k)) * (a * (2 * k + 1)) := by ring
      _ ≤ (u * y) * (x + y) := hdenLower'
  have hνsqLe : ν ^ 2 ≤ k ^ 2 := le_trans hνsq hρk
  have hCross : ν ^ 2 * d * k ≤ (1 / (2 * a ^ 3)) * (u * y * (x + y)) := by
    rw [hd]
    calc
      ν ^ 2 * (2 * k + 1) * k = ν ^ 2 * ((2 * k + 1) * k) := by ring
      _ ≤ k ^ 2 * ((2 * k + 1) * k) := mul_le_mul_of_nonneg_right hνsqLe (by positivity)
      _ = k ^ 2 * (2 * k + 1) * k := by ring
      _ ≤ k ^ 2 * (2 * k + 1) * (k + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = k ^ 2 * (k + 1) * (2 * k + 1) := by ring
      _ = (1 / (2 * a ^ 3)) * (2 * a ^ 3 * k ^ 2 * (k + 1) * (2 * k + 1)) := by
        field_simp [ne_of_gt (by positivity : 0 < 2 * a ^ 3)]
        <;> ring
      _ ≤ (1 / (2 * a ^ 3)) * (u * y * (x + y)) :=
        mul_le_mul_of_nonneg_left hdenLower (by positivity)
  have hbound : ν ^ 2 * d / (u * y * (x + y)) ≤ (1 / (2 * a ^ 3)) / k :=
    (div_le_div_iff₀ hdenPos hk0).2 hCross
  change |x - y - k / y| ≤ (1 / (2 * a ^ 3)) / k
  calc
    |x - y - k / y| = ν ^ 2 * d / (u * y * (x + y)) := habs
    _ ≤ (1 / (2 * a ^ 3)) / k := hbound


end SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Pointwise
