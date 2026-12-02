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

/-! The proof of `BulkVariance.AdjacentPhase.Coeff`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Coeff

lemma H3AP_aux_sqrt_diff_bound {x y k c : ℝ} (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 < y)
    (hxy : |x ^ 2 - y ^ 2| ≤ 1 / (4 * k))
    (hcy : 1 / 4 ≤ c * y) : |x - y| ≤ c / k := by
  have hsum : 0 < x + y := add_pos_of_nonneg_of_pos hx hy
  have hid : |x - y| * (x + y) = |x ^ 2 - y ^ 2| := by
    calc
      |x - y| * (x + y) = |(x - y) * (x + y)| := by
        rw [abs_mul, abs_of_pos hsum]
      _ = |x ^ 2 - y ^ 2| := by congr 1 <;> ring
  have hmul : |x - y| * y ≤ 1 / (4 * k) := by
    calc
      |x - y| * y ≤ |x - y| * (x + y) :=
        mul_le_mul_of_nonneg_left (by linarith [hx] : y ≤ x + y) (abs_nonneg _)
      _ = |x ^ 2 - y ^ 2| := hid
      _ ≤ 1 / (4 * k) := hxy
  have hscale : 1 / (4 * k) ≤ (c / k) * y := by
    field_simp [ne_of_gt hk]
    nlinarith [hcy]
  exact le_of_mul_le_mul_right (hmul.trans hscale) hy

theorem main : SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs.apCoeff := by
  intro ρ hρ hρlt
  have hρsq : 0 < 1 - ρ ^ 2 := by
    have hp : 0 < (1 - ρ) * (1 + ρ) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [hp]
  let C : ℝ := 1 / (2 * Real.sqrt (1 - ρ ^ 2))
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos one_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hρsq))
  refine ⟨C, hC, ?_⟩
  intro L m hm
  let k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L
  let μ : ℝ := (m : ℝ)
  let y : ℝ := Real.sqrt (1 - (μ / k) ^ 2) / 2
  have hk : 0 < k := by
    dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    positivity
  have hμ0 : 0 ≤ μ := by
    dsimp [μ]
    exact Nat.cast_nonneg m
  have hμk : μ / k ≤ ρ := by
    apply (div_le_iff₀ hk).2
    simpa [μ, k] using hm
  have hq0 : 0 ≤ μ / k := div_nonneg hμ0 (le_of_lt hk)
  have hqLt : μ / k < 1 := lt_of_le_of_lt hμk hρlt
  have hμltk : μ < k := by
    simpa using (div_lt_iff₀ hk).1 hqLt
  have hB : 0 < 1 - (μ / k) ^ 2 := by
    have hp : 0 < (1 - μ / k) * (1 + μ / k) :=
      mul_pos (sub_pos.mpr hqLt) (by linarith)
    nlinarith [hp]
  have hμltL1 : μ < (L : ℝ) + 1 := by
    have hkEq : k + 1 / 2 = (L : ℝ) + 1 := by
      dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
      ring
    rw [← hkEq]
    linarith
  have hnum : 0 < ((L : ℝ) + 1) ^ 2 - μ ^ 2 := by
    have hp := mul_pos (sub_pos.mpr hμltL1) (by positivity : 0 < (L : ℝ) + 1 + μ)
    nlinarith [hp]
  have hnumOrig : 0 < ((L : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2 := by
    simpa [μ] using hnum
  have hrad : 0 ≤ (((L : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) /
      ((2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 3)) := by
    positivity
  have hxsq : (SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m) ^ 2 =
      (((L : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) /
        ((2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 3)) := by
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3a]
    exact Real.sq_sqrt hrad
  have hAform : (SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m) ^ 2 =
      ((k + 1 / 2) ^ 2 - μ ^ 2) / (4 * k * (k + 1)) := by
    calc
      _ = (((L : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) /
          ((2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 3)) := hxsq
      _ = ((k + 1 / 2) ^ 2 - μ ^ 2) / (4 * k * (k + 1)) := by
        dsimp [k, μ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
        ring
  have hysq : y ^ 2 = (k ^ 2 - μ ^ 2) / (4 * k ^ 2) := by
    dsimp [y]
    calc
      (Real.sqrt (1 - (μ / k) ^ 2) / 2) ^ 2 =
          (Real.sqrt (1 - (μ / k) ^ 2)) ^ 2 / 2 ^ 2 := by ring
      _ = (1 - (μ / k) ^ 2) / 4 := by
        rw [Real.sq_sqrt (le_of_lt hB)]
        norm_num
      _ = (k ^ 2 - μ ^ 2) / (4 * k ^ 2) := by
        field_simp [ne_of_gt hk]
        <;> ring
  have hdiff :
      ((k + 1 / 2) ^ 2 - μ ^ 2) / (4 * k * (k + 1)) -
          (k ^ 2 - μ ^ 2) / (4 * k ^ 2) =
        (k / 4 + μ ^ 2) / (4 * k ^ 2 * (k + 1)) := by
    field_simp [ne_of_gt hk, ne_of_gt (by linarith : 0 < k + 1)]
    <;> ring
  have hμsq : μ ^ 2 ≤ k ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_lt hμltk)) (by positivity : 0 ≤ k + μ)
    nlinarith [hp]
  have hnumBd : k / 4 + μ ^ 2 ≤ k * (k + 1) := by
    nlinarith [hμsq, le_of_lt hk]
  have hfrac0 : 0 ≤ (k / 4 + μ ^ 2) / (4 * k ^ 2 * (k + 1)) := by
    positivity
  have hfracBd : (k / 4 + μ ^ 2) / (4 * k ^ 2 * (k + 1)) ≤ 1 / (4 * k) := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * k ^ 2 * (k + 1))]
    field_simp [ne_of_gt hk]
    nlinarith [hnumBd]
  have hsqDiff :
      |(SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m) ^ 2 - y ^ 2| =
        (k / 4 + μ ^ 2) / (4 * k ^ 2 * (k + 1)) := by
    rw [hAform, hysq, hdiff, abs_of_nonneg hfrac0]
  have hsqBd :
      |(SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m) ^ 2 - y ^ 2| ≤ 1 / (4 * k) := by
    rw [hsqDiff]
    exact hfracBd
  have hx0 : 0 ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m := Real.sqrt_nonneg _
  have hypos : 0 < y := by
    dsimp [y]
    exact div_pos (Real.sqrt_pos.2 hB) (by norm_num)
  have hqSq : (μ / k) ^ 2 ≤ ρ ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hμk) (add_nonneg hq0 hρ)
    nlinarith [hp]
  have hbaseCmp : 1 - ρ ^ 2 ≤ 1 - (μ / k) ^ 2 := by
    nlinarith [hqSq]
  have hyLower : Real.sqrt (1 - ρ ^ 2) / 2 ≤ y := by
    dsimp [y]
    have hs := Real.sqrt_le_sqrt hbaseCmp
    nlinarith [hs]
  have hCy : 1 / 4 ≤ C * y := by
    have hspos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.2 hρsq
    calc
      1 / 4 = C * (Real.sqrt (1 - ρ ^ 2) / 2) := by
        dsimp [C]
        field_simp [ne_of_gt hspos]
        <;> ring
      _ ≤ C * y := mul_le_mul_of_nonneg_left hyLower (le_of_lt hC)
  have hfinal := H3AP_aux_sqrt_diff_bound hk hx0 hypos hsqBd hCy
  change |SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m - y| ≤ C / k
  exact hfinal


end SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Coeff
