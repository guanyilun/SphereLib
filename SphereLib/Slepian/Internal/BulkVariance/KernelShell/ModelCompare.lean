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
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! The proof of `BulkVariance.KernelShell.ModelCompare`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelShell.ModelCompare

theorem main : SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksModelCompare := by
  intro B hB
  refine ⟨B ^ 3, by positivity, ?_⟩
  intro q t s hts hlen hbound hlip
  have hx : 0 < s - t := sub_pos.mpr hts
  have htc : t ∈ Set.Icc t s := ⟨le_rfl, hts.le⟩
  have hsc : s ∈ Set.Icc t s := ⟨hts.le, le_rfl⟩
  have hqcont : ContinuousOn q (Set.Icc t s) := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    refine ⟨ε / B, div_pos hε hB, ?_⟩
    intro w hw hdist
    have hdq : dist (q w) (q z) ≤ B * dist w z := by
      simpa only [Real.dist_eq] using hlip w hw z hz
    calc
      dist (q w) (q z) ≤ B * dist w z := hdq
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hdist hB
      _ = ε := by field_simp
  have hqint : IntervalIntegrable q MeasureTheory.volume t s :=
    ContinuousOn.intervalIntegrable_of_Icc hts.le hqcont
  have hqtl : 0 < q t := lt_of_lt_of_le (by positivity : 0 < (1 / B : ℝ)) (hbound t htc).1
  have hqsl : 0 < q s := lt_of_lt_of_le (by positivity : 0 < (1 / B : ℝ)) (hbound s hsc).1
  have hBge : 1 ≤ B := by
    have hh := (hbound t htc).1.trans (hbound t htc).2
    have hh' : (1 : ℝ) ≤ B ^ 2 := by
      have hh'' := (div_le_iff₀ hB).1 hh
      nlinarith
    nlinarith
  let Z : ℝ := ∫ z in t..s, q z
  have hZlower : (s - t) / B ≤ Z := by
    have hm := intervalIntegral.integral_mono_on (a := t) (b := s) (μ := MeasureTheory.volume)
      hts.le intervalIntegrable_const hqint
      (fun z hz => (hbound z hz).1)
    have hconst : (∫ z in t..s, (fun _ : ℝ => (1 / B : ℝ)) z) = (s - t) / B := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      <;> field_simp
    calc
      (s - t) / B = ∫ z in t..s, (fun _ : ℝ => (1 / B : ℝ)) z := hconst.symm
      _ ≤ ∫ z in t..s, q z := hm
  have hZpos : 0 < Z := lt_of_lt_of_le (div_pos hx hB) hZlower
  have hdiffcont : ContinuousOn (fun z : ℝ => q z - q s) (Set.Icc t s) :=
    hqcont.sub continuousOn_const
  have hdiffint : IntervalIntegrable (fun z : ℝ => q z - q s) MeasureTheory.volume t s :=
    ContinuousOn.intervalIntegrable_of_Icc hts.le hdiffcont
  have hresid_eq : (∫ z in t..s, (q z - q s)) = Z - q s * (s - t) := by
    rw [intervalIntegral.integral_sub hqint intervalIntegrable_const]
    simp [Z, intervalIntegral.integral_const, smul_eq_mul]
    <;> ring
  have hresid : |Z - q s * (s - t)| ≤ B * (s - t) ^ 2 := by
    have hsmall : ∀ z ∈ Set.uIoc t s, ‖q z - q s‖ ≤ B * (s - t) := by
      intro z hz
      have hzIoc : z ∈ Set.Ioc t s := by simpa [Set.uIoc_of_le hts.le] using hz
      have hz' : z ∈ Set.Icc t s := ⟨le_of_lt hzIoc.1, hzIoc.2⟩
      have hdist : |z - s| ≤ s - t := by
        rw [abs_le]
        constructor <;> linarith [hz'.1, hz'.2]
      have hqdiff := hlip z hz' s hsc
      calc
        ‖q z - q s‖ = |q z - q s| := Real.norm_eq_abs _
        _ ≤ B * |z - s| := hqdiff
        _ ≤ B * (s - t) := mul_le_mul_of_nonneg_left hdist hB.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s) hsmall
    calc
      |Z - q s * (s - t)| = ‖∫ z in t..s, (q z - q s)‖ := by
        rw [Real.norm_eq_abs, hresid_eq]
      _ ≤ (B * (s - t)) * |s - t| := hnorm
      _ = B * (s - t) ^ 2 := by rw [abs_of_pos hx]; ring
  have hquot : q t / q s ≤ B ^ 2 := by
    apply (div_le_iff₀ hqsl).2
    calc
      q t ≤ B := (hbound t htc).2
      _ ≤ B ^ 2 * q s := by
        have hBqs : 1 ≤ B * q s := by
          calc
            1 = B * (1 / B) := by field_simp
            _ ≤ B * q s := mul_le_mul_of_nonneg_left (hbound s hsc).1 hB.le
        calc
          B = B * 1 := by ring
          _ ≤ B * (B * q s) := mul_le_mul_of_nonneg_left hBqs hB.le
          _ = B ^ 2 * q s := by ring
  let A : ℝ := Real.sqrt (q t / q s)
  have hAnonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hAle : A ≤ B := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hB.le, hquot⟩
  have hroot : Real.sqrt (q t * q s) = A * q s := by
    have hh := SphereLib.Wigner.Internal.Match.wgen_sqrt_mul (q t) (q s) 1 (le_of_lt hqtl) hqsl
    simpa [A] using hh.symm
  have hiden : Real.sqrt (q t / q s) / (s - t) - Real.sqrt (q t * q s) / Z =
      A * (Z - q s * (s - t)) / ((s - t) * Z) := by
    rw [hroot]
    dsimp [A]
    field_simp [ne_of_gt hx, ne_of_gt hZpos]
    <;> ring
  have hden : 0 < (s - t) * Z := mul_pos hx hZpos
  have hdenlower : (s - t) ^ 2 / B ≤ (s - t) * Z := by
    calc
      (s - t) ^ 2 / B = (s - t) * ((s - t) / B) := by field_simp
      _ ≤ (s - t) * Z := mul_le_mul_of_nonneg_left hZlower hx.le
  have hnum : A * |Z - q s * (s - t)| ≤ B ^ 2 * (s - t) ^ 2 := by
    calc
      A * |Z - q s * (s - t)| ≤ B * (B * (s - t) ^ 2) :=
        mul_le_mul hAle hresid (abs_nonneg _) hB.le
      _ = B ^ 2 * (s - t) ^ 2 := by ring
  have hscaled : B ^ 2 * (s - t) ^ 2 ≤ B ^ 3 * ((s - t) * Z) := by
    calc
      B ^ 2 * (s - t) ^ 2 = B ^ 3 * ((s - t) ^ 2 / B) := by field_simp
      _ ≤ B ^ 3 * ((s - t) * Z) := mul_le_mul_of_nonneg_left hdenlower (by positivity)
  calc
    |Real.sqrt (q t / q s) / (s - t) - Real.sqrt (q t * q s) / Z| =
        (A * |Z - q s * (s - t)|) / ((s - t) * Z) := by
          rw [hiden, abs_div, abs_mul, abs_of_nonneg hAnonneg, abs_of_pos hden]
    _ ≤ (B ^ 2 * (s - t) ^ 2) / ((s - t) * Z) :=
        div_le_div_of_nonneg_right hnum hden.le
    _ ≤ B ^ 3 := (div_le_iff₀ hden).2 hscaled


end SphereLib.Slepian.Internal.BulkVariance.KernelShell.ModelCompare
