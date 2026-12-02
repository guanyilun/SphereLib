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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs

/-! The proof of `BulkVariance.CollarRegularity.Assemble`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Assemble

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crRatio →
    SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crDerivs →
    SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crBounds →
    SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crSmooth →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d →
      ∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3regBulk Θ δ d B := by
  intro hRatio hDerivs hBounds hSmooth Θ δ d hΘ hΘpi hδ hδ1 hgood
  let s₀ : ℝ := (1 - δ / 2) * Real.sin Θ
  let ρ : ℝ := (1 - δ) / (1 - δ / 2)
  have hden : 0 < 1 - δ / 2 := by linarith
  have hnum : 0 < 1 - δ := by linarith
  have hsΘ : 0 < Real.sin Θ :=
    Real.sin_pos_of_pos_of_lt_pi hΘ (by linarith [hΘpi, Real.pi_pos])
  have hs₀ : 0 < s₀ := by
    dsimp [s₀]
    exact mul_pos (by linarith) hsΘ
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    exact div_nonneg (le_of_lt hnum) (le_of_lt hden)
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    apply (div_lt_one hden).2
    linarith
  obtain ⟨B, hBpos, hB⟩ := hBounds s₀ ρ hs₀ hρ0 hρ1
  refine ⟨B, hBpos, ?_⟩
  intro L m l hbulk hend t ht
  have hratio := hRatio Θ δ d L m l t hΘ hΘpi hδ hδ1 hgood hbulk hend ht
  rcases hratio with ⟨hsbound, hc0, hc1, hratio⟩
  have hsin : 0 < Real.sin t := lt_of_lt_of_le hs₀ hsbound
  let c : ℝ := (m : ℝ) / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l
  have hrad : (c / Real.sin t) ^ 2 < 1 := by
    have hx0 : 0 ≤ c / Real.sin t := div_nonneg hc0 (le_of_lt hsin)
    have hxlt : c / Real.sin t < 1 := lt_of_le_of_lt hratio hρ1
    have hprod : 0 ≤ (c / Real.sin t) * (1 - c / Real.sin t) :=
      mul_nonneg hx0 (sub_nonneg.mpr (le_of_lt hxlt))
    nlinarith
  have hq : SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m =
      SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c := by
    funext z
    change Real.sqrt (1 - ((m : ℝ) /
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * Real.sin z)) ^ 2) =
      Real.sqrt (1 - (c / Real.sin z) ^ 2)
    congr 2
    dsimp [c]
    rw [← div_div]
  have hderivs := hDerivs c t hsin hrad
  have hD1 : deriv (SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c) t =
      SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t := hderivs.1.deriv
  have hct : ContinuousAt (fun z : ℝ => c / Real.sin z) t :=
    continuousAt_const.div Real.continuous_sin.continuousAt (ne_of_gt hsin)
  have hcont_ratio : ContinuousAt (fun z : ℝ => (c / Real.sin z) ^ 2) t := hct.pow 2
  have hev_sin : ∀ᶠ z : ℝ in nhds t, 0 < Real.sin z :=
    Real.continuous_sin.continuousAt.eventually (isOpen_Ioi.mem_nhds hsin)
  have hev_ratio : ∀ᶠ z : ℝ in nhds t, (c / Real.sin z) ^ 2 < 1 :=
    hcont_ratio.eventually (isOpen_Iio.mem_nhds hrad)
  have hev : (fun z : ℝ => deriv (SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c) z) =ᶠ[nhds t]
      (fun z : ℝ => SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c z) := by
    filter_upwards [hev_sin, hev_ratio] with z hzsin hzratio
    exact (hDerivs c z hzsin hzratio).1.deriv
  have hD2 : deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c)) t =
      SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ2 c t :=
    (hderivs.2.congr_of_eventuallyEq hev).deriv
  rcases hB c t hc0 hc1 hsbound hratio with ⟨hbqlo, hbqhi, hbq1, hbq2, hbr⟩
  change ContDiffAt ℝ 2 (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t ∧
    1 / B ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t ∧
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t ≤ B ∧
    |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t| ≤ B ∧
    |deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)) t| ≤ B ∧
    |SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t| ≤ B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq]
    exact hSmooth c t hsin hrad
  · rw [hq]
    exact hbqlo
  · rw [hq]
    exact hbqhi
  · rw [hq, hD1]
    exact hbq1
  · rw [hq, hD2]
    exact hbq2
  · exact hbr


end SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Assemble
