import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs

/-! leaf H3CR_cr_assemble of blueprint H3CR -/

namespace SphereLib.Internal.CapLaw.BulkRegularityRatioBound.BulkRegularityConclusion

theorem main :
    SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crRatio →
    SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crDerivs →
    SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crBounds →
    SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crSmooth →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
      SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3good Θ δ d →
      ∃ B > 0, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3regBulk Θ δ d B := by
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
  let c : ℝ := (m : ℝ) / SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l
  have hrad : (c / Real.sin t) ^ 2 < 1 := by
    have hx0 : 0 ≤ c / Real.sin t := div_nonneg hc0 (le_of_lt hsin)
    have hxlt : c / Real.sin t < 1 := lt_of_le_of_lt hratio hρ1
    have hprod : 0 ≤ (c / Real.sin t) * (1 - c / Real.sin t) :=
      mul_nonneg hx0 (sub_nonneg.mpr (le_of_lt hxlt))
    nlinarith
  have hq : SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q l m =
      SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c := by
    funext z
    change Real.sqrt (1 - ((m : ℝ) /
      (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l * Real.sin z)) ^ 2) =
      Real.sqrt (1 - (c / Real.sin z) ^ 2)
    congr 2
    dsimp [c]
    rw [← div_div]
  have hderivs := hDerivs c t hsin hrad
  have hD1 : deriv (SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c) t =
      SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ1 c t := hderivs.1.deriv
  have hct : ContinuousAt (fun z : ℝ => c / Real.sin z) t :=
    continuousAt_const.div Real.continuous_sin.continuousAt (ne_of_gt hsin)
  have hcont_ratio : ContinuousAt (fun z : ℝ => (c / Real.sin z) ^ 2) t := hct.pow 2
  have hev_sin : ∀ᶠ z : ℝ in nhds t, 0 < Real.sin z :=
    Real.continuous_sin.continuousAt.eventually (isOpen_Ioi.mem_nhds hsin)
  have hev_ratio : ∀ᶠ z : ℝ in nhds t, (c / Real.sin z) ^ 2 < 1 :=
    hcont_ratio.eventually (isOpen_Iio.mem_nhds hrad)
  have hev : (fun z : ℝ => deriv (SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c) z) =ᶠ[nhds t]
      (fun z : ℝ => SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ1 c z) := by
    filter_upwards [hev_sin, hev_ratio] with z hzsin hzratio
    exact (hDerivs c z hzsin hzratio).1.deriv
  have hD2 : deriv (deriv (SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c)) t =
      SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ2 c t :=
    (hderivs.2.congr_of_eventuallyEq hev).deriv
  rcases hB c t hc0 hc1 hsbound hratio with ⟨hbqlo, hbqhi, hbq1, hbq2, hbr⟩
  change ContDiffAt ℝ 2 (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q l m) t ∧
    1 / B ≤ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q l m t ∧
    SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q l m t ≤ B ∧
    |deriv (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q l m) t| ≤ B ∧
    |deriv (deriv (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q l m)) t| ≤ B ∧
    |SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3r t| ≤ B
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


end SphereLib.Internal.CapLaw.BulkRegularityRatioBound.BulkRegularityConclusion
