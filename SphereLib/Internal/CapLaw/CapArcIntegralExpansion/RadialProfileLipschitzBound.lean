import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs
import SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalLegendreDifferentialEquation
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs

/-! leaf CAPSQ_cs_rho_lipschitz of blueprint CAPSQ -/

namespace SphereLib.Internal.CapLaw.CapArcIntegralExpansion.RadialProfileLipschitzBound

lemma csRho_sq_le_max {c d z : ℝ} (hz : z ∈ Set.Icc c d) :
    z ^ 2 ≤ max (c ^ 2) (d ^ 2) := by
  rcases hz with ⟨hcz, hzd⟩
  by_cases hz0 : z ≤ 0
  · have hc0 : c ≤ 0 := le_trans hcz hz0
    have habs : |z| ≤ |c| := by
      rw [abs_of_nonpos hz0, abs_of_nonpos hc0]
      linarith [hcz]
    have hsq : z ^ 2 ≤ c ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg z) (abs_nonneg c)).2 habs
      simpa only [sq_abs] using h
    exact hsq.trans (le_max_left _ _)
  · have hz0' : 0 ≤ z := le_of_not_ge hz0
    have hd0 : 0 ≤ d := le_trans hz0' hzd
    have hsq : z ^ 2 ≤ d ^ 2 := (sq_le_sq₀ hz0' hd0).2 hzd
    exact hsq.trans (le_max_right _ _)

lemma csRho_deriv_bound {c d z : ℝ} (hc : -1 < c) (hd : d < 1)
    (hcd : c ≤ d) (hz : z ∈ Set.Icc c d) :
    ‖deriv SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z‖ ≤
      1 / Real.sqrt (1 - max (c ^ 2) (d ^ 2)) := by
  rcases hz with ⟨hcz, hzd⟩
  have hzI : z ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hc hcz, lt_of_le_of_lt hzd hd⟩
  have hcUpper : c < 1 := lt_of_le_of_lt hcd hd
  have hdLower : -1 < d := lt_of_lt_of_le hc hcd
  have hM : max (c ^ 2) (d ^ 2) < 1 := by
    apply max_lt
    · exact (sq_lt_one_iff_abs_lt_one c).2 (abs_lt.mpr ⟨hc, hcUpper⟩)
    · exact (sq_lt_one_iff_abs_lt_one d).2 (abs_lt.mpr ⟨hdLower, hd⟩)
  have hrad : 0 < 1 - max (c ^ 2) (d ^ 2) := by linarith
  have hroot : 0 < Real.sqrt (1 - max (c ^ 2) (d ^ 2)) := Real.sqrt_pos.2 hrad
  have hzSq : z ^ 2 ≤ max (c ^ 2) (d ^ 2) := csRho_sq_le_max ⟨hcz, hzd⟩
  have hrz : 0 < SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z := by
    unfold SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho
    apply Real.sqrt_pos.2
    have habs : |z| < 1 := abs_lt.mpr (Set.mem_Ioo.mp hzI)
    exact sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).2 habs)
  have hrootz : Real.sqrt (1 - max (c ^ 2) (d ^ 2)) ≤
      SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z := by
    change Real.sqrt (1 - max (c ^ 2) (d ^ 2)) ≤ Real.sqrt (1 - z ^ 2)
    exact Real.sqrt_le_sqrt (by linarith [hzSq])
  have hdz := SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalLegendreDifferentialEquation.t2Rho_hasDeriv z hzI
  rw [hdz.deriv, Real.norm_eq_abs]
  have haz : |z| ≤ 1 := abs_le.mpr ⟨by linarith [Set.mem_Ioo.mp hzI], by linarith [Set.mem_Ioo.mp hzI]⟩
  have hstep1 : abs (-z / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z) ≤
      1 / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z := by
    rw [abs_div, abs_neg, abs_of_pos hrz]
    exact div_le_div_of_nonneg_right haz (le_of_lt hrz)
  have hstep2 : 1 / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z ≤
      1 / Real.sqrt (1 - max (c ^ 2) (d ^ 2)) := by
    rw [div_le_div_iff₀ hrz hroot]
    nlinarith [hrootz]
  exact hstep1.trans hstep2

theorem main : SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs.csRhoLip := by
  intro c d hc hd
  let L : ℝ := if c ≤ d then 1 / Real.sqrt (1 - max (c ^ 2) (d ^ 2)) else 0
  have hL : 0 ≤ L := by
    dsimp [L]
    split_ifs with hcd
    · have hcUpper : c < 1 := lt_of_le_of_lt hcd hd
      have hdLower : -1 < d := lt_of_lt_of_le hc hcd
      have hM : max (c ^ 2) (d ^ 2) < 1 := by
        apply max_lt
        · exact (sq_lt_one_iff_abs_lt_one c).2 (abs_lt.mpr ⟨hc, hcUpper⟩)
        · exact (sq_lt_one_iff_abs_lt_one d).2 (abs_lt.mpr ⟨hdLower, hd⟩)
      positivity
    · exact le_rfl
  refine ⟨L, hL, ?_⟩
  intro x hx y hy
  have hcd : c ≤ d := by
    rcases hx with ⟨hcx, hxd⟩
    exact le_trans hcx hxd
  have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.Icc c d) (f := SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho)
    (C := 1 / Real.sqrt (1 - max (c ^ 2) (d ^ 2)))
    (fun z hz =>
      (SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalLegendreDifferentialEquation.t2Rho_hasDeriv z
        ⟨lt_of_lt_of_le hc hz.1, lt_of_le_of_lt hz.2 hd⟩).differentiableAt)
    (fun z hz => csRho_deriv_bound hc hd hcd hz)
    (convex_Icc c d) hx hy
  simpa [L, hcd, Real.norm_eq_abs, abs_sub_comm] using hdiff


end SphereLib.Internal.CapLaw.CapArcIntegralExpansion.RadialProfileLipschitzBound
