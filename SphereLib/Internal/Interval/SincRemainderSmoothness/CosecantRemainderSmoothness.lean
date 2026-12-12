import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.ExponentialSumIntegralDifference.HalfShiftedExponentialSumIdentity

/-! leaf ECGSMOOTH_whole of blueprint ECGSMOOTH -/

namespace SphereLib.Internal.Interval.SincRemainderSmoothness.CosecantRemainderSmoothness

-- ECGSMOOTH_whole: the function t ↦ (t = 0 ? 0 : 1/sin(πt) - 1/(πt)) is C^2 on (-1,1).
-- Route: with y = πt and sinc y = sin y / y,
--   1/sin y - 1/y = (y - sin y)/(y sin y) = (1 - sinc y)/(y sinc y) = y * W y / sinc y,
-- where W y = (1 - sinc y)/y^2 extends analytically to y = 0 (double zero of 1 - sinc),
-- so the whole function equals the smooth t ↦ (π t) * W (π t) / sinc (π t), which vanishes at 0.

lemma sinc_analytic (x : ℝ) : AnalyticAt ℝ Real.sinc x := by
  rw [Real.sinc_eq_dslope]
  exact (Real.analyticAt_sin).dslope 0

lemma sinc_contDiff : ContDiff ℝ ⊤ Real.sinc :=
  contDiff_iff_contDiffAt.2 (fun x => (sinc_analytic x).contDiffAt)

lemma sinc_deriv_zero : deriv Real.sinc 0 = 0 := by
  have hd : DifferentiableAt ℝ Real.sinc 0 :=
    ((sinc_analytic 0).contDiffAt (n := 2)).differentiableAt (by norm_num)
  have h1 : deriv (fun x : ℝ => Real.sinc (-x)) 0 = - deriv Real.sinc 0 := by
    have e : (fun x : ℝ => Real.sinc (-x)) = (Real.sinc ∘ fun x : ℝ => -x) := rfl
    rw [e]
    rw [deriv_comp 0 (by simpa using hd) (by fun_prop)]
    simp [deriv_neg'']
  have h2 : (fun x : ℝ => Real.sinc (-x)) = (fun x : ℝ => Real.sinc x) :=
    funext (fun x => Real.sinc_neg x)
  rw [h2] at h1
  have h3 : deriv (fun x : ℝ => Real.sinc x) 0 = deriv Real.sinc 0 := rfl
  rw [h3] at h1
  linarith

lemma dslope_one_sub_sinc_zero : dslope (fun z : ℝ => 1 - Real.sinc z) 0 0 = 0 := by
  have hd : DifferentiableAt ℝ Real.sinc 0 :=
    ((sinc_analytic 0).contDiffAt (n := 2)).differentiableAt (by norm_num)
  have hA : HasDerivAt (fun z : ℝ => 1 - Real.sinc z) (-(deriv Real.sinc 0)) 0 := by
    simpa using hd.hasDerivAt.const_sub (1:ℝ)
  rw [dslope_same, hA.deriv, sinc_deriv_zero]
  exact neg_zero

noncomputable def ecgW : ℝ → ℝ := dslope (dslope (fun z : ℝ => 1 - Real.sinc z) 0) 0

lemma ecgW_analytic : AnalyticAt ℝ ecgW 0 := by
  change AnalyticAt ℝ (dslope (dslope (fun z : ℝ => 1 - Real.sinc z) 0) 0) 0
  exact ((analyticAt_const.sub (sinc_analytic 0)).dslope 0).dslope 0

lemma ecgW_eq {y : ℝ} (hy : y ≠ 0) : ecgW y = (1 - Real.sinc y) / y ^ 2 := by
  have h1 : y * dslope (fun z : ℝ => 1 - Real.sinc z) 0 y = 1 - Real.sinc y := by
    have h := sub_smul_dslope (fun z : ℝ => 1 - Real.sinc z) 0 y
    simp only [sub_zero, Real.sinc_zero, sub_self, smul_eq_mul] at h
    exact h
  have h2 : y * ecgW y = dslope (fun z : ℝ => 1 - Real.sinc z) 0 y := by
    have h := sub_smul_dslope (dslope (fun z : ℝ => 1 - Real.sinc z) 0) 0 y
    simp only [sub_zero, dslope_one_sub_sinc_zero, smul_eq_mul] at h
    exact h
  have key : y * y * ecgW y = 1 - Real.sinc y := by
    calc y * y * ecgW y = y * (y * ecgW y) := mul_assoc y y (ecgW y)
      _ = y * dslope (fun z : ℝ => 1 - Real.sinc z) 0 y := by rw [h2]
      _ = 1 - Real.sinc y := h1
  rw [eq_div_iff (pow_ne_zero 2 hy), pow_two]
  linarith

lemma ecgW_contDiff : ContDiff ℝ 2 ecgW := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    exact ecgW_analytic.contDiffAt
  · have hform : ContDiffAt ℝ 2 (fun y => (1 - Real.sinc y) / y ^ 2) x := by
      have hnum : ContDiffAt ℝ 2 (fun y : ℝ => 1 - Real.sinc y) x :=
        ((contDiff_const (c := (1:ℝ)) (n := 2)).sub (sinc_contDiff.of_le le_top)).contDiffAt
      have hden : ContDiffAt ℝ 2 (fun y : ℝ => y ^ 2) x :=
        (by fun_prop : ContDiff ℝ 2 (fun y : ℝ => y ^ 2)).contDiffAt
      exact hnum.div hden (by simpa using pow_ne_zero 2 hx)
    have heq : (fun y => ecgW y) =ᶠ[nhds x] (fun y => (1 - Real.sinc y) / y ^ 2) := by
      have hnb : ({0} : Set ℝ)ᶜ ∈ nhds x := compl_singleton_mem_nhds (y := x) (x := 0) hx
      filter_upwards [hnb] with y hy
      exact ecgW_eq (by simpa using hy)
    exact hform.congr_of_eventuallyEq heq

lemma sin_eq_mul_sinc (y : ℝ) : Real.sin y = y * Real.sinc y := by
  by_cases hy : y = 0
  · subst y; simp
  · rw [Real.sinc_of_ne_zero hy]
    field_simp [hy]

lemma sinc_pi_ne_zero (t : ℝ) (ht : t ∈ Set.Ioo (-1) 1) : Real.sinc (Real.pi * t) ≠ 0 := by
  have h1 : |t| < 1 := abs_lt.mpr ⟨ht.1, ht.2⟩
  have h2 : |Real.pi * t| < Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  exact (Real.sinc_pos h2).ne'

lemma ecgG_eq (t : ℝ) (ht : t ∈ Set.Ioo (-1) 1) :
    (if t = 0 then 0 else 1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t))
      = (Real.pi * t) * ecgW (Real.pi * t) / Real.sinc (Real.pi * t) := by
  by_cases ht0 : t = 0
  · subst t; simp
  · rw [ite_eq_right ht0]
    have hy : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht0
    have hsin : Real.sin (Real.pi * t) ≠ 0 :=
      SphereLib.Internal.Interval.ExponentialSumIntegralDifference.HalfShiftedExponentialSumIdentity.ecd_sin_ne_zero t ht0 (abs_lt.mpr ⟨ht.1, ht.2⟩)
    have hsinc : Real.sinc (Real.pi * t) ≠ 0 := sinc_pi_ne_zero t ht
    rw [ecgW_eq hy, sin_eq_mul_sinc (Real.pi * t)]
    field_simp [hy, hsin, hsinc]

lemma ecgG_contDiffOn : ContDiffOn ℝ 2
    (fun t : ℝ => (Real.pi * t) * ecgW (Real.pi * t) / Real.sinc (Real.pi * t))
    (Set.Ioo (-1) 1) := by
  have haff : ContDiff ℝ 2 (fun t : ℝ => Real.pi * t) := by fun_prop
  have hnum : ContDiffOn ℝ 2 (fun t : ℝ => (Real.pi * t) * ecgW (Real.pi * t)) (Set.Ioo (-1) 1) :=
    (haff.mul (ecgW_contDiff.comp haff)).contDiffOn
  have hden : ContDiffOn ℝ 2 (fun t : ℝ => Real.sinc (Real.pi * t)) (Set.Ioo (-1) 1) :=
    ((sinc_contDiff.of_le le_top).comp haff).contDiffOn
  exact ContDiffOn.div hnum hden (fun t ht => sinc_pi_ne_zero t ht)

theorem main : ContDiffOn ℝ 2
    (fun t : ℝ => if t = 0 then 0 else 1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t))
    (Set.Ioo (-1) 1) :=
  ecgG_contDiffOn.congr (fun t ht => ecgG_eq t ht)


end SphereLib.Internal.Interval.SincRemainderSmoothness.CosecantRemainderSmoothness
