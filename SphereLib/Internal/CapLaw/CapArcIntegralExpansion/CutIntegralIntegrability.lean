import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs

/-! leaf CAPSQ_cs_cut_integrable of blueprint CAPSQ -/

namespace SphereLib.Internal.CapLaw.CapArcIntegralExpansion.CutIntegralIntegrability

theorem main : SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs.csCutIntegrable := by
  intro c y phi a b
  have hdot : Continuous (fun x : ℝ => t2Dot x y phi) := by
    unfold t2Dot t2Rho
    fun_prop
  have hmeas : Measurable (fun x : ℝ => t2Cut c (t2Dot x y phi)) := by
    dsimp [t2Cut]
    exact Measurable.ite (measurableSet_lt hdot.measurable measurable_const)
      measurable_const measurable_const
  have hsm : MeasureTheory.StronglyMeasurable
      (fun x : ℝ => t2Cut c (t2Dot x y phi)) := hmeas.stronglyMeasurable
  have hbound : ∀ x : ℝ,
      ‖t2Cut c (t2Dot x y phi)‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs]
    unfold t2Cut
    split_ifs <;> norm_num
  have hInt (u v : ℝ) :
      MeasureTheory.IntegrableOn
        (fun x : ℝ => t2Cut c (t2Dot x y phi)) (Set.Ioc u v) MeasureTheory.volume := by
    apply MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
      (hsm.aestronglyMeasurable.mono_measure MeasureTheory.Measure.restrict_le_self) 1
    filter_upwards [] with x
    exact hbound x
  by_cases hab : a ≤ b
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hInt a b
  · have hba : b ≤ a := le_of_not_ge hab
    have hrev : IntervalIntegrable
        (fun x : ℝ => t2Cut c (t2Dot x y phi)) MeasureTheory.volume b a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hba]
      exact hInt b a
    exact hrev.symm


end SphereLib.Internal.CapLaw.CapArcIntegralExpansion.CutIntegralIntegrability
