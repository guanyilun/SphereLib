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
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! The proof of `TotalVariance.CapSqueeze.CutIntegrable`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.CutIntegrable

theorem main : SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csCutIntegrable := by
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


end SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.CutIntegrable
