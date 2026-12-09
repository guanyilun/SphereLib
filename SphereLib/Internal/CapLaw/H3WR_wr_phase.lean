import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapLaw.T3Defs
import SphereLib.Internal.CapLaw.H3WRDefs
open SphereLib.Internal.CapLaw.T3Defs
open SphereLib.Internal.CapLaw.H3WRDefs

/-! leaf H3WR_wr_phase of blueprint H3WR -/

namespace SphereLib.Internal.CapLaw.H3WR_wr_phase

theorem main : SphereLib.Internal.CapLaw.H3WRDefs.wrPhase := by
  intro l m t hq
  have htmem : t ∈ Set.uIcc (Real.pi / 2) t := by
    simp
  have hcont : ContinuousOn (SphereLib.Internal.CapLaw.T3Defs.t3q l m)
      (Set.uIcc (Real.pi / 2) t) := by
    intro z hz
    exact (hq z hz).continuousWithinAt
  have hInt : IntervalIntegrable (SphereLib.Internal.CapLaw.T3Defs.t3q l m)
      MeasureTheory.volume (Real.pi / 2) t := hcont.intervalIntegrable
  have hct : ContinuousAt (SphereLib.Internal.CapLaw.T3Defs.t3q l m) t := hq t htmem
  have hmeas : Measurable (SphereLib.Internal.CapLaw.T3Defs.t3q l m) := by
    fun_prop [SphereLib.Internal.CapLaw.T3Defs.t3q,
      SphereLib.Internal.CapLaw.T3Defs.t3k]
  have hsm : StronglyMeasurableAtFilter
      (SphereLib.Internal.CapLaw.T3Defs.t3q l m) (nhds t) :=
    hmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
  have hFTC : HasDerivAt
      (fun x : ℝ => ∫ z in (Real.pi / 2)..x, SphereLib.Internal.CapLaw.T3Defs.t3q l m z)
      (SphereLib.Internal.CapLaw.T3Defs.t3q l m t) t :=
    intervalIntegral.integral_hasDerivAt_right hInt hsm hct
  change HasDerivAt
    (fun x : ℝ => ((l : ℝ) - m) * Real.pi / 2 +
      SphereLib.Internal.CapLaw.T3Defs.t3k l *
        ∫ z in (Real.pi / 2)..x, SphereLib.Internal.CapLaw.T3Defs.t3q l m z)
    (SphereLib.Internal.CapLaw.T3Defs.t3k l *
      SphereLib.Internal.CapLaw.T3Defs.t3q l m t) t
  exact (hFTC.const_mul (SphereLib.Internal.CapLaw.T3Defs.t3k l)).const_add
    (((l : ℝ) - m) * Real.pi / 2)


end SphereLib.Internal.CapLaw.H3WR_wr_phase
