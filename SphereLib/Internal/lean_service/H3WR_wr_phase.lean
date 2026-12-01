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
import SphereLib.Internal.lean_service.T3Defs
import SphereLib.Internal.lean_service.H3WRDefs

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3WRDefs

/-! leaf H3WR_wr_phase of blueprint H3WR -/

namespace SphereLib.Internal.lean_service.H3WR_wr_phase

theorem main : SphereLib.Internal.lean_service.H3WRDefs.wrPhase := by
  intro l m t hq
  have htmem : t ∈ Set.uIcc (Real.pi / 2) t := by
    simp
  have hcont : ContinuousOn (SphereLib.Internal.lean_service.T3Defs.t3q l m)
      (Set.uIcc (Real.pi / 2) t) := by
    intro z hz
    exact (hq z hz).continuousWithinAt
  have hInt : IntervalIntegrable (SphereLib.Internal.lean_service.T3Defs.t3q l m)
      MeasureTheory.volume (Real.pi / 2) t := hcont.intervalIntegrable
  have hct : ContinuousAt (SphereLib.Internal.lean_service.T3Defs.t3q l m) t := hq t htmem
  have hmeas : Measurable (SphereLib.Internal.lean_service.T3Defs.t3q l m) := by
    fun_prop [SphereLib.Internal.lean_service.T3Defs.t3q,
      SphereLib.Internal.lean_service.T3Defs.t3k]
  have hsm : StronglyMeasurableAtFilter
      (SphereLib.Internal.lean_service.T3Defs.t3q l m) (nhds t) :=
    hmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
  have hFTC : HasDerivAt
      (fun x : ℝ => ∫ z in (Real.pi / 2)..x, SphereLib.Internal.lean_service.T3Defs.t3q l m z)
      (SphereLib.Internal.lean_service.T3Defs.t3q l m t) t :=
    intervalIntegral.integral_hasDerivAt_right hInt hsm hct
  change HasDerivAt
    (fun x : ℝ => ((l : ℝ) - m) * Real.pi / 2 +
      SphereLib.Internal.lean_service.T3Defs.t3k l *
        ∫ z in (Real.pi / 2)..x, SphereLib.Internal.lean_service.T3Defs.t3q l m z)
    (SphereLib.Internal.lean_service.T3Defs.t3k l *
      SphereLib.Internal.lean_service.T3Defs.t3q l m t) t
  exact (hFTC.const_mul (SphereLib.Internal.lean_service.T3Defs.t3k l)).const_add
    (((l : ℝ) - m) * Real.pi / 2)


end SphereLib.Internal.lean_service.H3WR_wr_phase
