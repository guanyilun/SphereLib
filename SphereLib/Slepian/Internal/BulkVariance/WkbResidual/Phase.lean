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
import SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs

/-! The proof of `BulkVariance.WkbResidual.Phase`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Phase

theorem main : SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrPhase := by
  intro l m t hq
  have htmem : t ∈ Set.uIcc (Real.pi / 2) t := by
    simp
  have hcont : ContinuousOn (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)
      (Set.uIcc (Real.pi / 2) t) := by
    intro z hz
    exact (hq z hz).continuousWithinAt
  have hInt : IntervalIntegrable (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)
      MeasureTheory.volume (Real.pi / 2) t := hcont.intervalIntegrable
  have hct : ContinuousAt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t := hq t htmem
  have hmeas : Measurable (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) := by
    fun_prop [SphereLib.Slepian.Internal.BulkVariance.Defs.t3q,
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
  have hsm : StronglyMeasurableAtFilter
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) (nhds t) :=
    hmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
  have hFTC : HasDerivAt
      (fun x : ℝ => ∫ z in (Real.pi / 2)..x, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m z)
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t) t :=
    intervalIntegral.integral_hasDerivAt_right hInt hsm hct
  change HasDerivAt
    (fun x : ℝ => ((l : ℝ) - m) * Real.pi / 2 +
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
        ∫ z in (Real.pi / 2)..x, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m z)
    (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t) t
  exact (hFTC.const_mul (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l)).const_add
    (((l : ℝ) - m) * Real.pi / 2)


end SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Phase
