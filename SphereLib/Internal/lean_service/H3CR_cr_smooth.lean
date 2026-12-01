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
import SphereLib.Internal.lean_service.H3CRDefs

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3CRDefs

/-! leaf H3CR_cr_smooth of blueprint H3CR -/

namespace SphereLib.Internal.lean_service.H3CR_cr_smooth

theorem main : crSmooth := by
  intro c t hsin hratio
  unfold crQ
  have hargpos : 0 < 1 - (c / Real.sin t) ^ 2 := by
    linarith
  have hsin_ne : Real.sin t ≠ 0 := ne_of_gt hsin
  have hsinCD : ContDiffAt ℝ 2 Real.sin t := by
    exact Real.contDiff_sin.contDiffAt
  have hratioCD : ContDiffAt ℝ 2 (fun z : ℝ => c / Real.sin z) t := by
    fun_prop
  have harg : ContDiffAt ℝ 2 (fun z : ℝ => 1 - (c / Real.sin z) ^ 2) t := by
    fun_prop
  exact (Real.contDiffAt_sqrt (ne_of_gt hargpos)).comp t harg


end SphereLib.Internal.lean_service.H3CR_cr_smooth
