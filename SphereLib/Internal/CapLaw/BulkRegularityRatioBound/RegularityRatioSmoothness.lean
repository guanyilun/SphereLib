import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs

/-! leaf H3CR_cr_smooth of blueprint H3CR -/

namespace SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioSmoothness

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


end SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioSmoothness
