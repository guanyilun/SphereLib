import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightSumBounds
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightUnitInterval

theorem main (L a l : ℕ) :
    0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l ∧
      SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l ≤ 1 := by
  constructor
  · exact SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightSumBounds.sfw_trim_nonneg L a l
  · exact le_trans
      (SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightSumBounds.sfw_trim_le_ramp L a l)
      (SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound.stRamp_bounds L a l).2


end SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightUnitInterval
