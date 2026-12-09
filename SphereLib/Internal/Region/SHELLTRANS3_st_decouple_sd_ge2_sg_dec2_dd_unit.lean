import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.SHELLTRANS3Defs
import SphereLib.Internal.Region.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Region.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Region.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_weights
import SphereLib.Internal.Region.SHELLTRANS3_tk_cell
open Matrix
open SphereLib.Internal.Region.SHELLTRANS3Defs
open SphereLib.Internal.Region.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Region.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2 -/

namespace SphereLib.Internal.Region.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit

theorem main (L a l : ℕ) :
    0 ≤ SphereLib.Internal.Region.SHELLTRANS3_st_decouple_sd_ge2Defs.stTrim L a l ∧
      SphereLib.Internal.Region.SHELLTRANS3_st_decouple_sd_ge2Defs.stTrim L a l ≤ 1 := by
  constructor
  · exact SphereLib.Internal.Region.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_weights.sfw_trim_nonneg L a l
  · exact le_trans
      (SphereLib.Internal.Region.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_weights.sfw_trim_le_ramp L a l)
      (SphereLib.Internal.Region.SHELLTRANS3_tk_cell.stRamp_bounds L a l).2


end SphereLib.Internal.Region.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit
