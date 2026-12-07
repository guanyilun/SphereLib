import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_weights
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_tk_cell
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2 -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit

theorem main (L a l : ℕ) :
    0 ≤ SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs.stTrim L a l ∧
      SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs.stTrim L a l ≤ 1 := by
  constructor
  · exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_weights.sfw_trim_nonneg L a l
  · exact le_trans
      (SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_weights.sfw_trim_le_ramp L a l)
      (SphereLib.Internal.Service.lean_service.SHELLTRANS3_tk_cell.stRamp_bounds L a l).2


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit
