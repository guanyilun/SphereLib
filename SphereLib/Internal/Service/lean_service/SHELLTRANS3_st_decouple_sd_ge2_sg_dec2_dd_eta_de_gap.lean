import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_gap of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_gap

-- SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_gap: separation of two
-- retained blocks a < b in the natural-number arithmetic of the decoupling grid.
-- j sits in the window of block a (within stB L of the window edge) and k starts
-- at block b, so j and k differ by at least 2 * stB L.

theorem main : ∀ (L a b j k : ℕ), a < b → a * stM L + stB L ≤ j → j ≤ (a + 1) * stM L - stB L →
  b * stM L + stB L ≤ k → j + 2 * stB L ≤ k := by
  intro L a b j k hab hjlo hjhi hk
  have hstep : (a + 1) * stM L ≤ b * stM L :=
    Nat.mul_le_mul_right (stM L) (Nat.succ_le_of_lt hab)
  omega


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_gap
