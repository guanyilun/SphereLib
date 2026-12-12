import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_gap of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.TrimmedShellIndexGap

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


end SphereLib.Internal.Region.RegionMomentShellTransfer.TrimmedShellIndexGap
