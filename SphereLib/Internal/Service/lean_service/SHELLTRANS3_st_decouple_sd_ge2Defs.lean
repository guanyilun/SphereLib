import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs

/-! definitions of blueprint SHELLTRANS3_st_decouple_sd_ge2 -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! The trimmed ramp of block `a`: shells `a·M + b ≤ j ≤ (a+1)·M − b` only, so distinct trimmed blocks are at least
`2b` shells apart. -/

/-- The trimmed degree weight of block `a`. -/
noncomputable def stTrim (L a : ℕ) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
    (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0)
      * tOf L a j * SphereLib.Slepian.shellWeight L j l


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
