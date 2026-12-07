import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLDISJ_whole
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_beyond of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_top -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_beyond

-- SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_beyond:
--   ∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), shellCount L ≤ k → kap Ω L j k = 0
-- Idea: shellWeight L k l = 0 for every l once shellCount L ≤ k
-- (SHELLDISJ_whole.shellw_zero_of_shellCount_le for l ≤ L, shellw_zero_of_lt for L < l),
-- so dmW L k = degreeMultiplier L (shellWeight L k) is the zero matrix, and kap is the
-- trace of a product containing a zero factor.

theorem shellw_zero_beyond (L k l : ℕ) (hk : SphereLib.Slepian.shellCount L ≤ k) :
    SphereLib.Slepian.shellWeight L k l = 0 := by
  by_cases hl : l ≤ L
  · exact SphereLib.Internal.Service.lean_service.SHELLDISJ_whole.shellw_zero_of_shellCount_le L k l hl hk
  · exact SphereLib.Internal.Service.lean_service.SHELLDISJ_whole.shellw_zero_of_lt L k l (by omega)

theorem dmW_zero_beyond (L k : ℕ) (hk : SphereLib.Slepian.shellCount L ≤ k) :
    SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs.dmW L k = 0 := by
  unfold SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs.dmW
  unfold SphereLib.Slepian.degreeMultiplier
  rw [Matrix.diagonal_eq_zero]
  funext a
  simp [shellw_zero_beyond L k (a.1 : ℕ) hk]

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ),
    SphereLib.Slepian.shellCount L ≤ k →
    SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs.kap Ω L j k = 0 := by
  intro Ω L j k hk
  have hz : SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs.dmW L k = 0 :=
    dmW_zero_beyond L k hk
  unfold SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs.kap
  rw [hz, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_beyond
