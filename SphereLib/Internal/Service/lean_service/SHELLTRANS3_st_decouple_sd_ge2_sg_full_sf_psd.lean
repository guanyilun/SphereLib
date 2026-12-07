import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.RGRAM_whole
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_psd of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_psd

-- SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_psd
-- regionGram is Hermitian and its quadratic form is nonnegative.
-- Both facts are already established in SphereLib.Internal.Service.lean_service.RGRAM_whole
-- (gram_isHermitian, quad_nonneg), which are imported via SphereLib.Staging.All.

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω →
    (SphereLib.Slepian.regionGram Ω L).IsHermitian ∧
    ∀ x : SphereLib.Slepian.HarmonicIndex L → ℂ,
      0 ≤ (star x ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ x)).re := by
  intro Ω L hΩ
  constructor
  · exact SphereLib.Internal.Service.lean_service.RGRAM_whole.gram_isHermitian Ω L hΩ
  · intro x
    exact SphereLib.Internal.Service.lean_service.RGRAM_whole.quad_nonneg Ω L hΩ x


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_psd
