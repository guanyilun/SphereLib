import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.CapMoments.RegionGramProperties
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_psd of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.RegionGramPositiveSemidefinite

-- SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_psd
-- regionGram is Hermitian and its quadratic form is nonnegative.
-- Both facts are already established in SphereLib.Internal.CapMoments.RegionGramProperties
-- (gram_isHermitian, quad_nonneg), which are imported via SphereLib.Staging.All.

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω →
    (SphereLib.Slepian.regionGram Ω L).IsHermitian ∧
    ∀ x : SphereLib.Slepian.HarmonicIndex L → ℂ,
      0 ≤ (star x ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ x)).re := by
  intro Ω L hΩ
  constructor
  · exact SphereLib.Internal.CapMoments.RegionGramProperties.gram_isHermitian Ω L hΩ
  · intro x
    exact SphereLib.Internal.CapMoments.RegionGramProperties.quad_nonneg Ω L hΩ x


end SphereLib.Internal.Region.RegionMomentShellTransfer.RegionGramPositiveSemidefinite
