import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs

/-! leaf H3CR_cr_derivs of blueprint H3CR -/

namespace SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioDerivativeBounds

theorem main : SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crDerivs := by
  intro c t hs hratio
  have hsin : Real.sin t ≠ 0 := ne_of_gt hs
  have hradpos : 0 < 1 - (c / Real.sin t) ^ 2 := by linarith
  have hqpos : 0 < SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c t := by
    simpa [SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ] using (Real.sqrt_pos.2 hradpos)
  have hqne : SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c t ≠ 0 := ne_of_gt hqpos
  have hrat : HasDerivAt (fun x : ℝ => c / Real.sin x)
      (-(c * Real.cos t) / Real.sin t ^ 2) t := by
    convert (hasDerivAt_const t c).div (Real.hasDerivAt_sin t) hsin using 1 <;>
      field_simp [hsin] <;> ring_nf <;> simp [hsin] <;> ring
  have hrad : HasDerivAt (fun x : ℝ => 1 - (c / Real.sin x) ^ 2)
      (2 * c ^ 2 * Real.cos t / Real.sin t ^ 3) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hrat.pow 2)
    convert h using 1 <;> field_simp [hsin] <;> ring_nf <;> simp [hsin] <;> ring
  have hq : HasDerivAt (SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c)
      (SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ1 c t) t := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hradpos)).comp t hrad
    convert h using 1
    · funext x
      rfl
    · dsimp [SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ,
        SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ1]
      field_simp [hsin, ne_of_gt (Real.sqrt_pos.2 hradpos)]
      <;> ring_nf
  constructor
  · exact hq
  · have hnum : HasDerivAt (fun x : ℝ => c ^ 2 * Real.cos x)
        (-c ^ 2 * Real.sin t) t := by
      convert (Real.hasDerivAt_cos t).const_mul (c ^ 2) using 1 <;> ring
    have hden : HasDerivAt
        (fun x : ℝ => Real.sin x ^ 3 * SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c x)
        (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c t +
          Real.sin t ^ 3 * SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ1 c t) t := by
      have hsin3 := (Real.hasDerivAt_sin t).pow 3
      have h := hsin3.mul hq
      convert h using 1 <;> ring
    have hdenne : Real.sin t ^ 3 * SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ c t ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hsin) hqne
    have h := hnum.div hden hdenne
    convert h using 1
    · funext x
      rfl
    · dsimp [SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crQ2]
      field_simp [hsin, hqne] <;> ring_nf


end SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioDerivativeBounds
