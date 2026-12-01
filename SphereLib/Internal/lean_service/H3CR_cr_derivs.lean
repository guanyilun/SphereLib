import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Internal.lean_service.T3Defs
import SphereLib.Internal.lean_service.H3CRDefs

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3CRDefs

/-! leaf H3CR_cr_derivs of blueprint H3CR -/

namespace SphereLib.Internal.lean_service.H3CR_cr_derivs

theorem main : SphereLib.Internal.lean_service.H3CRDefs.crDerivs := by
  intro c t hs hratio
  have hsin : Real.sin t ≠ 0 := ne_of_gt hs
  have hradpos : 0 < 1 - (c / Real.sin t) ^ 2 := by linarith
  have hqpos : 0 < SphereLib.Internal.lean_service.H3CRDefs.crQ c t := by
    simpa [SphereLib.Internal.lean_service.H3CRDefs.crQ] using (Real.sqrt_pos.2 hradpos)
  have hqne : SphereLib.Internal.lean_service.H3CRDefs.crQ c t ≠ 0 := ne_of_gt hqpos
  have hrat : HasDerivAt (fun x : ℝ => c / Real.sin x)
      (-(c * Real.cos t) / Real.sin t ^ 2) t := by
    convert (hasDerivAt_const t c).div (Real.hasDerivAt_sin t) hsin using 1 <;>
      field_simp [hsin] <;> ring_nf <;> simp [hsin] <;> ring
  have hrad : HasDerivAt (fun x : ℝ => 1 - (c / Real.sin x) ^ 2)
      (2 * c ^ 2 * Real.cos t / Real.sin t ^ 3) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hrat.pow 2)
    convert h using 1 <;> field_simp [hsin] <;> ring_nf <;> simp [hsin] <;> ring
  have hq : HasDerivAt (SphereLib.Internal.lean_service.H3CRDefs.crQ c)
      (SphereLib.Internal.lean_service.H3CRDefs.crQ1 c t) t := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hradpos)).comp t hrad
    convert h using 1
    · funext x
      rfl
    · dsimp [SphereLib.Internal.lean_service.H3CRDefs.crQ,
        SphereLib.Internal.lean_service.H3CRDefs.crQ1]
      field_simp [hsin, ne_of_gt (Real.sqrt_pos.2 hradpos)]
      <;> ring_nf
  constructor
  · exact hq
  · have hnum : HasDerivAt (fun x : ℝ => c ^ 2 * Real.cos x)
        (-c ^ 2 * Real.sin t) t := by
      convert (Real.hasDerivAt_cos t).const_mul (c ^ 2) using 1 <;> ring
    have hden : HasDerivAt
        (fun x : ℝ => Real.sin x ^ 3 * SphereLib.Internal.lean_service.H3CRDefs.crQ c x)
        (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Internal.lean_service.H3CRDefs.crQ c t +
          Real.sin t ^ 3 * SphereLib.Internal.lean_service.H3CRDefs.crQ1 c t) t := by
      have hsin3 := (Real.hasDerivAt_sin t).pow 3
      have h := hsin3.mul hq
      convert h using 1 <;> ring
    have hdenne : Real.sin t ^ 3 * SphereLib.Internal.lean_service.H3CRDefs.crQ c t ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hsin) hqne
    have h := hnum.div hden hdenne
    convert h using 1
    · funext x
      rfl
    · dsimp [SphereLib.Internal.lean_service.H3CRDefs.crQ2]
      field_simp [hsin, hqne] <;> ring_nf


end SphereLib.Internal.lean_service.H3CR_cr_derivs
