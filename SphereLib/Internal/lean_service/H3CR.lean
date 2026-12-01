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
import SphereLib.Internal.lean_service.H3CR_cr_ratio
import SphereLib.Internal.lean_service.H3CR_cr_derivs
import SphereLib.Internal.lean_service.H3CR_cr_bounds
import SphereLib.Internal.lean_service.H3CR_cr_smooth
import SphereLib.Internal.lean_service.H3CR_cr_assemble

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3CRDefs

/-! node H3CR assembled -/

namespace SphereLib.Internal.lean_service.H3CR

theorem cr_ratio : crRatio := SphereLib.Internal.lean_service.H3CR_cr_ratio.main

theorem cr_derivs : crDerivs := SphereLib.Internal.lean_service.H3CR_cr_derivs.main

theorem cr_bounds : crBounds := SphereLib.Internal.lean_service.H3CR_cr_bounds.main

theorem cr_smooth : crSmooth := SphereLib.Internal.lean_service.H3CR_cr_smooth.main

theorem cr_assemble : crRatio → crDerivs → crBounds → crSmooth →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B := SphereLib.Internal.lean_service.H3CR_cr_assemble.main

theorem main :
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B :=
  cr_assemble cr_ratio cr_derivs cr_bounds cr_smooth


end SphereLib.Internal.lean_service.H3CR
