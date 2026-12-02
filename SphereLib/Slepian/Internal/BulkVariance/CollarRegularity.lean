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
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Ratio
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Derivs
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Bounds
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Smooth
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs

/-! `BulkVariance.CollarRegularity`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CollarRegularity

theorem cr_ratio : crRatio := SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Ratio.main

theorem cr_derivs : crDerivs := SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Derivs.main

theorem cr_bounds : crBounds := SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Bounds.main

theorem cr_smooth : crSmooth := SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Smooth.main

theorem cr_assemble : crRatio → crDerivs → crBounds → crSmooth →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Assemble.main

theorem main :
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B :=
  cr_assemble cr_ratio cr_derivs cr_bounds cr_smooth


end SphereLib.Slepian.Internal.BulkVariance.CollarRegularity
