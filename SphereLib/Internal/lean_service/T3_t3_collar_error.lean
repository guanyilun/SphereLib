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
import SphereLib.Internal.lean_service.H3CE

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs

/-! leaf T3_t3_collar_error of blueprint T3 -/

namespace SphereLib.Internal.lean_service.T3_t3_collar_error

theorem main : t3Kcont → ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3core Θ δ d B) → (∃ B > 0, t3shell Θ δ d B) →
    ∃ B > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
      |t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d) -
        t3mass (t3model (t3k L) (t3q L m)) (Θ - d) Θ Θ (Θ + d)| ≤ B
  := SphereLib.Internal.lean_service.H3CE.main


end SphereLib.Internal.lean_service.T3_t3_collar_error
