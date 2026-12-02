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
import SphereLib.Slepian.Internal.BulkVariance.CollarError

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.CollarErrorStep`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CollarErrorStep

theorem main : t3Kcont → ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3core Θ δ d B) → (∃ B > 0, t3shell Θ δ d B) →
    ∃ B > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
      |t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d) -
        t3mass (t3model (t3k L) (t3q L m)) (Θ - d) Θ Θ (Θ + d)| ≤ B
  := SphereLib.Slepian.Internal.BulkVariance.CollarError.main


end SphereLib.Slepian.Internal.BulkVariance.CollarErrorStep
