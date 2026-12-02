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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! Definitions used by the proof of `BulkVariance.EquatorValues`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-- `P_l^{(m)}(0)` in closed form, for `l - m` even. -/
def evValue : Prop :=
  ∀ l m : ℕ, m ≤ l → Even (l - m) →
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval 0 =
      (-1 : ℝ) ^ ((l - m) / 2) * ((l + m).factorial : ℝ) /
        (2 ^ l * (((l - m) / 2).factorial : ℝ) * (((l + m) / 2).factorial : ℝ))


end SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs
