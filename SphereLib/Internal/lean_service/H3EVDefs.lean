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

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs

/-! definitions of blueprint H3EV -/

namespace SphereLib.Internal.lean_service.H3EVDefs

/-- `P_l^{(m)}(0)` in closed form, for `l - m` even. -/
def evValue : Prop :=
  ∀ l m : ℕ, m ≤ l → Even (l - m) →
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval 0 =
      (-1 : ℝ) ^ ((l - m) / 2) * ((l + m).factorial : ℝ) /
        (2 ^ l * (((l - m) / 2).factorial : ℝ) * (((l + m) / 2).factorial : ℝ))


end SphereLib.Internal.lean_service.H3EVDefs
