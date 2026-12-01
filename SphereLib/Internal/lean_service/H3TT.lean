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
import SphereLib.Internal.lean_service.H3TT_tt_recursion
import SphereLib.Internal.lean_service.H3TT_tt_assoc
import SphereLib.Internal.lean_service.H3TT_tt_algebra

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Wigner

/-! node H3TT assembled -/

namespace SphereLib.Internal.lean_service.H3TT

theorem tt_recursion :
    ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), 1 ≤ l → |m'| ≤ l → |m| ≤ l → smallDAlpha (l + 1) m' m * smallD (l + 1) m' m β = (2 * l + 1) * (Real.cos β - m' * m / (l * (l + 1))) * smallD l m' m β - smallDAlpha l m' m * smallD (l - 1) m' m β := SphereLib.Internal.lean_service.H3TT_tt_recursion.main

theorem tt_assoc :
    ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi → smallD l m 0 β = (-1 : ℝ) ^ m * Real.sqrt (2 / (2 * l + 1)) * SphereLib.Slepian.assocLegendreN l m (Real.cos β) := SphereLib.Internal.lean_service.H3TT_tt_assoc.main

theorem tt_algebra :
    (∀ (l : ℕ) (m' m : ℤ) (β : ℝ), 1 ≤ l → |m'| ≤ l → |m| ≤ l → smallDAlpha (l + 1) m' m * smallD (l + 1) m' m β = (2 * l + 1) * (Real.cos β - m' * m / (l * (l + 1))) * smallD l m' m β - smallDAlpha l m' m * smallD (l - 1) m' m β) →
    (∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi → smallD l m 0 β = (-1 : ℝ) ^ m * Real.sqrt (2 / (2 * l + 1)) * SphereLib.Slepian.assocLegendreN l m (Real.cos β)) → t3rec := SphereLib.Internal.lean_service.H3TT_tt_algebra.main

theorem main : t3ortho → t3rec := fun _ => tt_algebra tt_recursion tt_assoc


end SphereLib.Internal.lean_service.H3TT
