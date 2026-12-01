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
import SphereLib.Internal.lean_service.H3ESDefs
import SphereLib.Internal.lean_service.H3ES_es_model
import SphereLib.Internal.lean_service.H3ES_es_even
import SphereLib.Internal.lean_service.H3ES_es_odd
import SphereLib.Internal.lean_service.H3ES_es_assemble

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3ESDefs

/-! node H3ES assembled -/

namespace SphereLib.Internal.lean_service.H3ES

theorem es_model : esModel := SphereLib.Internal.lean_service.H3ES_es_model.main

theorem es_even : esEven := SphereLib.Internal.lean_service.H3ES_es_even.main

theorem es_odd : esOdd := SphereLib.Internal.lean_service.H3ES_es_odd.main

theorem es_assemble : esModel → esEven → esOdd →
    t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B := SphereLib.Internal.lean_service.H3ES_es_assemble.main

theorem main :
    t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B :=
  es_assemble es_model es_even es_odd


end SphereLib.Internal.lean_service.H3ES
