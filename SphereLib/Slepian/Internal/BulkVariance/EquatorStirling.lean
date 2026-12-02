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
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Model
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Even
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Odd
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs

/-! `BulkVariance.EquatorStirling`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorStirling

theorem es_model : esModel := SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Model.main

theorem es_even : esEven := SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Even.main

theorem es_odd : esOdd := SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Odd.main

theorem es_assemble : esModel → esEven → esOdd →
    t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B := SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Assemble.main

theorem main :
    t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B :=
  es_assemble es_model es_even es_odd


end SphereLib.Slepian.Internal.BulkVariance.EquatorStirling
