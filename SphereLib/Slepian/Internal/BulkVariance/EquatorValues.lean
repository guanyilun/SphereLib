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
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.TDerivative
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Value
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Normalize
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.DerivativeRelation
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-! `BulkVariance.EquatorValues`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorValues

theorem ev_t_derivative : ∀ l m : ℕ, m ≤ l →
    t3u l m (Real.pi / 2) = SphereLib.Slepian.assocLegendreN l m 0 ∧
      deriv (t3u l m) (Real.pi / 2) = -deriv (SphereLib.Slepian.assocLegendreN l m) 0 := SphereLib.Slepian.Internal.BulkVariance.EquatorValues.TDerivative.main

theorem ev_parity : ∀ (l m : ℕ) (x : ℝ), m ≤ l →
    SphereLib.Slepian.assocLegendreN l m (-x) = (-1 : ℝ) ^ (l - m) * SphereLib.Slepian.assocLegendreN l m x := SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity.main

theorem ev_value : evValue := SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Value.main

theorem ev_normalize : evValue → ∀ l m : ℕ, m ≤ l → Even (l - m) →
    SphereLib.Slepian.assocLegendreN l m 0 =
      (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt (t3k l * t3binom ((l + m) / 2) * t3binom ((l - m) / 2)) := SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Normalize.main

theorem ev_derivative_relation : evValue → ∀ l m : ℕ, m ≤ l → ¬ Even (l - m) →
    deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
      Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
        SphereLib.Slepian.assocLegendreN (l - 1) m 0 := SphereLib.Slepian.Internal.BulkVariance.EquatorValues.DerivativeRelation.main

theorem ev_assemble :
    (∀ l m : ℕ, m ≤ l →
      t3u l m (Real.pi / 2) = SphereLib.Slepian.assocLegendreN l m 0 ∧
        deriv (t3u l m) (Real.pi / 2) = -deriv (SphereLib.Slepian.assocLegendreN l m) 0) →
    (∀ (l m : ℕ) (x : ℝ), m ≤ l →
      SphereLib.Slepian.assocLegendreN l m (-x) = (-1 : ℝ) ^ (l - m) * SphereLib.Slepian.assocLegendreN l m x) →
    (∀ l m : ℕ, m ≤ l → Even (l - m) →
      SphereLib.Slepian.assocLegendreN l m 0 =
        (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt (t3k l * t3binom ((l + m) / 2) * t3binom ((l - m) / 2))) →
    (∀ l m : ℕ, m ≤ l → ¬ Even (l - m) →
      deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
        Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
          SphereLib.Slepian.assocLegendreN (l - 1) m 0) →
    t3eqData := SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Assemble.main

theorem main : t3eqData :=
  ev_assemble ev_t_derivative ev_parity (ev_normalize ev_value) (ev_derivative_relation ev_value)


end SphereLib.Slepian.Internal.BulkVariance.EquatorValues
