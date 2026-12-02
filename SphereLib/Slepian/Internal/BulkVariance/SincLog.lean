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
import SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs
import SphereLib.Slepian.Internal.BulkVariance.SincLog.Sandwich
import SphereLib.Slepian.Internal.BulkVariance.SincLog.SquareApply
import SphereLib.Slepian.Internal.BulkVariance.SincLog.Sin2Log
import SphereLib.Slepian.Internal.BulkVariance.SincLog.LogShift
import SphereLib.Slepian.Internal.BulkVariance.SincLog.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs

/-! `BulkVariance.SincLog`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance.SincLog

theorem sl_sandwich : slSandwich := SphereLib.Slepian.Internal.BulkVariance.SincLog.Sandwich.main

theorem sl_square_apply : t3squareFormula → slSquareApply := SphereLib.Slepian.Internal.BulkVariance.SincLog.SquareApply.main

theorem sl_sin2_log : slSin2Log := SphereLib.Slepian.Internal.BulkVariance.SincLog.Sin2Log.main

theorem sl_log_shift : slLogShift := SphereLib.Slepian.Internal.BulkVariance.SincLog.LogShift.main

theorem sl_assemble : slSandwich → slSquareApply → slSin2Log → slLogShift →
    ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ →
      ∃ B > 0, ∀ L : ℕ, 1 ≤ L → ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc a₀ a₁,
        |t3mass (t3sinc (t3k L)) 0 a 0 b - t3c * Real.log (L : ℝ)| ≤ B := SphereLib.Slepian.Internal.BulkVariance.SincLog.Assemble.main

theorem main :
    t3squareFormula → ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ →
    ∃ B > 0, ∀ L : ℕ, 1 ≤ L → ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc a₀ a₁,
      |t3mass (t3sinc (t3k L)) 0 a 0 b - t3c * Real.log (L : ℝ)| ≤ B :=
  fun hsq => sl_assemble sl_sandwich (sl_square_apply hsq) sl_sin2_log sl_log_shift


end SphereLib.Slepian.Internal.BulkVariance.SincLog
