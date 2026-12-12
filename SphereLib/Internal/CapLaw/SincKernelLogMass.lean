import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.SincKernelLogMass.Defs
import SphereLib.Internal.CapLaw.SincKernelLogMass.SincIntegralSandwich
import SphereLib.Internal.CapLaw.SincKernelLogMass.SincSquareFormulaApplication
import SphereLib.Internal.CapLaw.SincKernelLogMass.SineSquaredLogIntegral
import SphereLib.Internal.CapLaw.SincKernelLogMass.LogarithmicShiftBound
import SphereLib.Internal.CapLaw.SincKernelLogMass.SincLogMassConclusion
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.SincKernelLogMass.Defs

/-! node H3SL assembled -/

namespace SphereLib.Internal.CapLaw.SincKernelLogMass

theorem sl_sandwich : slSandwich := SphereLib.Internal.CapLaw.SincKernelLogMass.SincIntegralSandwich.main

theorem sl_square_apply : t3squareFormula → slSquareApply := SphereLib.Internal.CapLaw.SincKernelLogMass.SincSquareFormulaApplication.main

theorem sl_sin2_log : slSin2Log := SphereLib.Internal.CapLaw.SincKernelLogMass.SineSquaredLogIntegral.main

theorem sl_log_shift : slLogShift := SphereLib.Internal.CapLaw.SincKernelLogMass.LogarithmicShiftBound.main

theorem sl_assemble : slSandwich → slSquareApply → slSin2Log → slLogShift →
    ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ →
      ∃ B > 0, ∀ L : ℕ, 1 ≤ L → ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc a₀ a₁,
        |t3mass (t3sinc (t3k L)) 0 a 0 b - t3c * Real.log (L : ℝ)| ≤ B := SphereLib.Internal.CapLaw.SincKernelLogMass.SincLogMassConclusion.main

theorem main :
    t3squareFormula → ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ →
    ∃ B > 0, ∀ L : ℕ, 1 ≤ L → ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc a₀ a₁,
      |t3mass (t3sinc (t3k L)) 0 a 0 b - t3c * Real.log (L : ℝ)| ≤ B :=
  fun hsq => sl_assemble sl_sandwich (sl_square_apply hsq) sl_sin2_log sl_log_shift


end SphereLib.Internal.CapLaw.SincKernelLogMass
