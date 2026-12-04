import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3SLDefs
import SphereLib.Internal.Service.lean_service.H3SL_sl_sandwich
import SphereLib.Internal.Service.lean_service.H3SL_sl_square_apply
import SphereLib.Internal.Service.lean_service.H3SL_sl_sin2_log
import SphereLib.Internal.Service.lean_service.H3SL_sl_log_shift
import SphereLib.Internal.Service.lean_service.H3SL_sl_assemble
open SphereLib.Internal.Service.lean_service.T3Defs
open SphereLib.Internal.Service.lean_service.H3SLDefs

/-! node H3SL assembled -/

namespace SphereLib.Internal.Service.lean_service.H3SL

theorem sl_sandwich : slSandwich := SphereLib.Internal.Service.lean_service.H3SL_sl_sandwich.main

theorem sl_square_apply : t3squareFormula → slSquareApply := SphereLib.Internal.Service.lean_service.H3SL_sl_square_apply.main

theorem sl_sin2_log : slSin2Log := SphereLib.Internal.Service.lean_service.H3SL_sl_sin2_log.main

theorem sl_log_shift : slLogShift := SphereLib.Internal.Service.lean_service.H3SL_sl_log_shift.main

theorem sl_assemble : slSandwich → slSquareApply → slSin2Log → slLogShift →
    ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ →
      ∃ B > 0, ∀ L : ℕ, 1 ≤ L → ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc a₀ a₁,
        |t3mass (t3sinc (t3k L)) 0 a 0 b - t3c * Real.log (L : ℝ)| ≤ B := SphereLib.Internal.Service.lean_service.H3SL_sl_assemble.main

theorem main :
    t3squareFormula → ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ →
    ∃ B > 0, ∀ L : ℕ, 1 ≤ L → ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc a₀ a₁,
      |t3mass (t3sinc (t3k L)) 0 a 0 b - t3c * Real.log (L : ℝ)| ≤ B :=
  fun hsq => sl_assemble sl_sandwich (sl_square_apply hsq) sl_sin2_log sl_log_shift


end SphereLib.Internal.Service.lean_service.H3SL
