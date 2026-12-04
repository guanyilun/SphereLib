import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T2Defs
import SphereLib.Internal.Service.lean_service.H2FDefs
import SphereLib.Internal.Service.lean_service.H2F_h2f_subst
import SphereLib.Internal.Service.lean_service.H2F_h2f_gauss_split
import SphereLib.Internal.Service.lean_service.H2F_h2f_tail_bound
import SphereLib.Internal.Service.lean_service.H2F_h2f_finite_limit
import SphereLib.Internal.Service.lean_service.H2F_h2f_root_limit
import SphereLib.Internal.Service.lean_service.H2F_h2f_limit_bound
import SphereLib.Internal.Service.lean_service.H2F_h2f_final
open SphereLib.Internal.Service.lean_service.T2Defs
open SphereLib.Internal.Service.lean_service.H2FDefs

/-! node H2F assembled -/

namespace SphereLib.Internal.Service.lean_service.H2F

theorem h2f_subst : ∀ T : ℝ, t2Osc (fun _ => 1) T =
    (Complex.exp (Complex.I * (T:ℂ)) * (2 * ∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im := SphereLib.Internal.Service.lean_service.H2F_h2f_subst.main

theorem h2f_gauss_split : h2fGaussSplit := SphereLib.Internal.Service.lean_service.H2F_h2f_gauss_split.main

theorem h2f_tail_bound : h2fTailBound := SphereLib.Internal.Service.lean_service.H2F_h2f_tail_bound.main

theorem h2f_finite_limit : h2fFiniteLimit := SphereLib.Internal.Service.lean_service.H2F_h2f_finite_limit.main

theorem h2f_root_limit : h2fRootLimit := SphereLib.Internal.Service.lean_service.H2F_h2f_root_limit.main

theorem h2f_limit_bound : h2fGaussSplit → h2fTailBound → h2fFiniteLimit → h2fRootLimit →
    ∀ T : ℝ, 1 ≤ T →
      ‖(∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) -
        (Real.sqrt (Real.pi / T) : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2‖ ≤ 1 / T := SphereLib.Internal.Service.lean_service.H2F_h2f_limit_bound.main

theorem h2f_final : ∀ T : ℝ, 1 ≤ T → ∀ I0 : ℂ,
    ‖I0 - (Real.sqrt (Real.pi / T) : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2‖ ≤ 1 / T →
      |(Complex.exp (Complex.I * (T:ℂ)) * (2 * I0)).im - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T := SphereLib.Internal.Service.lean_service.H2F_h2f_final.main

theorem main : ∀ T : ℝ, 1 ≤ T →
    |t2Osc (fun _ => 1) T - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T := by
  intro T hT
  rw [h2f_subst T]
  exact h2f_final T hT _ (h2f_limit_bound h2f_gauss_split h2f_tail_bound h2f_finite_limit h2f_root_limit T hT)


end SphereLib.Internal.Service.lean_service.H2F
