import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T2Defs
import SphereLib.Internal.Service.lean_service.PODEDefs
import SphereLib.Internal.Service.lean_service.T2_t2_zonal_ode
open SphereLib.Internal.Service.lean_service.T2Defs
open SphereLib.Internal.Service.lean_service.PODEDefs

/-! leaf PODE_po_rho_pow of blueprint PODE -/

namespace SphereLib.Internal.Service.lean_service.PODE_po_rho_pow

theorem main : SphereLib.Internal.Service.lean_service.PODEDefs.poRhoPow := by
  intro m y hy
  have hρ := SphereLib.Internal.Service.lean_service.T2_t2_zonal_ode.t2Rho_hasDeriv y hy
  have hρpos : 0 < SphereLib.Internal.Service.lean_service.T2Defs.t2Rho y := by
    rw [SphereLib.Internal.Service.lean_service.T2Defs.t2Rho, Real.sqrt_pos]
    rcases Set.mem_Ioo.mp hy with ⟨hlo, hhi⟩
    nlinarith
  have hρ2 : SphereLib.Internal.Service.lean_service.T2Defs.t2Rho y ^ 2 = 1 - y ^ 2 := by
    rw [SphereLib.Internal.Service.lean_service.T2Defs.t2Rho, Real.sq_sqrt]
    rcases Set.mem_Ioo.mp hy with ⟨hlo, hhi⟩
    nlinarith
  cases m with
  | zero =>
      simpa using (hasDerivAt_const y (1 : ℝ))
  | succ n =>
      have hpow :
          HasDerivAt (fun z : ℝ => SphereLib.Internal.Service.lean_service.T2Defs.t2Rho z ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * SphereLib.Internal.Service.lean_service.T2Defs.t2Rho y ^ n *
              (-y / SphereLib.Internal.Service.lean_service.T2Defs.t2Rho y)) y := by
        convert hρ.pow (n + 1) using 1 <;> simp
      have hcoef :
          (((n + 1 : ℕ) : ℝ) * SphereLib.Internal.Service.lean_service.T2Defs.t2Rho y ^ n *
              (-y / SphereLib.Internal.Service.lean_service.T2Defs.t2Rho y)) =
            -((n + 1 : ℕ) : ℝ) * y *
              SphereLib.Internal.Service.lean_service.T2Defs.t2Rho y ^ (n + 1) /
                (1 - y ^ 2) := by
        rw [← hρ2]
        field_simp [ne_of_gt hρpos]
        rw [pow_succ]
        ring
      exact hpow.congr_deriv hcoef


end SphereLib.Internal.Service.lean_service.PODE_po_rho_pow
