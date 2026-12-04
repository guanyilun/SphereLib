import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T2Defs
import SphereLib.Internal.Service.lean_service.H2FDefs
open SphereLib.Internal.Service.lean_service.T2Defs
open SphereLib.Internal.Service.lean_service.H2FDefs

/-! leaf H2F_h2f_finite_limit of blueprint H2F -/

namespace SphereLib.Internal.Service.lean_service.H2F_h2f_finite_limit

theorem main : h2fFiniteLimit := by
  intro T
  have hcont : Continuous (fun ε : ℝ => ∫ u in (0:ℝ)..1,
      Complex.exp (-((ε:ℂ) + Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hzero := (hcont.continuousAt (x := (0:ℝ))).tendsto
  have hwithin := hzero.mono_left
    (nhdsWithin_le_nhds : nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0)
  have hval : (∫ u in (0:ℝ)..1,
      Complex.exp (-((0:ℂ) + Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) =
      ∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2) := by
    congr 1
    funext u
    congr 1
    ring
  rw [← hval]
  exact hwithin


end SphereLib.Internal.Service.lean_service.H2F_h2f_finite_limit
