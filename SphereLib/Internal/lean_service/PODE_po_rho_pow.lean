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
import SphereLib.Internal.lean_service.T2Defs
import SphereLib.Internal.lean_service.PODEDefs
import SphereLib.Internal.lean_service.T2_t2_zonal_ode

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T2Defs
open SphereLib.Internal.lean_service.PODEDefs

/-! leaf PODE_po_rho_pow of blueprint PODE -/

namespace SphereLib.Internal.lean_service.PODE_po_rho_pow

theorem main : SphereLib.Internal.lean_service.PODEDefs.poRhoPow := by
  intro m y hy
  have hρ := SphereLib.Internal.lean_service.T2_t2_zonal_ode.t2Rho_hasDeriv y hy
  have hρpos : 0 < SphereLib.Internal.lean_service.T2Defs.t2Rho y := by
    rw [SphereLib.Internal.lean_service.T2Defs.t2Rho, Real.sqrt_pos]
    rcases Set.mem_Ioo.mp hy with ⟨hlo, hhi⟩
    nlinarith
  have hρ2 : SphereLib.Internal.lean_service.T2Defs.t2Rho y ^ 2 = 1 - y ^ 2 := by
    rw [SphereLib.Internal.lean_service.T2Defs.t2Rho, Real.sq_sqrt]
    rcases Set.mem_Ioo.mp hy with ⟨hlo, hhi⟩
    nlinarith
  cases m with
  | zero =>
      simpa using (hasDerivAt_const y (1 : ℝ))
  | succ n =>
      have hpow :
          HasDerivAt (fun z : ℝ => SphereLib.Internal.lean_service.T2Defs.t2Rho z ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * SphereLib.Internal.lean_service.T2Defs.t2Rho y ^ n *
              (-y / SphereLib.Internal.lean_service.T2Defs.t2Rho y)) y := by
        convert hρ.pow (n + 1) using 1 <;> simp
      have hcoef :
          (((n + 1 : ℕ) : ℝ) * SphereLib.Internal.lean_service.T2Defs.t2Rho y ^ n *
              (-y / SphereLib.Internal.lean_service.T2Defs.t2Rho y)) =
            -((n + 1 : ℕ) : ℝ) * y *
              SphereLib.Internal.lean_service.T2Defs.t2Rho y ^ (n + 1) /
                (1 - y ^ 2) := by
        rw [← hρ2]
        field_simp [ne_of_gt hρpos]
        rw [pow_succ]
        ring
      exact hpow.congr_deriv hcoef


end SphereLib.Internal.lean_service.PODE_po_rho_pow
