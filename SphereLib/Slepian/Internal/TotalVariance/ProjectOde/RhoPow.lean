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
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs
import SphereLib.Slepian.Internal.TotalVariance.ZonalOde

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! The proof of `TotalVariance.ProjectOde.RhoPow`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOde.RhoPow

theorem main : SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs.poRhoPow := by
  intro m y hy
  have hρ := SphereLib.Slepian.Internal.TotalVariance.ZonalOde.t2Rho_hasDeriv y hy
  have hρpos : 0 < SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y := by
    rw [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho, Real.sqrt_pos]
    rcases Set.mem_Ioo.mp hy with ⟨hlo, hhi⟩
    nlinarith
  have hρ2 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ 2 = 1 - y ^ 2 := by
    rw [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho, Real.sq_sqrt]
    rcases Set.mem_Ioo.mp hy with ⟨hlo, hhi⟩
    nlinarith
  cases m with
  | zero =>
      simpa using (hasDerivAt_const y (1 : ℝ))
  | succ n =>
      have hpow :
          HasDerivAt (fun z : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho z ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ n *
              (-y / SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y)) y := by
        convert hρ.pow (n + 1) using 1 <;> simp
      have hcoef :
          (((n + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ n *
              (-y / SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y)) =
            -((n + 1 : ℕ) : ℝ) * y *
              SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ (n + 1) /
                (1 - y ^ 2) := by
        rw [← hρ2]
        field_simp [ne_of_gt hρpos]
        rw [pow_succ]
        ring
      exact hpow.congr_deriv hcoef


end SphereLib.Slepian.Internal.TotalVariance.ProjectOde.RhoPow
