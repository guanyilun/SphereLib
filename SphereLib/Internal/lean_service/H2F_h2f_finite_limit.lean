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
import SphereLib.Internal.lean_service.H2FDefs

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T2Defs
open SphereLib.Internal.lean_service.H2FDefs

/-! leaf H2F_h2f_finite_limit of blueprint H2F -/

namespace SphereLib.Internal.lean_service.H2F_h2f_finite_limit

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


end SphereLib.Internal.lean_service.H2F_h2f_finite_limit
