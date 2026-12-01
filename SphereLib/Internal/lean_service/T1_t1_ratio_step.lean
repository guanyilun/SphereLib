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
import SphereLib.Internal.lean_service.T1Defs

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T1Defs

/-! leaf T1_t1_ratio_step of blueprint T1 -/

namespace SphereLib.Internal.lean_service.T1_t1_ratio_step

theorem main : ∀ (l m : ℕ), m < l →
    SphereLib.Internal.lean_service.T1Defs.t1Ratio l (m + 1) * SphereLib.Internal.lean_service.T1Defs.t1Lambda l m = SphereLib.Internal.lean_service.T1Defs.t1Ratio l m := by
  intro l m hml
  have hsub : l - m = (l - (m + 1)) + 1 := by omega
  have hden : l + (m + 1) = (l + m) + 1 := by omega
  unfold SphereLib.Internal.lean_service.T1Defs.t1Ratio
    SphereLib.Internal.lean_service.T1Defs.t1Lambda
  rw [hsub, hden, Nat.factorial_succ, Nat.factorial_succ]
  have hcast : (↑(l - (m + 1) + 1) : ℝ) = (l : ℝ) - (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : m + 1 ≤ l)]
    push_cast
    ring
  have hcast' : (↑(l - (m + 1)) : ℝ) + 1 = (l : ℝ) - (m : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hcast
  push_cast
  rw [hcast']
  field_simp
  <;> ring


end SphereLib.Internal.lean_service.T1_t1_ratio_step
