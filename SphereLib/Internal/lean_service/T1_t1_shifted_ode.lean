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

/-! leaf T1_t1_shifted_ode of blueprint T1 -/

namespace SphereLib.Internal.lean_service.T1_t1_shifted_ode

theorem main : ∀ (q : Polynomial ℝ) (a : ℝ),
    (∀ k : ℕ, ((k : ℝ) + 1) ^ 2 * q.coeff (k + 1) +
      (a - (k : ℝ) * ((k : ℝ) + 1)) * q.coeff k = 0) →
    Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative q) +
      Polynomial.C a * q = 0 := by
  intro q a h
  apply Polynomial.ext
  intro n
  have hX2 : (Polynomial.X ^ 2 * Polynomial.derivative q).coeff (n + 1) =
      (n : ℝ) * q.coeff n := by
    cases n with
    | zero =>
        rw [show Polynomial.X ^ 2 * Polynomial.derivative q =
          Polynomial.X * (Polynomial.X * Polynomial.derivative q) by ring]
        rw [Polynomial.coeff_X_mul]
        simp [Polynomial.coeff_X_mul_zero]
    | succ n =>
        rw [show Polynomial.X ^ 2 * Polynomial.derivative q =
          Polynomial.X * (Polynomial.X * Polynomial.derivative q) by ring]
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
          Polynomial.coeff_derivative]
        have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
        rw [hc]
        exact mul_comm (q.coeff (n + 1)) ((n : ℝ) + 1)
  have hinner : (Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative q).coeff (n + 1) =
      ((n : ℝ) + 1) * q.coeff (n + 1) - (n : ℝ) * q.coeff n := by
    rw [show Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative q =
      Polynomial.X * Polynomial.derivative q - Polynomial.X ^ 2 * Polynomial.derivative q by ring]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hX2]
    congr 1
    exact mul_comm (q.coeff (n + 1)) ((n : ℝ) + 1)
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, hinner,
    Polynomial.coeff_zero]
  have hk := h n
  linear_combination hk


end SphereLib.Internal.lean_service.T1_t1_shifted_ode
