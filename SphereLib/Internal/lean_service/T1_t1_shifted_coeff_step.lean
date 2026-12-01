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

/-! leaf T1_t1_shifted_coeff_step of blueprint T1 -/

namespace SphereLib.Internal.lean_service.T1_t1_shifted_coeff_step

private theorem t1Shifted_coeff_formula (l j : ℕ) :
    (SphereLib.Internal.lean_service.T1Defs.t1Shifted l).coeff j =
      (-1 : ℝ) ^ j * (l.choose j : ℝ) * ((l + j).choose l : ℝ) := by
  unfold SphereLib.Internal.lean_service.T1Defs.t1Shifted
  rw [Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
  simp

private theorem t1_shifted_binomial_step (l j : ℕ) (hj : j < l) :
    ((j + 1 : ℕ) : ℝ) ^ 2 * (l.choose (j + 1) : ℝ) * ((l + (j + 1)).choose l : ℝ) =
      (((l : ℝ) - j) * ((l : ℝ) + j + 1)) * (l.choose j : ℝ) * ((l + j).choose l : ℝ) := by
  have h1 : (j + 1) * l.choose (j + 1) = (l - j) * l.choose j := by
    have h := Nat.choose_succ_right_eq l j
    simpa [Nat.add_sub_cancel_left, mul_comm] using h
  have h2 : (j + 1) * (l + (j + 1)).choose l = (l + j + 1) * (l + j).choose l := by
    have h := Nat.choose_mul_succ_eq (l + j) l
    have hn : l + j + 1 - l = j + 1 := by omega
    rw [hn] at h
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_comm] using h.symm
  have h1R : ((j : ℝ) + 1) * (l.choose (j + 1) : ℝ) =
      ((l : ℝ) - j) * (l.choose j : ℝ) := by
    have hc := congrArg (fun z : ℕ => (z : ℝ)) h1
    push_cast at hc
    rw [Nat.cast_sub (by omega : j ≤ l)] at hc
    simpa only [Nat.cast_add, Nat.cast_one] using hc
  have h2R : ((j : ℝ) + 1) * ((l + (j + 1)).choose l : ℝ) =
      ((l : ℝ) + j + 1) * ((l + j).choose l : ℝ) := by
    have hc := congrArg (fun z : ℕ => (z : ℝ)) h2
    push_cast at hc
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc
  calc
    ((j + 1 : ℕ) : ℝ) ^ 2 * (l.choose (j + 1) : ℝ) * ((l + (j + 1)).choose l : ℝ) =
        ((((j : ℝ) + 1) * (l.choose (j + 1) : ℝ)) *
          (((j : ℝ) + 1) * ((l + (j + 1)).choose l : ℝ))) := by push_cast; ring
    _ = (((l : ℝ) - j) * (l.choose j : ℝ)) *
          (((l : ℝ) + j + 1) * ((l + j).choose l : ℝ)) := by rw [h1R, h2R]
    _ = (((l : ℝ) - j) * ((l : ℝ) + j + 1)) * (l.choose j : ℝ) * ((l + j).choose l : ℝ) := by ring

theorem main : ∀ (l k : ℕ),
    ((k : ℝ) + 1) ^ 2 * (SphereLib.Internal.lean_service.T1Defs.t1Shifted l).coeff (k + 1) +
      ((l : ℝ) * ((l : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) *
        (SphereLib.Internal.lean_service.T1Defs.t1Shifted l).coeff k = 0 := by
  intro l k
  by_cases hk : k < l
  · rw [t1Shifted_coeff_formula, t1Shifted_coeff_formula]
    have hstep := t1_shifted_binomial_step l k hk
    have hfac : (l : ℝ) * ((l : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1) =
        ((l : ℝ) - k) * ((l : ℝ) + k + 1) := by ring
    rw [hfac]
    have hp : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by
      rw [pow_succ]
      norm_num
    have hfirst : ((k : ℝ) + 1) ^ 2 *
        ((-1 : ℝ) ^ (k + 1) * (l.choose (k + 1) : ℝ) * ((l + (k + 1)).choose l : ℝ)) =
        -(((l : ℝ) - k) * ((l : ℝ) + k + 1) *
          ((-1 : ℝ) ^ k * (l.choose k : ℝ) * ((l + k).choose l : ℝ))) := by
      rw [hp]
      calc
        _ = -((-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ 2 *
            (l.choose (k + 1) : ℝ) * ((l + (k + 1)).choose l : ℝ))) := by push_cast; ring
        _ = -((-1 : ℝ) ^ k * (((l : ℝ) - k) * ((l : ℝ) + k + 1) *
            (l.choose k : ℝ) * ((l + k).choose l : ℝ))) := by rw [hstep]
        _ = _ := by ring
    rw [hfirst]
    ring
  · by_cases hEq : k = l
    · subst k
      rw [t1Shifted_coeff_formula, t1Shifted_coeff_formula]
      simp [Nat.choose_eq_zero_of_lt (by omega : l < l + 1)]
    · have hlk : l < k := by omega
      rw [t1Shifted_coeff_formula, t1Shifted_coeff_formula]
      simp [Nat.choose_eq_zero_of_lt hlk,
        Nat.choose_eq_zero_of_lt (by omega : l < k + 1)]


end SphereLib.Internal.lean_service.T1_t1_shifted_coeff_step
