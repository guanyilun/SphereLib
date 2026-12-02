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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.PolyRecurrence`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence

theorem t2P_eval_shift (l : ℕ) (x : ℝ) :
    (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval x =
      Polynomial.aeval ((1 - x) / 2) (Polynomial.shiftedLegendre l) := by
  change (SphereLib.Slepian.legendrePoly l).eval x = _
  unfold SphereLib.Slepian.legendrePoly
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  have hx : (1 / 2 : ℝ) * (1 - x) = (1 - x) / 2 := by ring
  rw [hx, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rfl

theorem shiftedLegendre_zero_poly : Polynomial.shiftedLegendre 0 = (1 : Polynomial ℤ) := by
  ext k
  rw [Polynomial.coeff_shiftedLegendre]
  by_cases hk : k = 0
  · subst k
    norm_num
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    rw [Polynomial.coeff_one]
    simp [hk, Nat.choose_eq_zero_of_lt hkpos]

theorem shiftedLegendre_one_poly :
    Polynomial.shiftedLegendre 1 = (1 - 2 * Polynomial.X : Polynomial ℤ) := by
  ext k
  rw [Polynomial.coeff_shiftedLegendre]
  by_cases hk0 : k = 0
  · subst k
    norm_num [Polynomial.coeff_one, Polynomial.coeff_X]
  · by_cases hk1 : k = 1
    · subst k
      norm_num [Polynomial.coeff_one, Polynomial.coeff_X]
    · have hk : 1 < k := by omega
      rw [Polynomial.coeff_sub, Polynomial.coeff_one]
      simp [Polynomial.coeff_C_mul_X, hk0, hk, Nat.choose_eq_zero_of_lt hk]
      exact Polynomial.coeff_X_of_ne_one hk1

theorem t2P_eval_recurrence (l : ℕ) (x : ℝ) :
    ((l : ℝ) + 2) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P (l + 2)).eval x =
      (2 * (l : ℝ) + 3) * x *
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P (l + 1)).eval x -
        ((l : ℝ) + 1) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval x := by
  let y : ℝ := (1 - x) / 2
  have hrec := SphereLib.Legendre.shiftedLegendre_recurrence (l + 1) (by omega)
  have h := congrArg (Polynomial.aeval y) hrec
  have h2 : Polynomial.aeval y (2 : Polynomial ℤ) = (2 : ℝ) := by
    norm_num [Polynomial.aeval_def, Polynomial.eval₂_at_apply]
  have htmp :
      ((l + 1 + 1 : ℕ) : ℝ) * Polynomial.aeval y (Polynomial.shiftedLegendre (l + 1 + 1)) =
        ((2 * (l + 1) + 1 : ℕ) : ℝ) * (1 - 2 * y) *
            Polynomial.aeval y (Polynomial.shiftedLegendre (l + 1)) -
          ((l + 1 : ℕ) : ℝ) * Polynomial.aeval y (Polynomial.shiftedLegendre l) := by
    simpa [y, h2] using h
  have hval :
      ((l : ℝ) + 2) * Polynomial.aeval y (Polynomial.shiftedLegendre (l + 2)) =
        (2 * (l : ℝ) + 3) * (1 - 2 * y) *
            Polynomial.aeval y (Polynomial.shiftedLegendre (l + 1)) -
          ((l : ℝ) + 1) * Polynomial.aeval y (Polynomial.shiftedLegendre l) := by
    convert htmp using 1 <;> push_cast <;> ring
  rw [t2P_eval_shift, t2P_eval_shift, t2P_eval_shift]
  change ((l : ℝ) + 2) * Polynomial.aeval y (Polynomial.shiftedLegendre (l + 2)) =
    (2 * (l : ℝ) + 3) * x * Polynomial.aeval y (Polynomial.shiftedLegendre (l + 1)) -
      ((l : ℝ) + 1) * Polynomial.aeval y (Polynomial.shiftedLegendre l)
  have hx : 1 - 2 * y = x := by dsimp [y]; ring
  calc
    _ = (2 * (l : ℝ) + 3) * (1 - 2 * y) *
          Polynomial.aeval y (Polynomial.shiftedLegendre (l + 1)) -
        ((l : ℝ) + 1) * Polynomial.aeval y (Polynomial.shiftedLegendre l) := hval
    _ = (2 * (l : ℝ) + 3) * x *
          Polynomial.aeval y (Polynomial.shiftedLegendre (l + 1)) -
        ((l : ℝ) + 1) * Polynomial.aeval y (Polynomial.shiftedLegendre l) := by rw [hx]

theorem main :
    (∀ x : ℝ, (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P 0).eval x = 1) ∧
      (∀ x : ℝ, (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P 1).eval x = x) ∧
      ∀ (l : ℕ) (x : ℝ),
        ((l : ℝ) + 2) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P (l + 2)).eval x =
          (2 * (l : ℝ) + 3) * x *
              (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P (l + 1)).eval x -
            ((l : ℝ) + 1) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval x := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [t2P_eval_shift, shiftedLegendre_zero_poly]
    simp [Polynomial.aeval_def]
  · intro x
    rw [t2P_eval_shift, shiftedLegendre_one_poly]
    simp [Polynomial.aeval_def]
    <;> ring
  · exact t2P_eval_recurrence


end SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence
