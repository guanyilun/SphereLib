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
import SphereLib.Slepian.Internal.SpectrumInUnit.Defs
import SphereLib.Slepian.Internal.SpectrumInUnit.ShiftedPolyOrthog
import SphereLib.Slepian.Internal.SpectrumInUnit.WeightBoundary

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.SpectrumInUnit.Defs

/-! The proof of `SpectrumInUnit.Ibp`. -/

namespace SphereLib.Slepian.Internal.SpectrumInUnit.Ibp

theorem ibp_iter_general : ∀ (n : ℕ) (a b : ℝ) (u v : Polynomial ℝ),
    (∀ j < n, (Polynomial.derivative^[j] v).eval a = 0 ∧
      (Polynomial.derivative^[j] v).eval b = 0) →
    (∫ x in a..b, (Polynomial.derivative^[n] u).eval x * v.eval x) =
      (-1 : ℝ) ^ n * ∫ x in a..b, u.eval x * (Polynomial.derivative^[n] v).eval x := by
  intro n
  induction n with
  | zero =>
      intro a b u v hv
      simp
  | succ n ih =>
      intro a b u v hv
      have hparts :
          (∫ x in a..b, (Polynomial.derivative^[n] u).eval x *
              (Polynomial.derivative v).eval x) =
            (Polynomial.derivative^[n] u).eval b * v.eval b -
              (Polynomial.derivative^[n] u).eval a * v.eval a -
                ∫ x in a..b, (Polynomial.derivative^[Nat.succ n] u).eval x * v.eval x := by
        refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (u := fun x => (Polynomial.derivative^[n] u).eval x)
          (u' := fun x => (Polynomial.derivative^[Nat.succ n] u).eval x)
          (v := fun x => v.eval x)
          (v' := fun x => (Polynomial.derivative v).eval x)
          (a := a) (b := b) ?_ ?_ ?_ ?_
        · intro x _hx
          have hh := Polynomial.hasDerivAt (Polynomial.derivative^[n] u) x
          convert hh using 1
          rw [Function.iterate_succ_apply']
        · intro x _hx
          exact Polynomial.hasDerivAt v x
        · exact Continuous.intervalIntegrable (Polynomial.differentiable _).continuous a b
        · exact Continuous.intervalIntegrable (Polynomial.differentiable _).continuous a b
      have hbound :
          (Polynomial.derivative^[n] u).eval b * v.eval b -
              (Polynomial.derivative^[n] u).eval a * v.eval a = 0 := by
        have h0 := hv 0 (Nat.zero_lt_succ n)
        have h0' : v.eval a = 0 ∧ v.eval b = 0 := by
          simpa using h0
        rw [h0'.2, h0'.1]
        ring
      have hparts' :
          (∫ x in a..b, (Polynomial.derivative^[n] u).eval x *
              (Polynomial.derivative v).eval x) =
            - ∫ x in a..b, (Polynomial.derivative^[Nat.succ n] u).eval x * v.eval x := by
        linarith [hparts, hbound]
      have hih := ih a b u (Polynomial.derivative v) (by
        intro j hj
        have hjv := hv (j + 1) (Nat.succ_lt_succ hj)
        simpa only [← Function.iterate_succ_apply] using hjv)
      calc
        (∫ x in a..b, (Polynomial.derivative^[Nat.succ n] u).eval x * v.eval x) =
            - ∫ x in a..b, (Polynomial.derivative^[n] u).eval x *
              (Polynomial.derivative v).eval x := by
                linarith [hparts']
        _ = - ((-1 : ℝ) ^ n *
              ∫ x in a..b, u.eval x *
                (Polynomial.derivative^[n] (Polynomial.derivative v)).eval x) := by
                rw [hih]
        _ = (-1 : ℝ) ^ Nat.succ n *
              ∫ x in a..b, u.eval x *
                (Polynomial.derivative^[Nat.succ n] v).eval x := by
                rw [← Function.iterate_succ_apply]
                rw [pow_succ]
                ring

theorem main : ∀ (m : ℕ) (u v : Polynomial ℝ)
    (hv : ∀ j < m, (Polynomial.derivative^[j] v).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] v).eval 1 = 0),
    (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[m] u).eval x * v.eval x) =
      (-1 : ℝ) ^ m * ∫ x in (-1 : ℝ)..1, u.eval x * (Polynomial.derivative^[m] v).eval x := by
  intro m u v hv
  exact ibp_iter_general m (-1) 1 u v hv


end SphereLib.Slepian.Internal.SpectrumInUnit.Ibp
