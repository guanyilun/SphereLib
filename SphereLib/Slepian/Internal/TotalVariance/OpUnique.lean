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

/-! The proof of `TotalVariance.OpUnique`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.OpUnique

theorem t2_coeff_x_deriv2 (t : Polynomial ℝ) (n : ℕ) :
    (Polynomial.X * t.derivative.derivative).coeff n =
      (n : ℝ) * ((n + 1 : ℕ) : ℝ) * t.coeff (n + 1) := by
  cases n with
  | zero => simp
  | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      push_cast
      ring

theorem t2_coeff_x2_deriv2_zero (t : Polynomial ℝ) (n : ℕ)
    (hbelow : ∀ k ≤ n, t.coeff k = 0) :
    (Polynomial.X ^ 2 * t.derivative.derivative).coeff n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [Polynomial.coeff_X_pow_mul']
    | succ k =>
      have hidx : (k + 1) + 1 = k + 2 := by omega
      rw [hidx, Polynomial.coeff_X_pow_mul _ 2 k]
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      have hz := hbelow (k + 2) (by omega)
      simp [hz]

theorem t2_coeff_x_deriv_zero (t : Polynomial ℝ) (n : ℕ)
    (hbelow : ∀ k ≤ n, t.coeff k = 0) :
    (Polynomial.X * t.derivative).coeff n = 0 := by
  cases n with
  | zero => simp
  | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      have hz := hbelow (k + 1) (by omega)
      simp [hz]

theorem t2_coeff_deriv (t : Polynomial ℝ) (n : ℕ) :
    t.derivative.coeff n = ((n + 1 : ℕ) : ℝ) * t.coeff (n + 1) := by
  rw [Polynomial.coeff_derivative]
  push_cast
  ring

theorem t2_bottom_coefficient (m : ℕ) (lam : ℝ) (t : Polynomial ℝ) (n : ℕ)
    (hbelow : ∀ k ≤ n, t.coeff k = 0) :
    ((-(Polynomial.C (2 : ℝ) * (Polynomial.X * t.derivative.derivative)) -
       Polynomial.X ^ 2 * t.derivative.derivative -
       Polynomial.C (2 * (m : ℝ) + 2) * (Polynomial.X * t.derivative + t.derivative) +
       Polynomial.C lam * t).coeff n) =
      -2 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + (m : ℝ)) * t.coeff (n + 1) := by
  have hlow : t.coeff n = 0 := hbelow n le_rfl
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul]
  rw [t2_coeff_x_deriv2, t2_coeff_x2_deriv2_zero t n hbelow,
    t2_coeff_x_deriv_zero t n hbelow, t2_coeff_deriv, hlow]
  push_cast
  ring

theorem t2_no_root_solution (m : ℕ) (lam : ℝ) (p : Polynomial ℝ)
    (hp : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m p + Polynomial.C lam * p = 0)
    (hroot : p.eval 1 = 0) : p = 0 := by
  by_contra hp0
  let t : Polynomial ℝ := p.comp (Polynomial.X + Polynomial.C 1)
  have ht0 : t.coeff 0 = 0 := by
    dsimp [t]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp
    exact hroot
  have htne : t ≠ 0 := by
    dsimp [t]
    exact Polynomial.comp_X_add_C_ne_zero_iff.mpr hp0
  have hjne : t.natTrailingDegree ≠ 0 :=
    Polynomial.natTrailingDegree_ne_zero.mpr ⟨htne, ht0⟩
  have hjpos : 0 < t.natTrailingDegree := Nat.pos_of_ne_zero hjne
  let n : ℕ := t.natTrailingDegree - 1
  have hn : n + 1 = t.natTrailingDegree := by
    dsimp [n]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hjne)
  have hbelow : ∀ k ≤ n, t.coeff k = 0 := by
    intro k hk
    apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
    rw [← hn]
    omega
  have ha : t.coeff (n + 1) ≠ 0 := by
    rw [hn]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr htne
  have hcomp :
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m p + Polynomial.C lam * p).comp
        (Polynomial.X + Polynomial.C 1) = 0 := by
    have hc := congrArg (fun s : Polynomial ℝ => s.comp (Polynomial.X + Polynomial.C 1)) hp
    simpa using hc
  have htrans :
      (-(Polynomial.C (2 : ℝ) * (Polynomial.X * t.derivative.derivative)) -
       Polynomial.X ^ 2 * t.derivative.derivative -
       Polynomial.C (2 * (m : ℝ) + 2) * (Polynomial.X * t.derivative + t.derivative) +
       Polynomial.C lam * t) = 0 := by
    have hraw :
      (1 - (Polynomial.X + Polynomial.C 1) ^ 2) * t.derivative.derivative -
       Polynomial.C (2 * (m : ℝ) + 2) * (Polynomial.X + Polynomial.C 1) * t.derivative +
       Polynomial.C lam * t = 0 := by
      simpa [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op, t,
        Polynomial.derivative_comp] using hcomp
    have hC1 : Polynomial.C (1 : ℝ) = (1 : Polynomial ℝ) := Polynomial.C_1
    have hC2 : Polynomial.C (2 : ℝ) = (2 : Polynomial ℝ) := by
      simpa using (Polynomial.C_eq_natCast (2 : ℕ))
    calc
      _ = (1 - (Polynomial.X + Polynomial.C 1) ^ 2) * t.derivative.derivative -
        Polynomial.C (2 * (m : ℝ) + 2) * (Polynomial.X + Polynomial.C 1) * t.derivative +
        Polynomial.C lam * t := by
          rw [hC1, hC2]
          ring
      _ = 0 := hraw
  have hcoef := congrArg (fun s : Polynomial ℝ => s.coeff n) htrans
  rw [t2_bottom_coefficient m lam t n hbelow] at hcoef
  have hc : -2 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + (m : ℝ)) ≠ 0 := by
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + (m : ℝ) := by positivity
    positivity
  exact (mul_ne_zero hc ha) hcoef

theorem main (m : ℕ) (lam : ℝ) (p q : Polynomial ℝ)
    (hp : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m p + Polynomial.C lam * p = 0)
    (hq : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m q + Polynomial.C lam * q = 0)
    (heval : p.eval 1 = q.eval 1) : p = q := by
  have hdiff : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m (p - q) +
      Polynomial.C lam * (p - q) = 0 := by
    have hlin : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m (p - q) +
        Polynomial.C lam * (p - q) =
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m p + Polynomial.C lam * p) -
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m q + Polynomial.C lam * q) := by
      simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op, Polynomial.derivative_sub]
      ring
    rw [hlin, hp, hq]
    simp
  have hevaldiff : (p - q).eval 1 = 0 := by
    simp [Polynomial.eval_sub, heval]
  have hzero := t2_no_root_solution m lam (p - q) hdiff hevaldiff
  exact sub_eq_zero.mp hzero


end SphereLib.Slepian.Internal.TotalVariance.OpUnique
