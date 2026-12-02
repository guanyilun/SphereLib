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
import SphereLib.Slepian.Internal.BulkVariance.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.PolynomialOde`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.PolynomialOde

noncomputable def t3shiftedReal (l : ℕ) : Polynomial ℝ :=
  (Polynomial.shiftedLegendre l).map (Int.castRingHom ℝ)

theorem t3shiftedReal_coeff (l j : ℕ) :
    (t3shiftedReal l).coeff j = (-1 : ℝ) ^ j * (l.choose j : ℝ) * ((l + j).choose l : ℝ) := by
  unfold t3shiftedReal
  rw [Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
  simp

theorem t3shiftedODE_coeff (p : Polynomial ℝ) (c : ℝ) (j : ℕ) :
    (Polynomial.X * (Polynomial.C 1 - Polynomial.X) * p.derivative.derivative +
        (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X) * p.derivative + Polynomial.C c * p).coeff j =
      ((j + 1 : ℕ) : ℝ) ^ 2 * p.coeff (j + 1) +
        (c - (j : ℝ) * ((j : ℝ) + 1)) * p.coeff j := by
  have heq : Polynomial.X * (Polynomial.C 1 - Polynomial.X) * p.derivative.derivative +
        (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X) * p.derivative + Polynomial.C c * p =
      Polynomial.X * p.derivative.derivative - Polynomial.X ^ 2 * p.derivative.derivative +
        p.derivative - Polynomial.C 2 * (Polynomial.X * p.derivative) + Polynomial.C c * p := by
    simp only [Polynomial.C_1]
    ring
  rw [heq]
  cases j with
  | zero =>
      simp [Polynomial.coeff_X_pow_mul', Polynomial.coeff_derivative]
  | succ j =>
      cases j with
      | zero =>
          simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_derivative]
          ring
      | succ j =>
          simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul,
            Polynomial.coeff_derivative]
          push_cast
          ring

theorem t3shifted_binomial_step (l j : ℕ) (hj : j < l) :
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

theorem t3shiftedReal_ode (l : ℕ) :
    Polynomial.X * (Polynomial.C 1 - Polynomial.X) * (t3shiftedReal l).derivative.derivative +
        (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X) * (t3shiftedReal l).derivative +
        Polynomial.C ((l : ℝ) * ((l : ℝ) + 1)) * t3shiftedReal l = 0 := by
  apply Polynomial.ext
  intro j
  rw [t3shiftedODE_coeff, Polynomial.coeff_zero]
  by_cases hj : j < l
  · rw [t3shiftedReal_coeff, t3shiftedReal_coeff]
    have hstep := t3shifted_binomial_step l j hj
    have hfac : (l : ℝ) * ((l : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1) =
        ((l : ℝ) - j) * ((l : ℝ) + j + 1) := by ring
    rw [hfac]
    have hp : (-1 : ℝ) ^ (j + 1) = -(-1 : ℝ) ^ j := by
      rw [pow_succ]
      norm_num
    have hfirst : ((j + 1 : ℕ) : ℝ) ^ 2 *
        ((-1 : ℝ) ^ (j + 1) * (l.choose (j + 1) : ℝ) * ((l + (j + 1)).choose l : ℝ)) =
        -(((l : ℝ) - j) * ((l : ℝ) + j + 1) *
          ((-1 : ℝ) ^ j * (l.choose j : ℝ) * ((l + j).choose l : ℝ))) := by
      rw [hp]
      calc
        _ = -((-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) ^ 2 *
            (l.choose (j + 1) : ℝ) * ((l + (j + 1)).choose l : ℝ))) := by ring
        _ = -((-1 : ℝ) ^ j * (((l : ℝ) - j) * ((l : ℝ) + j + 1) *
            (l.choose j : ℝ) * ((l + j).choose l : ℝ))) := by rw [hstep]
        _ = _ := by ring
    rw [hfirst]
    ring
  · by_cases hEq : j = l
    · subst j
      rw [t3shiftedReal_coeff, t3shiftedReal_coeff]
      simp [Nat.choose_eq_zero_of_lt (by omega : l < l + 1)]
    · have hlj : l < j := by omega
      rw [t3shiftedReal_coeff, t3shiftedReal_coeff]
      simp [Nat.choose_eq_zero_of_lt hlj, Nat.choose_eq_zero_of_lt (by omega : l < j + 1)]

theorem t3legendrePoly_ode (l : ℕ) :
    (Polynomial.C 1 - Polynomial.X ^ 2) * (SphereLib.Slepian.legendrePoly l).derivative.derivative -
        Polynomial.C 2 * Polynomial.X * (SphereLib.Slepian.legendrePoly l).derivative +
        Polynomial.C ((l : ℝ) * ((l : ℝ) + 1)) * SphereLib.Slepian.legendrePoly l = 0 := by
  let q : Polynomial ℝ := t3shiftedReal l
  let a : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hp : SphereLib.Slepian.legendrePoly l = q.comp a := by
    rfl
  have ha : a.derivative = Polynomial.C (-1 / 2 : ℝ) := by
    dsimp [a]
    simp
    norm_num [Polynomial.C_neg]
  have hq : Polynomial.X * (Polynomial.C 1 - Polynomial.X) * q.derivative.derivative +
      (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X) * q.derivative +
      Polynomial.C ((l : ℝ) * ((l : ℝ) + 1)) * q = 0 := t3shiftedReal_ode l
  have hcomp : a * (Polynomial.C 1 - a) * q.derivative.derivative.comp a +
      (Polynomial.C 1 - Polynomial.C 2 * a) * q.derivative.comp a +
      Polynomial.C ((l : ℝ) * ((l : ℝ) + 1)) * (q.comp a) = 0 := by
    simpa only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.zero_comp] using
      congrArg (fun z : Polynomial ℝ => z.comp a) hq
  have hP1 : (SphereLib.Slepian.legendrePoly l).derivative =
      Polynomial.C (-1 / 2 : ℝ) * q.derivative.comp a := by
    rw [hp, Polynomial.derivative_comp, ha]
  have hP2 : (SphereLib.Slepian.legendrePoly l).derivative.derivative =
      Polynomial.C (1 / 4 : ℝ) * q.derivative.derivative.comp a := by
    rw [hp]
    calc
      (q.comp a).derivative.derivative =
          (a.derivative * q.derivative.comp a).derivative := by
            rw [Polynomial.derivative_comp]
      _ = Polynomial.C (1 / 4 : ℝ) * q.derivative.derivative.comp a := by
            rw [Polynomial.derivative_mul, Polynomial.derivative_comp, ha]
            simp only [Polynomial.derivative_C, zero_mul, zero_add]
            rw [← mul_assoc, ← Polynomial.C_mul]
            norm_num
  have hhalf : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ) = Polynomial.C (1 / 4 : ℝ) := by
    rw [← Polynomial.C_mul]
    norm_num
  have htwo : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = Polynomial.C 1 := by
    rw [← Polynomial.C_add]
    norm_num
  have hAcomp : Polynomial.C 1 - a = Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 1 + Polynomial.X) := by
    dsimp [a]
    rw [Polynomial.C_1]
    calc
      Polynomial.C 1 - Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) =
          (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ)) -
            Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) := by rw [htwo]
      _ = Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 1 + Polynomial.X) := by
        simp only [Polynomial.C_1]
        ring
  have hA : a * (Polynomial.C 1 - a) = Polynomial.C (1 / 4 : ℝ) *
      (Polynomial.C 1 - Polynomial.X ^ 2) := by
    rw [hAcomp]
    dsimp [a]
    calc
      Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) *
          (Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 1 + Polynomial.X)) =
          (Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ)) *
            ((1 - Polynomial.X) * (Polynomial.C 1 + Polynomial.X)) := by ring
      _ = Polynomial.C (1 / 4 : ℝ) * ((1 - Polynomial.X) * (Polynomial.C 1 + Polynomial.X)) := by rw [hhalf]
      _ = Polynomial.C (1 / 4 : ℝ) * (Polynomial.C 1 - Polynomial.X ^ 2) := by
        congr 1
        rw [Polynomial.C_1]
        ring
  have hprod : Polynomial.C 2 * Polynomial.C (1 / 2 : ℝ) = Polynomial.C 1 := by
    rw [← Polynomial.C_mul]
    norm_num
  have hB : Polynomial.C 1 - Polynomial.C 2 * a = Polynomial.X := by
    dsimp [a]
    calc
      Polynomial.C 1 - Polynomial.C 2 * (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) =
          Polynomial.C 1 - (Polynomial.C 2 * Polynomial.C (1 / 2 : ℝ)) * (1 - Polynomial.X) := by ring
      _ = Polynomial.C 1 - Polynomial.C 1 * (1 - Polynomial.X) := by rw [hprod]
      _ = Polynomial.X := by simp [Polynomial.C_1]
  have hmul4 : Polynomial.C (1 / 4 : ℝ) * Polynomial.C 4 = Polynomial.C 1 := by
    rw [← Polynomial.C_mul]
    norm_num
  have hmul2 : Polynomial.C (-2 : ℝ) * Polynomial.C (-1 / 2 : ℝ) = Polynomial.C 1 := by
    rw [← Polynomial.C_mul]
    norm_num
  have hq2 : q.derivative.derivative.comp a = Polynomial.C 4 *
      (SphereLib.Slepian.legendrePoly l).derivative.derivative := by
    calc
      q.derivative.derivative.comp a = Polynomial.C 1 * q.derivative.derivative.comp a := by simp
      _ = (Polynomial.C 4 * Polynomial.C (1 / 4 : ℝ)) * q.derivative.derivative.comp a := by rw [← hmul4]; ring
      _ = Polynomial.C 4 * (Polynomial.C (1 / 4 : ℝ) * q.derivative.derivative.comp a) := by ring
      _ = Polynomial.C 4 * (SphereLib.Slepian.legendrePoly l).derivative.derivative := by rw [hP2]
  have hq1 : q.derivative.comp a = Polynomial.C (-2 : ℝ) *
      (SphereLib.Slepian.legendrePoly l).derivative := by
    calc
      q.derivative.comp a = Polynomial.C 1 * q.derivative.comp a := by simp
      _ = (Polynomial.C (-2 : ℝ) * Polynomial.C (-1 / 2 : ℝ)) * q.derivative.comp a := by rw [← hmul2]
      _ = Polynomial.C (-2 : ℝ) * (Polynomial.C (-1 / 2 : ℝ) * q.derivative.comp a) := by ring
      _ = Polynomial.C (-2 : ℝ) * (SphereLib.Slepian.legendrePoly l).derivative := by rw [← hP1]
  rw [hA, hB, hq2, hq1, hp] at hcomp
  have hfactor1 : Polynomial.C (1 / 4 : ℝ) *
      (Polynomial.C 4 * (SphereLib.Slepian.legendrePoly l).derivative.derivative) =
      (SphereLib.Slepian.legendrePoly l).derivative.derivative := by
    rw [← mul_assoc, hmul4, Polynomial.C_1, one_mul]
  have hfactor2 : Polynomial.X * (Polynomial.C (-2 : ℝ) *
      (SphereLib.Slepian.legendrePoly l).derivative) =
      -Polynomial.C 2 * Polynomial.X * (SphereLib.Slepian.legendrePoly l).derivative := by
    norm_num [Polynomial.C_neg]
    ring
  have hterm1 : Polynomial.C (1 / 4 : ℝ) * (Polynomial.C 1 - Polynomial.X ^ 2) *
      (Polynomial.C 4 * (SphereLib.Slepian.legendrePoly l).derivative.derivative) =
      (Polynomial.C 1 - Polynomial.X ^ 2) *
        (SphereLib.Slepian.legendrePoly l).derivative.derivative := by
    calc
      _ = (Polynomial.C 1 - Polynomial.X ^ 2) *
          (Polynomial.C (1 / 4 : ℝ) * (Polynomial.C 4 *
            (SphereLib.Slepian.legendrePoly l).derivative.derivative)) := by ring
      _ = _ := by rw [hfactor1]
  calc
    (Polynomial.C 1 - Polynomial.X ^ 2) * (SphereLib.Slepian.legendrePoly l).derivative.derivative -
        Polynomial.C 2 * Polynomial.X * (SphereLib.Slepian.legendrePoly l).derivative +
        Polynomial.C ((l : ℝ) * ((l : ℝ) + 1)) * SphereLib.Slepian.legendrePoly l =
      Polynomial.C (1 / 4 : ℝ) * (Polynomial.C 1 - Polynomial.X ^ 2) *
          (Polynomial.C 4 * (SphereLib.Slepian.legendrePoly l).derivative.derivative) +
        Polynomial.X * (Polynomial.C (-2 : ℝ) * (SphereLib.Slepian.legendrePoly l).derivative) +
        Polynomial.C ((l : ℝ) * ((l : ℝ) + 1)) * SphereLib.Slepian.legendrePoly l := by
          rw [← hterm1, hfactor2]
          ring
    _ = 0 := hcomp

theorem main : ∀ l : ℕ, t3polyODE l 0 := by
  intro l
  simpa [t3polyODE, t3P, Function.iterate_zero, Polynomial.C_1] using t3legendrePoly_ode l


end SphereLib.Slepian.Internal.BulkVariance.PolynomialOde
