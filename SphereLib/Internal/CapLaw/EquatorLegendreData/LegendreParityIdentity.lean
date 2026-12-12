import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.EquatorLegendreData.Defs
import SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.EquatorLegendreData.Defs

/-! leaf H3EV_ev_parity of blueprint H3EV -/

namespace SphereLib.Internal.CapLaw.EquatorLegendreData.LegendreParityIdentity

lemma h3ev_iterate_derivative_comp_neg_X (p : Polynomial ℝ) (n : ℕ) :
    Polynomial.derivative^[n] (p.comp (-Polynomial.X)) =
      Polynomial.C ((-1 : ℝ) ^ n) * (Polynomial.derivative^[n] p).comp (-Polynomial.X) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
      simp [ih (Polynomial.derivative p), Polynomial.derivative_comp, pow_succ]

lemma h3ev_iterate_derivative_C_mul (c : ℝ) (p : Polynomial ℝ) (n : ℕ) :
    Polynomial.derivative^[n] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[n] p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih => simp

lemma h3ev_legendre_comp_neg (l : ℕ) :
    (SphereLib.Slepian.legendrePoly l).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ l) * SphereLib.Slepian.legendrePoly l := by
  apply Polynomial.funext
  intro x
  have hleft := SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.h0_legendre_affine_eval l ((1 + x) / 2)
  have hright := SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.h0_legendre_affine_eval l ((1 - x) / 2)
  have hleft' : (SphereLib.Slepian.legendrePoly l).eval (-x) =
      Polynomial.aeval ((1 + x) / 2) (Polynomial.shiftedLegendre l) := by
    simpa only [show (1 : ℝ) - 2 * ((1 + x) / 2) = -x by ring] using hleft
  have hright' : (SphereLib.Slepian.legendrePoly l).eval x =
      Polynomial.aeval ((1 - x) / 2) (Polynomial.shiftedLegendre l) := by
    simpa only [show (1 : ℝ) - 2 * ((1 - x) / 2) = x by ring] using hright
  have hs := Polynomial.shiftedLegendre_eval_symm l ((1 + x) / 2 : ℝ)
  have hs' : Polynomial.aeval ((1 + x) / 2) (Polynomial.shiftedLegendre l) =
      (-1 : ℝ) ^ l * Polynomial.aeval ((1 - x) / 2) (Polynomial.shiftedLegendre l) := by
    simpa only [show (1 : ℝ) - (1 + x) / 2 = (1 - x) / 2 by ring] using hs
  simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp] using
    calc
      (SphereLib.Slepian.legendrePoly l).eval (-x) =
          Polynomial.aeval ((1 + x) / 2) (Polynomial.shiftedLegendre l) := hleft'
      _ = (-1 : ℝ) ^ l * Polynomial.aeval ((1 - x) / 2) (Polynomial.shiftedLegendre l) := hs'
      _ = (-1 : ℝ) ^ l * (SphereLib.Slepian.legendrePoly l).eval x := by rw [hright']

lemma h3ev_derivative_parity (l m : ℕ) (x : ℝ) (hm : m ≤ l) :
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (-x) =
      (-1 : ℝ) ^ (l - m) * (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x := by
  have hcomp : (SphereLib.Slepian.legendrePoly l).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ l) * SphereLib.Slepian.legendrePoly l :=
    h3ev_legendre_comp_neg l
  have hderiv : Polynomial.C ((-1 : ℝ) ^ m) *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ l) *
      Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l) := by
    simpa only [h3ev_iterate_derivative_comp_neg_X, h3ev_iterate_derivative_C_mul] using
      congrArg (fun q : Polynomial ℝ => Polynomial.derivative^[m] q) hcomp
  have hev : (-1 : ℝ) ^ m *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (-x) =
      (-1 : ℝ) ^ l *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x := by
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp] using
      congrArg (fun q : Polynomial ℝ => q.eval x) hderiv
  have hsign : (-1 : ℝ) ^ l = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (l - m) := by
    calc
      (-1 : ℝ) ^ l = (-1 : ℝ) ^ (m + (l - m)) := by
        congr 1
        exact (Nat.add_sub_of_le hm).symm
      _ = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (l - m) := by rw [pow_add]
  have hfinal : (-1 : ℝ) ^ m *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (-x) =
      (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (l - m) *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x) := by
    calc
      _ = (-1 : ℝ) ^ l *
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x := hev
      _ = _ := by rw [hsign]; ring
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) hfinal

theorem main : ∀ (l m : ℕ) (x : ℝ), m ≤ l →
    SphereLib.Slepian.assocLegendreN l m (-x) =
      (-1 : ℝ) ^ (l - m) * SphereLib.Slepian.assocLegendreN l m x := by
  intro l m x hm
  unfold SphereLib.Slepian.assocLegendreN
  rw [show (-x) ^ 2 = x ^ 2 by ring]
  rw [h3ev_derivative_parity l m x hm]
  ring


end SphereLib.Internal.CapLaw.EquatorLegendreData.LegendreParityIdentity
