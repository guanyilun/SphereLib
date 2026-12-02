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
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-! The proof of `BulkVariance.EquatorValues.Value`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Value

theorem iter_deriv_comp_affine (p : Polynomial ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (p.comp (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X))) =
      Polynomial.C ((-1 / 2 : ℝ) ^ k) *
        (Polynomial.derivative^[k] p).comp (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    let q : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
    have hq : Polynomial.derivative q = Polynomial.C (-1 / 2 : ℝ) := by
      simp [q, Polynomial.derivative_mul]
      have hc : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
      rw [hc, Polynomial.C_neg]
      norm_num
    rw [Function.iterate_succ_apply']
    rw [ih]
    calc
      Polynomial.derivative (Polynomial.C ((-1 / 2 : ℝ) ^ k) *
          (Polynomial.derivative^[k] p).comp q) =
          Polynomial.C ((-1 / 2 : ℝ) ^ k) *
            Polynomial.derivative ((Polynomial.derivative^[k] p).comp q) := by simp
      _ = Polynomial.C ((-1 / 2 : ℝ) ^ k) *
          (Polynomial.derivative q *
            (Polynomial.derivative (Polynomial.derivative^[k] p)).comp q) := by
            rw [Polynomial.derivative_comp]
      _ = Polynomial.C ((-1 / 2 : ℝ) ^ (k + 1)) *
          (Polynomial.derivative^[k + 1] p).comp q := by
            rw [hq, Function.iterate_succ_apply']
            simp [Polynomial.C_mul, pow_succ]
            ring

theorem eval_deriv_zero (p : Polynomial ℝ) (m : ℕ) :
    (Polynomial.derivative^[m] p).eval 0 = (m.factorial : ℝ) * p.coeff m := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

theorem legendre_rodrigues (l : ℕ) :
    SphereLib.Slepian.legendrePoly l =
      Polynomial.C (1 / ((2 : ℝ) ^ l * (l.factorial : ℝ))) *
        Polynomial.derivative^[l] ((Polynomial.X ^ 2 - 1) ^ l) := by
  let s : Polynomial ℝ := (Polynomial.shiftedLegendre l).map (Int.castRingHom ℝ)
  let q : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  let g : Polynomial ℝ := Polynomial.X ^ l * (1 - Polynomial.X) ^ l
  let Q : Polynomial ℝ := (Polynomial.X ^ 2 - 1) ^ l
  have hraw := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq l)
  simp only [Polynomial.map_mul, Polynomial.map_natCast,
    ← Polynomial.iterate_derivative_map] at hraw
  have hV : Polynomial.map (Int.castRingHom ℝ) (Polynomial.X ^ l) *
      Polynomial.map (Int.castRingHom ℝ) ((1 - Polynomial.X) ^ l) = g := by
    simp [g, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  have hshift : Polynomial.C (l.factorial : ℝ) * s =
      Polynomial.derivative^[l] g := by
    simpa [s, g, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X] using hraw
  have hshiftComp : Polynomial.C (l.factorial : ℝ) * SphereLib.Slepian.legendrePoly l =
      (Polynomial.derivative^[l] g).comp q := by
    have hc := congrArg (Polynomial.compRingHom q) hshift
    simpa [s, q, SphereLib.Slepian.legendrePoly] using hc
  have hc2 : (Polynomial.C (1 / 2 : ℝ)) ^ 2 = Polynomial.C (1 / 4 : ℝ) := by
    rw [← Polynomial.C_pow]
    congr 1
    norm_num
  have hc1 : (2 : Polynomial ℝ) * Polynomial.C (1 / 4 : ℝ) =
      Polynomial.C (1 / 2 : ℝ) := by
    change Polynomial.C (2 : ℝ) * Polynomial.C (1 / 4 : ℝ) = _
    rw [← Polynomial.C_mul]
    congr 1
    norm_num
  have hneg : (-1 / 4 : ℝ) = -(1 / 4 : ℝ) := by ring
  have hcneg : Polynomial.C (-1 / 4 : ℝ) = -Polynomial.C (1 / 4 : ℝ) := by
    rw [hneg, Polynomial.C_neg]
  have hcomp : g.comp q = Polynomial.C ((-1 / 4 : ℝ) ^ l) * Q := by
    calc
      g.comp q = q ^ l * (1 - q) ^ l := by
        dsimp [g]
        rw [Polynomial.mul_comp]
        simp
      _ = (Polynomial.C (-1 / 4 : ℝ) * (Polynomial.X ^ 2 - 1)) ^ l := by
        rw [← mul_pow]
        congr 1
        dsimp [q]
        ring_nf
        rw [hc2, hcneg, ← hc1]
        ring
      _ = Polynomial.C ((-1 / 4 : ℝ) ^ l) * Q := by
        simp [Q, mul_pow]
  have hscale : Polynomial.C ((-1 / 4 : ℝ) ^ l) *
      Polynomial.derivative^[l] Q =
      Polynomial.C ((-1 / 2 : ℝ) ^ l) *
        (Polynomial.C (l.factorial : ℝ) * SphereLib.Slepian.legendrePoly l) := by
    calc
      Polynomial.C ((-1 / 4 : ℝ) ^ l) * Polynomial.derivative^[l] Q =
          Polynomial.derivative^[l] (g.comp q) := by
            rw [hcomp, Polynomial.iterate_derivative_C_mul]
      _ = Polynomial.C ((-1 / 2 : ℝ) ^ l) *
          (Polynomial.derivative^[l] g).comp q := iter_deriv_comp_affine g l
      _ = Polynomial.C ((-1 / 2 : ℝ) ^ l) *
          (Polynomial.C (l.factorial : ℝ) * SphereLib.Slepian.legendrePoly l) := by
            rw [hshiftComp]
  have hfac : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have hrel : (-1 / 2 : ℝ) ^ l = (-1 / 4 : ℝ) ^ l * (2 : ℝ) ^ l := by
    calc
      (-1 / 2 : ℝ) ^ l = ((-1 / 4 : ℝ) * 2) ^ l := by congr 1 <;> ring
      _ = (-1 / 4 : ℝ) ^ l * (2 : ℝ) ^ l := by rw [mul_pow]
  have hcoeff : ((-1 / 2 : ℝ) ^ l) * (l.factorial : ℝ) *
      (1 / ((2 : ℝ) ^ l * (l.factorial : ℝ))) = (-1 / 4 : ℝ) ^ l := by
    rw [hrel]
    field_simp [hfac] <;> ring
  have hpoly := congrArg (fun c : ℝ => Polynomial.C c * Polynomial.derivative^[l] Q) hcoeff
  have hpoly' : Polynomial.C ((-1 / 4 : ℝ) ^ l) * Polynomial.derivative^[l] Q =
      Polynomial.C ((-1 / 2 : ℝ) ^ l) *
        (Polynomial.C (l.factorial : ℝ) *
          (Polynomial.C (1 / ((2 : ℝ) ^ l * (l.factorial : ℝ))) *
            Polynomial.derivative^[l] Q)) := by
    simpa [Polynomial.C_mul, mul_assoc] using hpoly.symm
  have hcancel : Polynomial.C ((-1 / 2 : ℝ) ^ l) *
      (Polynomial.C (l.factorial : ℝ) * SphereLib.Slepian.legendrePoly l) =
      Polynomial.C ((-1 / 2 : ℝ) ^ l) *
        (Polynomial.C (l.factorial : ℝ) *
          (Polynomial.C (1 / ((2 : ℝ) ^ l * (l.factorial : ℝ))) *
            Polynomial.derivative^[l] Q)) := by
    exact hscale.symm.trans hpoly'
  have hb : Polynomial.C ((-1 / 2 : ℝ) ^ l) ≠ 0 := by
    apply Polynomial.C_ne_zero.mpr
    exact pow_ne_zero _ (by norm_num)
  have hfc : Polynomial.C (l.factorial : ℝ) ≠ 0 := Polynomial.C_ne_zero.mpr hfac
  have h1 := mul_left_cancel₀ hb hcancel
  have h2 := mul_left_cancel₀ hfc h1
  change SphereLib.Slepian.legendrePoly l =
    Polynomial.C (1 / ((2 : ℝ) ^ l * (l.factorial : ℝ))) * Polynomial.derivative^[l] Q
  exact h2

theorem coeff_comp_X_sq (p : Polynomial ℝ) (k : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff (2 * k) = p.coeff k := by
  change (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) p).coeff (2 * k) = p.coeff k
  rw [p.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hpw : ∀ i : ℕ, (Polynomial.X ^ 2 : Polynomial ℝ) ^ i = Polynomial.X ^ (2 * i) := by
    intro i
    rw [← pow_mul]
  simp_rw [hpw, Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : k = i
  · subst i
    simp
  · have hne : 2 * k ≠ 2 * i := by omega
    simp [h, hne]

theorem coeff_square_minus_one_pow (l m : ℕ) (hm : m ≤ l) (he : Even (l - m)) :
    ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l).coeff (l + m) =
      (-1 : ℝ) ^ ((l - m) / 2) * (l.choose ((l + m) / 2) : ℝ) := by
  let r : Polynomial ℝ := (Polynomial.X - 1) ^ l
  have hbase : (Polynomial.X - 1 : Polynomial ℝ).natDegree = 1 := by
    simpa using (Polynomial.natDegree_X_sub_C (1 : ℝ))
  have hrdeg : r.natDegree = l := by
    dsimp [r]
    rw [Polynomial.natDegree_pow, hbase]
    simp
  have hk : (l + m) / 2 ≤ r.natDegree := by
    rw [hrdeg]
    omega
  have hcomp : r.comp (Polynomial.X ^ 2) =
      (Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l := by
    dsimp [r]
    change (Polynomial.compRingHom (Polynomial.X ^ 2)) ((Polynomial.X - 1) ^ l) = _
    change (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2)) ((Polynomial.X - 1) ^ l) = _
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub]
    simp [Polynomial.eval₂_X]
  have hcoeff := coeff_comp_X_sq r ((l + m) / 2)
  rw [hcomp] at hcoeff
  have hindex : 2 * ((l + m) / 2) = l + m := by
    obtain ⟨j, hj⟩ := he
    omega
  have hpow : l - (l + m) / 2 = (l - m) / 2 := by
    obtain ⟨j, hj⟩ := he
    omega
  have hkval : (l + m) / 2 = (l - m) / 2 + m := by
    obtain ⟨j, hj⟩ := he
    omega
  have hbasepoly : (Polynomial.X - 1 : Polynomial ℝ) =
      Polynomial.X + Polynomial.C (-1 : ℝ) := by
    rw [Polynomial.C_neg, Polynomial.C_1]
    ring
  have hcoeff_r : r.coeff ((l + m) / 2) =
      (l.choose ((l + m) / 2) : ℝ) * (-1 : ℝ) ^ (l - (l + m) / 2) := by
    dsimp [r]
    rw [hbasepoly, Polynomial.coeff_X_add_C_pow]
    ring
  have hcoeff' : ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l).coeff (l + m) =
      r.coeff ((l + m) / 2) := by
    calc
      _ = ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l).coeff
          (2 * ((l + m) / 2)) := by rw [hindex]
      _ = _ := hcoeff
  rw [hcoeff', hcoeff_r, hpow, hkval]
  apply mul_comm

theorem main : SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs.evValue := by
  intro l m hml he
  rw [eval_deriv_zero]
  have hcoeff : (SphereLib.Slepian.legendrePoly l).coeff m =
      (1 / ((2 : ℝ) ^ l * (l.factorial : ℝ))) *
        ((m + l).descFactorial l : ℝ) *
          ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l).coeff (m + l) := by
    rw [legendre_rodrigues l]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative]
    ring
  rw [hcoeff]
  rw [show m + l = l + m by omega]
  rw [coeff_square_minus_one_pow l m hml he]
  let a : ℕ := (l - m) / 2
  let b : ℕ := (l + m) / 2
  have hsub : l - b = a := by
    dsimp [a, b]
    obtain ⟨j, hj⟩ := he
    omega
  have hble : b ≤ l := by
    dsimp [b]
    omega
  have hdesc : (l + m).descFactorial l = l.factorial * (l + m).choose l := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hsmallN : l.choose b * b.factorial * a.factorial = l.factorial := by
    simpa [hsub] using (Nat.choose_mul_factorial_mul_factorial (n := l) (k := b) hble)
  have hbigN : (l + m).choose l * l.factorial * m.factorial = (l + m).factorial := by
    simpa using (Nat.choose_mul_factorial_mul_factorial (n := l + m) (k := l)
      (Nat.le_add_right l m))
  have hsmall : (l.choose b : ℝ) * (b.factorial : ℝ) * (a.factorial : ℝ) =
      (l.factorial : ℝ) := by exact_mod_cast hsmallN
  have hbig : ((l + m).choose l : ℝ) * (l.factorial : ℝ) * (m.factorial : ℝ) =
      ((l + m).factorial : ℝ) := by exact_mod_cast hbigN
  have hprod : (m.factorial : ℝ) * ((l + m).choose l : ℝ) * (l.choose b : ℝ) *
      (a.factorial : ℝ) * (b.factorial : ℝ) = ((l + m).factorial : ℝ) := by
    calc
      _ = ((l + m).choose l : ℝ) *
          ((l.choose b : ℝ) * (b.factorial : ℝ) * (a.factorial : ℝ)) *
            (m.factorial : ℝ) := by ring
      _ = ((l + m).choose l : ℝ) * (l.factorial : ℝ) * (m.factorial : ℝ) := by rw [hsmall]
      _ = _ := hbig
  have hfacL : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have hfacA : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hfacB : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  have hpow2 : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hdesc]
  push_cast
  field_simp [hfacL, hfacA, hfacB, hpow2]
  dsimp [a, b] at hprod ⊢
  rw [hprod]


end SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Value
