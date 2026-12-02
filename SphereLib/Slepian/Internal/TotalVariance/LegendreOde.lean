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

/-! The proof of `TotalVariance.LegendreOde`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.LegendreOde

theorem t2_shifted_coeff (l k : ℕ) :
    ((k + 1 : ℕ) : ℤ) ^ 2 * (Polynomial.shiftedLegendre l).coeff (k + 1) +
      ((l : ℤ) * (l + 1) - (k : ℤ) * (k + 1)) *
        (Polynomial.shiftedLegendre l).coeff k = 0 := by
  rw [Polynomial.coeff_shiftedLegendre, Polynomial.coeff_shiftedLegendre, pow_succ]
  by_cases hk : k ≤ l
  · have hsL : (l + k + 1).choose l = (l + k + 1).choose (k + 1) := by
      simpa [Nat.add_assoc] using (Nat.choose_symm_add (a := l) (b := k + 1))
    have hsR : (l + k).choose l = (l + k).choose k := by
      simpa using (Nat.choose_symm_add (a := l) (b := k))
    have hsub : l + k + 1 - k = l + 1 := by omega
    have h2 : (l + k + 1).choose l * (k + 1) =
        (l + k).choose l * (l + k + 1) := by
      calc
        (l + k + 1).choose l * (k + 1) =
            (l + k + 1).choose (k + 1) * (k + 1) := by rw [hsL]
        _ = (l + k + 1).choose k * (l + 1) := by
              rw [Nat.choose_succ_right_eq, hsub]
        _ = (l + k).choose k * (l + k + 1) := by
              have h3 := Nat.choose_mul_succ_eq (l + k) k
              rw [hsub] at h3
              exact h3.symm
        _ = (l + k).choose l * (l + k + 1) := by rw [hsR]
    have hprod : (k + 1) ^ 2 * l.choose (k + 1) * (l + k + 1).choose l =
        (l - k) * (l + k + 1) * l.choose k * (l + k).choose l := by
      calc
        _ = (l.choose (k + 1) * (k + 1)) *
              ((l + k + 1).choose l * (k + 1)) := by ring
        _ = (l.choose k * (l - k)) *
              ((l + k).choose l * (l + k + 1)) := by
              rw [Nat.choose_succ_right_eq, h2]
        _ = _ := by ring
    have hprodZ : ((k + 1 : ℕ) : ℤ) ^ 2 * (l.choose (k + 1) : ℤ) *
        ((l + k + 1).choose l : ℤ) =
        ((l - k : ℕ) : ℤ) * ((l + k + 1 : ℕ) : ℤ) *
          (l.choose k : ℤ) * ((l + k).choose l : ℤ) := by
      exact_mod_cast hprod
    have hsum : l = k + (l - k) := by omega
    have hsumZ : (l : ℤ) = (k : ℤ) + ((l - k : ℕ) : ℤ) := by
      exact_mod_cast hsum
    have hNSum : ((l + k + 1 : ℕ) : ℤ) = (l : ℤ) + (k : ℤ) + 1 := by
      push_cast
      ring
    have hfac : (l : ℤ) * (l + 1) - (k : ℤ) * (k + 1) =
        ((l - k : ℕ) : ℤ) * ((l + k + 1 : ℕ) : ℤ) := by
      simp only [hsumZ, hNSum]
      ring
    rw [hfac]
    linear_combination -((-1 : ℤ) ^ k) * hprodZ
  · have hlt : l < k := Nat.lt_of_not_ge hk
    have hlt' : l < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self _)
    simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt']

theorem t2_ode_coeff (p : Polynomial ℤ) (c : ℤ) (k : ℕ) :
    (Polynomial.X * (1 - Polynomial.X) * p.derivative.derivative +
      (1 - Polynomial.C (2 : ℤ) * Polynomial.X) * p.derivative +
      Polynomial.C c * p).coeff k =
      ((k + 1 : ℕ) : ℤ) ^ 2 * p.coeff (k + 1) +
        (c - (k : ℤ) * (k + 1)) * p.coeff k := by
  have heq : Polynomial.X * (1 - Polynomial.X) * p.derivative.derivative +
      (1 - Polynomial.C (2 : ℤ) * Polynomial.X) * p.derivative +
      Polynomial.C c * p =
      Polynomial.X * p.derivative.derivative - Polynomial.X ^ 2 * p.derivative.derivative +
        p.derivative - Polynomial.C (2 : ℤ) * (Polynomial.X * p.derivative) +
        Polynomial.C c * p := by
    ring
  rw [heq]
  cases k with
  | zero =>
      simp [Polynomial.coeff_derivative] <;> ring
  | succ k =>
      cases k with
      | zero =>
          simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
            Polynomial.coeff_derivative] <;> ring
      | succ j =>
          simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul,
            Polynomial.coeff_derivative] <;> ring

theorem t2_shifted_ode (l : ℕ) :
    Polynomial.X * (1 - Polynomial.X) * (Polynomial.shiftedLegendre l).derivative.derivative +
      (1 - Polynomial.C (2 : ℤ) * Polynomial.X) * (Polynomial.shiftedLegendre l).derivative +
      Polynomial.C ((l : ℤ) * (l + 1)) * Polynomial.shiftedLegendre l = 0 := by
  ext k
  rw [t2_ode_coeff]
  simpa using t2_shifted_coeff l k

theorem t2_affine_complement :
    1 - Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) =
      Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by
  have hsum : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = 1 := by
    rw [← Polynomial.C_add]
    norm_num
  calc
    1 - Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) =
        (1 - Polynomial.C (1 / 2 : ℝ)) + Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by ring
    _ = Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by
      rw [← hsum]
      ring
    _ = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by ring

theorem t2_affine_product :
    Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) *
      (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) =
        Polynomial.C (1 / 4 : ℝ) * (1 - Polynomial.X ^ 2) := by
  have hhalfSq : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ) =
      Polynomial.C (1 / 4 : ℝ) := by
    rw [← Polynomial.C_mul]
    congr 1
    norm_num
  calc
    Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) *
        (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) =
      (Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ)) *
        ((1 - Polynomial.X) * (1 + Polynomial.X)) := by ring
    _ = Polynomial.C (1 / 4 : ℝ) * (1 - Polynomial.X ^ 2) := by
      rw [hhalfSq]
      ring

theorem t2_affine_linear :
    1 - Polynomial.C (2 : ℝ) *
      (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) = Polynomial.X := by
  have htwiceHalf : Polynomial.C (2 : ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
    rw [← Polynomial.C_mul]
    norm_num
  calc
    1 - Polynomial.C (2 : ℝ) *
        (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) =
      1 - (Polynomial.C (2 : ℝ) * Polynomial.C (1 / 2 : ℝ)) *
        (1 - Polynomial.X) := by ring
    _ = Polynomial.X := by rw [htwiceHalf]; ring

theorem t2_poly_two : (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) := by
  norm_cast

theorem t2_affine_linear_poly :
    1 - (2 : Polynomial ℝ) *
      (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) = Polynomial.X := by
  rw [t2_poly_two]
  exact t2_affine_linear

theorem t2_affine_mix (q : Polynomial ℝ) :
    -(Polynomial.C (2 : ℝ) * Polynomial.X *
      (Polynomial.C (-1 / 2 : ℝ) * q)) = Polynomial.X * q := by
  have htwiceNegHalf : Polynomial.C (2 : ℝ) * Polynomial.C (-1 / 2 : ℝ) = -1 := by
    rw [← Polynomial.C_mul]
    norm_num
  calc
    -(Polynomial.C (2 : ℝ) * Polynomial.X *
        (Polynomial.C (-1 / 2 : ℝ) * q)) =
      -((Polynomial.C (2 : ℝ) * Polynomial.C (-1 / 2 : ℝ)) *
        (Polynomial.X * q)) := by ring
    _ = Polynomial.X * q := by rw [htwiceNegHalf]; ring

theorem t2_affine_mix_poly (q : Polynomial ℝ) :
    -(2 : Polynomial ℝ) * Polynomial.X *
      (Polynomial.C (-1 / 2 : ℝ) * q) = Polynomial.X * q := by
  rw [t2_poly_two]
  calc
    -(Polynomial.C (2 : ℝ)) * Polynomial.X *
        (Polynomial.C (-1 / 2 : ℝ) * q) =
      -(Polynomial.C (2 : ℝ) * Polynomial.X *
        (Polynomial.C (-1 / 2 : ℝ) * q)) := by ring
    _ = Polynomial.X * q := t2_affine_mix q

theorem t2_poly_comp_ode (s a q : Polynomial ℝ)
    (hq : q.comp a = q) :
    (Polynomial.X * (1 - Polynomial.X) * s.derivative.derivative +
      (1 - (2 : Polynomial ℝ) * Polynomial.X) * s.derivative + q * s).comp a =
      a * (1 - a) * s.derivative.derivative.comp a +
        (1 - (2 : Polynomial ℝ) * a) * s.derivative.comp a +
        q * s.comp a := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.X_comp]
  rw [hq]
  simp [Polynomial.natCast_comp]

theorem t2_legendre_base (l : ℕ) :
    (1 - Polynomial.X ^ 2) *
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).derivative.derivative -
      (2 : Polynomial ℝ) * Polynomial.X *
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).derivative +
      ((l : Polynomial ℝ) * ((l : Polynomial ℝ) + 1)) *
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l = 0 := by
  let s : Polynomial ℝ := (Polynomial.shiftedLegendre l).map (Int.castRingHom ℝ)
  let a : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  let p : Polynomial ℝ := s.comp a
  have hp : p = SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l := by
    dsimp [p, s, a, SphereLib.Slepian.Internal.TotalVariance.Defs.t2P,
      SphereLib.Slepian.legendrePoly]
  have hshift : Polynomial.X * (1 - Polynomial.X) * s.derivative.derivative +
      (1 - (2 : Polynomial ℝ) * Polynomial.X) * s.derivative +
      ((l : Polynomial ℝ) * ((l : Polynomial ℝ) + 1)) * s = 0 := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ)) (t2_shifted_ode l)
    simpa [s, Polynomial.derivative_map] using hmap
  have haD : a.derivative = Polynomial.C (-1 / 2 : ℝ) := by
    dsimp [a]
    simp [Polynomial.derivative_mul]
    rw [← Polynomial.C_neg]
    congr 1
    norm_num
  have hp1 : p.derivative = Polynomial.C (-1 / 2 : ℝ) * s.derivative.comp a := by
    dsimp [p]
    rw [Polynomial.derivative_comp, haD]
  have hhalfSq : Polynomial.C (-1 / 2 : ℝ) * Polynomial.C (-1 / 2 : ℝ) =
      Polynomial.C (1 / 4 : ℝ) := by
    rw [← Polynomial.C_mul]
    congr 1
    norm_num
  have hp2 : p.derivative.derivative =
      Polynomial.C (1 / 4 : ℝ) * s.derivative.derivative.comp a := by
    calc
      p.derivative.derivative =
          (Polynomial.C (-1 / 2 : ℝ) * s.derivative.comp a).derivative := by rw [hp1]
      _ = Polynomial.C (-1 / 2 : ℝ) * (s.derivative.comp a).derivative := by simp
      _ = Polynomial.C (-1 / 2 : ℝ) * (a.derivative * s.derivative.derivative.comp a) := by
            rw [Polynomial.derivative_comp]
      _ = Polynomial.C (1 / 4 : ℝ) * s.derivative.derivative.comp a := by
            rw [haD]
            calc
              _ = (Polynomial.C (-1 / 2 : ℝ) * Polynomial.C (-1 / 2 : ℝ)) *
                    s.derivative.derivative.comp a := by ring
              _ = _ := by rw [hhalfSq]
  let q : Polynomial ℝ := (l : Polynomial ℝ) * ((l : Polynomial ℝ) + 1)
  have hq : q.comp a = q := by
    dsimp [q]
    simp [Polynomial.natCast_comp]
  have hcomp : a * (1 - a) * s.derivative.derivative.comp a +
      (1 - (2 : Polynomial ℝ) * a) * s.derivative.comp a + q * s.comp a = 0 := by
    have hc := congrArg (fun z : Polynomial ℝ => z.comp a) hshift
    rw [t2_poly_comp_ode s a q hq] at hc
    simpa using hc
  have ha : a = Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) := rfl
  have hCompl : 1 - a = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by
    rw [ha]
    exact t2_affine_complement
  have hProd : a * (1 - a) = Polynomial.C (1 / 4 : ℝ) * (1 - Polynomial.X ^ 2) := by
    rw [ha, hCompl]
    exact t2_affine_product
  have hLin : 1 - (2 : Polynomial ℝ) * a = Polynomial.X := by
    rw [ha]
    exact t2_affine_linear_poly
  have hmix : -(2 : Polynomial ℝ) * Polynomial.X *
      (Polynomial.C (-1 / 2 : ℝ) * s.derivative.comp a) =
      Polynomial.X * s.derivative.comp a := by
    exact t2_affine_mix_poly (s.derivative.comp a)
  rw [← hp]
  change (1 - Polynomial.X ^ 2) * p.derivative.derivative -
      (2 : Polynomial ℝ) * Polynomial.X * p.derivative +
      ((l : Polynomial ℝ) * ((l : Polynomial ℝ) + 1)) * p = 0
  calc
    _ = Polynomial.C (1 / 4 : ℝ) * (1 - Polynomial.X ^ 2) *
          s.derivative.derivative.comp a +
        Polynomial.X * s.derivative.comp a +
        q * s.comp a := by
          rw [hp2, hp1]
          dsimp [p]
          linear_combination hmix
    _ = a * (1 - a) * s.derivative.derivative.comp a +
        (1 - (2 : Polynomial ℝ) * a) * s.derivative.comp a +
        q * s.comp a := by
          rw [← hProd, hLin]
    _ = 0 := hcomp

theorem t2_differentiate_ode (l : ℕ)
    (hbase : (1 - Polynomial.X ^ 2) *
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).derivative.derivative -
      Polynomial.C (2 : ℝ) * Polynomial.X *
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).derivative +
      Polynomial.C ((l : ℝ) * (l + 1)) *
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l = 0) :
    ∀ m : ℕ, (1 - Polynomial.X ^ 2) *
        (Polynomial.derivative^[m] (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l)).derivative.derivative -
      Polynomial.C (2 * ((m : ℝ) + 1)) * Polynomial.X *
        (Polynomial.derivative^[m] (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l)).derivative +
      Polynomial.C (((l : ℝ) - m) * ((l : ℝ) + m + 1)) *
        Polynomial.derivative^[m] (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l) = 0 := by
  intro m
  induction m with
  | zero =>
      simpa using hbase
  | succ m ih =>
      let p : Polynomial ℝ :=
        Polynomial.derivative^[m] (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l)
      let b : ℝ := 2 * ((m : ℝ) + 1)
      let a : ℝ := ((l : ℝ) - m) * ((l : ℝ) + m + 1)
      have hode : (1 - Polynomial.X ^ 2) * p.derivative.derivative -
          Polynomial.C b * Polynomial.X * p.derivative + Polynomial.C a * p = 0 := by
        simpa [SphereLib.Slepian.Internal.TotalVariance.Defs.t2P, p, b, a] using ih
      have hderiv := congrArg Polynomial.derivative hode
      have hexpand :
          (1 - Polynomial.X ^ 2) * p.derivative.derivative.derivative -
              Polynomial.C b * Polynomial.X * p.derivative.derivative -
              Polynomial.C b * p.derivative + Polynomial.C a * p.derivative +
              Polynomial.C (-2 : ℝ) * Polynomial.X * p.derivative.derivative = 0 := by
        have h := hderiv
        simp [Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_add] at h
        convert h using 1 <;> simp [Polynomial.C_neg, Polynomial.C_ofNat] <;> ring
      have hb :
          Polynomial.C (2 * ((m : ℝ) + 2)) = Polynomial.C b + Polynomial.C 2 := by
        rw [← Polynomial.C_add]
        dsimp [b]
        congr 1
        ring
      have ha :
          Polynomial.C (((l : ℝ) - ((m : ℝ) + 1)) * ((l : ℝ) + ((m : ℝ) + 1) + 1)) =
            Polynomial.C a - Polynomial.C b := by
        rw [← Polynomial.C_sub]
        dsimp [a, b]
        congr 1
        push_cast
        ring
      have htarget :
          (1 - Polynomial.X ^ 2) * p.derivative.derivative.derivative -
              Polynomial.C (2 * ((m : ℝ) + 2)) * Polynomial.X * p.derivative.derivative +
              Polynomial.C (((l : ℝ) - ((m : ℝ) + 1)) *
                ((l : ℝ) + ((m : ℝ) + 1) + 1)) * p.derivative = 0 := by
        rw [hb, ha]
        convert hexpand using 1 <;> simp [Polynomial.C_neg, Polynomial.C_ofNat] <;> ring
      have hp :
          Polynomial.derivative^[Nat.succ m] (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l) =
            p.derivative := by
        dsimp [p]
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      rw [hp]
      convert htarget using 1 <;> push_cast <;> ring

theorem t2_legendre_base_real (l : ℕ) :
    (1 - Polynomial.X ^ 2) *
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).derivative.derivative -
      Polynomial.C (2 : ℝ) * Polynomial.X *
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).derivative +
      Polynomial.C ((l : ℝ) * (l + 1)) *
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l = 0 := by
  have h := t2_legendre_base l
  have hc : ((l : Polynomial ℝ) * ((l : Polynomial ℝ) + 1)) =
      Polynomial.C ((l : ℝ) * (l + 1)) := by
    norm_cast
  rw [hc] at h
  exact h

theorem main : ∀ l m : ℕ,
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m (SphereLib.Slepian.Internal.TotalVariance.Defs.t2D l m) +
      Polynomial.C (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l m) *
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2D l m = 0 := by
  intro l m
  have h := t2_differentiate_ode l (t2_legendre_base_real l) m
  have heig : ((l : ℝ) - m) * ((l : ℝ) + m + 1) =
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l m := by
    simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig]
    push_cast
    ring
  have hlinear : Polynomial.C (2 * ((m : ℝ) + 1)) =
      Polynomial.C (2 * (m : ℝ) + 2) := by
    congr 1
    ring
  rw [hlinear, heig] at h
  simpa [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op,
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2D] using h


end SphereLib.Slepian.Internal.TotalVariance.LegendreOde
