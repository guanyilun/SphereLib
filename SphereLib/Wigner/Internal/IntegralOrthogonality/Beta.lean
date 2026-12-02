import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! Internal: machine-found (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner
open SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! The proof of `IntegralOrthogonality.Beta`. -/

namespace SphereLib.Wigner.Internal.IntegralOrthogonality.Beta

theorem half_angle (β : ℝ) :
    Real.cos (β / 2) ^ 2 = (1 + Real.cos β) / 2 ∧ Real.sin (β / 2) ^ 2 = (1 - Real.cos β) / 2 := by
  constructor
  · have h := Real.cos_sq (β / 2)
    have h2 : (2:ℝ) * (β / 2) = β := by field_simp
    rw [h, h2]
    field_simp
  · have h := Real.sin_sq_eq_half_sub (β / 2)
    have h2 : (2:ℝ) * (β / 2) = β := by field_simp
    rw [h, h2]
    field_simp

theorem cos_ftc (f F : ℝ → ℝ) (hF : ∀ y ∈ Set.Icc (-1:ℝ) 1, HasDerivAt F (f y) y)
    (hf : Continuous f) :
    (∫ β in (0:ℝ)..Real.pi, f (Real.cos β) * Real.sin β) = F 1 - F (-1) := by
  have hG : ∀ β : ℝ, HasDerivAt (fun b => F (Real.cos b)) (- (f (Real.cos β) * Real.sin β)) β := by
    intro β
    have hy : Real.cos β ∈ Set.Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos β, Real.cos_le_one β⟩
    have h := (hF (Real.cos β) hy).comp β (Real.hasDerivAt_cos β)
    have e : f (Real.cos β) * (- Real.sin β) = - (f (Real.cos β) * Real.sin β) := by ring
    rw [← e]
    exact h
  have hint : IntervalIntegrable (fun β => - (f (Real.cos β) * Real.sin β))
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact ((hf.comp Real.continuous_cos).mul Real.continuous_sin).neg
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun β _ => hG β) hint
  rw [Real.cos_pi, Real.cos_zero] at hmain
  rw [intervalIntegral.integral_neg] at hmain
  linarith

theorem half_left_pow_succ (p : ℕ) (y : ℝ) :
    HasDerivAt (fun z => ((1 + z) / 2) ^ (p + 1))
      (((p + 1 : ℕ) : ℝ) * ((1 + y) / 2) ^ p * (1 / 2)) y := by
  have h1 : HasDerivAt (fun z : ℝ => (1 + z) / 2) (1 / 2) y :=
    (hasDerivAt_id y).const_add 1 |>.div_const 2
  have h := h1.pow (p + 1)
  rw [Nat.add_sub_cancel] at h
  exact h

theorem half_right_pow_succ (q : ℕ) (y : ℝ) :
    HasDerivAt (fun z => ((1 - z) / 2) ^ (q + 1))
      (((q + 1 : ℕ) : ℝ) * ((1 - y) / 2) ^ q * (-1 / 2)) y := by
  have h0 : HasDerivAt (fun z : ℝ => (1 - z) / 2) ((0 - 1) / 2) y :=
    (hasDerivAt_const y 1).sub (hasDerivAt_id y) |>.div_const 2
  have e : ((0 - 1) / 2 : ℝ) = -1 / 2 := by ring
  have h1 : HasDerivAt (fun z : ℝ => (1 - z) / 2) (-1 / 2) y := by rw [← e]; exact h0
  have h := h1.pow (q + 1)
  rw [Nat.add_sub_cancel] at h
  exact h

noncomputable def dInt (p q : ℕ) : ℝ :=
  ∫ β in (0:ℝ)..Real.pi, ((1 + Real.cos β) / 2) ^ p * ((1 - Real.cos β) / 2) ^ q * Real.sin β

noncomputable def fRec (p q : ℕ) (y : ℝ) : ℝ :=
  (((p + 1 : ℕ) : ℝ) * ((1 + y) / 2) ^ p * (1 / 2)) * ((1 - y) / 2) ^ (q + 1)
    + ((1 + y) / 2) ^ (p + 1) * (((q + 1 : ℕ) : ℝ) * ((1 - y) / 2) ^ q * (-1 / 2))

noncomputable def FRec (p q : ℕ) (y : ℝ) : ℝ := ((1 + y) / 2) ^ (p + 1) * ((1 - y) / 2) ^ (q + 1)

theorem frecrec (p q : ℕ) (y : ℝ) : HasDerivAt (FRec p q) (fRec p q y) y := by
  have h1 : HasDerivAt (fun z => ((1 + z) / 2) ^ (p + 1))
      (((p + 1 : ℕ) : ℝ) * ((1 + y) / 2) ^ p * (1 / 2)) y := half_left_pow_succ p y
  have h2 : HasDerivAt (fun z => ((1 - z) / 2) ^ (q + 1))
      (((q + 1 : ℕ) : ℝ) * ((1 - y) / 2) ^ q * (-1 / 2)) y := half_right_pow_succ q y
  exact h1.mul h2

theorem frecrec_cont (p q : ℕ) : Continuous (fRec p q) := by
  have heq : fRec p q = fun y =>
      (((p + 1 : ℕ) : ℝ) * ((1 + y) / 2) ^ p * (1 / 2)) * ((1 - y) / 2) ^ (q + 1)
        + ((1 + y) / 2) ^ (p + 1) * (((q + 1 : ℕ) : ℝ) * ((1 - y) / 2) ^ q * (-1 / 2)) := rfl
  rw [heq]
  fun_prop

theorem base (q : ℕ) : dInt 0 q = 2 / ((q + 1 : ℕ) : ℝ) := by
  have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
  have hF : ∀ y ∈ Set.Icc (-1:ℝ) 1, HasDerivAt
      (fun z => -2 / ((q + 1 : ℕ) : ℝ) * ((1 - z) / 2) ^ (q + 1))
      (((1 - y) / 2) ^ q) y := by
    intro y _hy
    have h := (half_right_pow_succ q y).const_mul (-2 / ((q + 1 : ℕ) : ℝ))
    have e : (-2 / ((q + 1 : ℕ) : ℝ)) *
        (((q + 1 : ℕ) : ℝ) * ((1 - y) / 2) ^ q * (-1 / 2)) = ((1 - y) / 2) ^ q := by
      field_simp [hne]
      try ring
    rw [← e]
    exact h
  have hf : Continuous (fun y : ℝ => ((1 - y) / 2) ^ q) := by fun_prop
  have hftc := cos_ftc (fun y => ((1 - y) / 2) ^ q)
    (fun z => -2 / ((q + 1 : ℕ) : ℝ) * ((1 - z) / 2) ^ (q + 1)) hF hf
  have hq1 : (q + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero q
  have hvals : ((fun z => -2 / ((q + 1 : ℕ) : ℝ) * ((1 - z) / 2) ^ (q + 1)) 1)
      - ((fun z => -2 / ((q + 1 : ℕ) : ℝ) * ((1 - z) / 2) ^ (q + 1)) (-1))
      = 2 / ((q + 1 : ℕ) : ℝ) := by
    have a0 : ((1 - (1:ℝ)) / 2) ^ (q + 1) = 0 := by
      have : (1 - (1:ℝ)) / 2 = 0 := by ring
      rw [this]
      exact zero_pow hq1
    have b1 : ((1 - (-(1:ℝ))) / 2) ^ (q + 1) = 1 := by
      have : (1 - (-(1:ℝ))) / 2 = 1 := by ring
      rw [this]
      exact one_pow _
    simp only
    rw [a0, b1]
    field_simp [hne]
    try ring
  have hd : dInt 0 q
      = ∫ β in (0:ℝ)..Real.pi, ((1 - Real.cos β) / 2) ^ q * Real.sin β := by
    show (∫ β in (0:ℝ)..Real.pi,
        ((1 + Real.cos β) / 2) ^ (0:ℕ) * ((1 - Real.cos β) / 2) ^ q * Real.sin β) = _
    exact intervalIntegral.integral_congr (fun β _ => by simp)
  rw [hd, hftc, hvals]

theorem recur (p q : ℕ) :
    ((p + 1 : ℕ) : ℝ) * dInt p (q + 1) = ((q + 1 : ℕ) : ℝ) * dInt (p + 1) q := by
  have hF : ∀ y ∈ Set.Icc (-1:ℝ) 1, HasDerivAt (FRec p q) (fRec p q y) y :=
    fun y _ => frecrec p q y
  have hftc := cos_ftc (fRec p q) (FRec p q) hF (frecrec_cont p q)
  have hvals : FRec p q 1 - FRec p q (-1) = 0 := by
    have a1 : ((1 + (1:ℝ)) / 2) ^ (p + 1) = 1 := by
      have : (1 + (1:ℝ)) / 2 = 1 := by ring
      rw [this]
      exact one_pow _
    have a0 : ((1 - (1:ℝ)) / 2) ^ (q + 1) = 0 := by
      have : (1 - (1:ℝ)) / 2 = 0 := by ring
      rw [this]
      exact zero_pow (Nat.succ_ne_zero q)
    have b0 : ((1 + (-(1:ℝ))) / 2) ^ (p + 1) = 0 := by
      have : (1 + (-(1:ℝ))) / 2 = 0 := by ring
      rw [this]
      exact zero_pow (Nat.succ_ne_zero p)
    have b1 : ((1 - (-(1:ℝ))) / 2) ^ (q + 1) = 1 := by
      have : (1 - (-(1:ℝ))) / 2 = 1 := by ring
      rw [this]
      exact one_pow _
    show ((1 + (1:ℝ)) / 2) ^ (p + 1) * ((1 - (1:ℝ)) / 2) ^ (q + 1)
        - ((1 + (-(1:ℝ))) / 2) ^ (p + 1) * ((1 - (-(1:ℝ))) / 2) ^ (q + 1) = 0
    rw [a1, a0, b0, b1]
    ring
  set A := fun β : ℝ => ((p + 1 : ℕ) : ℝ) * ((1 + Real.cos β) / 2) ^ p * (1 / 2)
      * ((1 - Real.cos β) / 2) ^ (q + 1) * Real.sin β with hAdef
  set B := fun β : ℝ => ((1 + Real.cos β) / 2) ^ (p + 1) * ((q + 1 : ℕ) : ℝ)
      * ((1 - Real.cos β) / 2) ^ q * (-1 / 2) * Real.sin β with hBdef
  set g := fun β : ℝ => ((1 + Real.cos β) / 2) ^ p
      * ((1 - Real.cos β) / 2) ^ (q + 1) * Real.sin β with hgdef
  set g2 := fun β : ℝ => ((1 + Real.cos β) / 2) ^ (p + 1)
      * ((1 - Real.cos β) / 2) ^ q * Real.sin β with hg2def
  have hconj : ∀ β ∈ Set.uIcc (0:ℝ) Real.pi,
      fRec p q (Real.cos β) * Real.sin β = A β + B β := by
    intro β _hb
    simp only [A, B, fRec]
    ring
  have hint : IntervalIntegrable A MeasureTheory.volume 0 Real.pi := by
    rw [hAdef]
    apply Continuous.intervalIntegrable
    fun_prop
  have hint2 : IntervalIntegrable B MeasureTheory.volume 0 Real.pi := by
    rw [hBdef]
    apply Continuous.intervalIntegrable
    fun_prop
  have hsplit : (∫ β in (0:ℝ)..Real.pi, fRec p q (Real.cos β) * Real.sin β)
      = (∫ β in (0:ℝ)..Real.pi, A β) + (∫ β in (0:ℝ)..Real.pi, B β) :=
    (intervalIntegral.integral_congr hconj).trans (intervalIntegral.integral_add hint hint2)
  have hA2 : (∫ β in (0:ℝ)..Real.pi, A β)
      = ((p + 1 : ℕ) : ℝ) * (1 / 2) * ∫ β in (0:ℝ)..Real.pi, g β := by
    have e : (∫ β in (0:ℝ)..Real.pi, A β)
        = (∫ β in (0:ℝ)..Real.pi, ((p + 1 : ℕ) : ℝ) * (1 / 2) * g β) := by
      apply intervalIntegral.integral_congr
      intro β _hb
      simp only [A, g]
      field_simp
      try ring
    rw [e]
    exact intervalIntegral.integral_const_mul _ _
  have hB2 : (∫ β in (0:ℝ)..Real.pi, B β)
      = ((q + 1 : ℕ) : ℝ) * (-1 / 2) * ∫ β in (0:ℝ)..Real.pi, g2 β := by
    have e : (∫ β in (0:ℝ)..Real.pi, B β)
        = (∫ β in (0:ℝ)..Real.pi, ((q + 1 : ℕ) : ℝ) * (-1 / 2) * g2 β) := by
      apply intervalIntegral.integral_congr
      intro β _hb
      simp only [B, g2]
      field_simp
      try ring
    rw [e]
    exact intervalIntegral.integral_const_mul _ _
  have hsum : (∫ β in (0:ℝ)..Real.pi, fRec p q (Real.cos β) * Real.sin β)
      = ((p + 1 : ℕ) : ℝ) * (1 / 2) * dInt p (q + 1)
        + ((q + 1 : ℕ) : ℝ) * (-1 / 2) * dInt (p + 1) q := by
    rw [hsplit, hA2, hB2]
    rfl
  have hcombine : ((p + 1 : ℕ) : ℝ) * (1 / 2) * dInt p (q + 1)
      + ((q + 1 : ℕ) : ℝ) * (-1 / 2) * dInt (p + 1) q = 0 := by
    rw [← hsum, hftc, hvals]
  nlinarith [hcombine]

theorem key : ∀ p q : ℕ,
    dInt p q = 2 * (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ) := by
  intro p
  induction p with
  | zero =>
    intro q
    have hb := base q
    have fs : ((q + 1).factorial : ℝ) = ((q + 1 : ℕ) : ℝ) * (q.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
    rw [hb]
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.zero_add, one_mul]
    rw [fs]
    field_simp [hne]
    try ring
  | succ p ih =>
    intro q
    have hrec := recur p q
    have hne2 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
    have hk : dInt (p + 1) q = ((p + 1 : ℕ) : ℝ) * dInt p (q + 1) / ((q + 1 : ℕ) : ℝ) := by
      apply eq_div_of_mul_eq hne2
      rw [mul_comm]
      exact hrec.symm
    have hih := ih (q + 1)
    have hpq : p + (q + 1) + 1 = (p + 1) + q + 1 := by omega
    rw [hk, hih, hpq]
    have f1 : ((p + 1).factorial : ℝ) = ((p + 1 : ℕ) : ℝ) * (p.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have f2 : ((q + 1).factorial : ℝ) = ((q + 1 : ℕ) : ℝ) * (q.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [f1, f2]
    field_simp [hne2]
    try ring

theorem red (p q : ℕ) :
    (∫ β in (0:ℝ)..Real.pi,
      Real.cos (β / 2) ^ (2 * p) * Real.sin (β / 2) ^ (2 * q) * Real.sin β) = dInt p q := by
  have hconj : ∀ β ∈ Set.uIcc (0:ℝ) Real.pi,
      Real.cos (β / 2) ^ (2 * p) * Real.sin (β / 2) ^ (2 * q) * Real.sin β
        = ((1 + Real.cos β) / 2) ^ p * ((1 - Real.cos β) / 2) ^ q * Real.sin β := by
    intro β _hb
    have e1 : Real.cos (β / 2) ^ (2 * p) = ((1 + Real.cos β) / 2) ^ p := by
      rw [pow_mul, (half_angle β).1]
    have e2 : Real.sin (β / 2) ^ (2 * q) = ((1 - Real.cos β) / 2) ^ q := by
      rw [pow_mul, (half_angle β).2]
    rw [e1, e2]
  exact intervalIntegral.integral_congr hconj

theorem main : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woBeta := by
  intro p q
  rw [red, key]


end SphereLib.Wigner.Internal.IntegralOrthogonality.Beta
