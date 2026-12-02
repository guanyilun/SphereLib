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

/-! The proof of `IntegralOrthogonality.Ode`. -/

namespace SphereLib.Wigner.Internal.IntegralOrthogonality.Ode

noncomputable def wo_shape (a b : ℕ) (β : ℝ) : ℝ := Real.cos (β / 2) ^ a * Real.sin (β / 2) ^ b

lemma wo_mul_pow (x : ℝ) (n : ℕ) : x * x ^ n = x ^ (1 + n) := by
  rw [mul_comm, ← pow_succ, add_comm]

lemma wo_shape_mul (a b c d : ℕ) (β : ℝ) :
    wo_shape a b β * wo_shape c d β = wo_shape (a + c) (b + d) β := by
  simp only [wo_shape]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add]

lemma wo_shape_eq_of {a a' b b' : ℕ} (β : ℝ) (h1 : a = a') (h2 : b = b') :
    wo_shape a b β = wo_shape a' b' β := by rw [h1, h2]

lemma wo_cos_half_hasDeriv (β : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (β / 2) * (1 / 2)) β := by
  have hinner : HasDerivAt (fun t : ℝ => t / 2) ((1 : ℝ) / 2) β :=
    (hasDerivAt_id' β).div_const 2
  exact (Real.hasDerivAt_cos (β / 2)).comp β hinner

lemma wo_sin_half_hasDeriv (β : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (β / 2) * (1 / 2)) β := by
  have hinner : HasDerivAt (fun t : ℝ => t / 2) ((1 : ℝ) / 2) β :=
    (hasDerivAt_id' β).div_const 2
  exact (Real.hasDerivAt_sin (β / 2)).comp β hinner

noncomputable def wo_h1 (a b : ℕ) (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-(a : ℝ) * wo_shape (a - 1) (b + 1) β + (b : ℝ) * wo_shape (a + 1) (b - 1) β)

lemma wo_shape_deriv_val (a b : ℕ) (β : ℝ) :
    ((a : ℝ) * Real.cos (β / 2) ^ (a - 1) * (-Real.sin (β / 2) * (1 / 2))) * Real.sin (β / 2) ^ b
      + Real.cos (β / 2) ^ a * ((b : ℝ) * Real.sin (β / 2) ^ (b - 1) * (Real.cos (β / 2) * (1 / 2)))
    = wo_h1 a b β := by
  have k1 : Real.cos (β / 2) ^ (a - 1) * Real.sin (β / 2) ^ b * Real.sin (β / 2)
      = Real.cos (β / 2) ^ (a - 1) * Real.sin (β / 2) ^ (b + 1) := by
    rw [mul_assoc, ← pow_succ]
  have k2 : Real.cos (β / 2) ^ a * (Real.sin (β / 2) ^ (b - 1) * Real.cos (β / 2))
      = Real.cos (β / 2) ^ (a + 1) * Real.sin (β / 2) ^ (b - 1) := by
    rw [mul_comm (Real.sin (β / 2) ^ (b - 1)), ← mul_assoc, ← pow_succ]
  have e1 : ((a : ℝ) * Real.cos (β / 2) ^ (a - 1) * (-Real.sin (β / 2) * (1 / 2)))
      * Real.sin (β / 2) ^ b
      = -((a : ℝ) * (1 / 2) * (Real.cos (β / 2) ^ (a - 1) * Real.sin (β / 2) ^ b
        * Real.sin (β / 2))) := by ring
  have e2 : Real.cos (β / 2) ^ a * ((b : ℝ) * Real.sin (β / 2) ^ (b - 1)
      * (Real.cos (β / 2) * (1 / 2)))
      = (b : ℝ) * (1 / 2) * (Real.cos (β / 2) ^ a * (Real.sin (β / 2) ^ (b - 1)
        * Real.cos (β / 2))) := by ring
  rw [e1, e2, k1, k2]
  simp only [wo_shape, wo_h1]
  ring

lemma wo_shape_hasDeriv (a b : ℕ) (β : ℝ) :
    HasDerivAt (fun t : ℝ => wo_shape a b t) (wo_h1 a b β) β := by
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2) ^ a)
      ((a : ℝ) * Real.cos (β / 2) ^ (a - 1) * (-Real.sin (β / 2) * (1 / 2))) β :=
    (wo_cos_half_hasDeriv β).pow a
  have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2) ^ b)
      ((b : ℝ) * Real.sin (β / 2) ^ (b - 1) * (Real.cos (β / 2) * (1 / 2))) β :=
    (wo_sin_half_hasDeriv β).pow b
  have h := hc.mul hs
  rw [wo_shape_deriv_val] at h
  exact h

lemma wo_shape_deriv_eq (a b : ℕ) (β : ℝ) :
    deriv (fun t : ℝ => wo_shape a b t) β = wo_h1 a b β :=
  (wo_shape_hasDeriv a b β).deriv

lemma wo_shape_differentiableAt (a b : ℕ) (β : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => wo_shape a b t) β :=
  (wo_shape_hasDeriv a b β).differentiableAt

lemma wo_h1_hasDeriv (a b : ℕ) (β : ℝ) :
    HasDerivAt (fun t : ℝ => wo_h1 a b t)
      ((1 / 2 : ℝ) * (-(a : ℝ) * wo_h1 (a - 1) (b + 1) β + (b : ℝ) * wo_h1 (a + 1) (b - 1) β)) β := by
  have h1 := (wo_shape_hasDeriv (a - 1) (b + 1) β).const_mul (-(a : ℝ))
  have h2 := (wo_shape_hasDeriv (a + 1) (b - 1) β).const_mul (b : ℝ)
  have h3 := h1.add h2
  have h4 := h3.const_mul (1 / 2 : ℝ)
  show HasDerivAt (fun t : ℝ => wo_h1 a b t) _ β
  rw [wo_h1]
  exact h4

lemma wo_sin_beta (β : ℝ) : Real.sin β = 2 * wo_shape 1 1 β := by
  have h := Real.sin_two_mul (β / 2)
  have e : 2 * (β / 2) = β := by field_simp
  rw [e] at h
  simp only [wo_shape, pow_one]
  rw [h]
  ring

lemma wo_cos_beta (β : ℝ) : Real.cos β = wo_shape 2 0 β - wo_shape 0 2 β := by
  have h := Real.cos_two_mul (β / 2)
  have e : 2 * (β / 2) = β := by field_simp
  rw [e] at h
  simp only [wo_shape, pow_zero, mul_one, one_mul]
  rw [h]
  rw [← Real.cos_sq_add_sin_sq (β / 2)]
  ring

lemma wo_sin_sq (β : ℝ) : Real.sin β ^ 2 = 4 * wo_shape 2 2 β := by
  rw [wo_sin_beta]
  simp only [wo_shape, pow_one]
  rw [mul_pow, mul_pow]
  norm_num

lemma wo_shift_a (a y : ℕ) (c : ℝ) (β : ℝ) :
    (a : ℝ) * c * wo_shape (1 + (a - 1)) y β = (a : ℝ) * c * wo_shape a y β := by
  by_cases ha : a = 0
  · subst ha; simp
  · have h : 1 + (a - 1) = a := by omega
    rw [h]

lemma wo_shift_b (b x : ℕ) (c : ℝ) (β : ℝ) :
    (b : ℝ) * c * wo_shape x (1 + (b - 1)) β = (b : ℝ) * c * wo_shape x b β := by
  by_cases hb : b = 0
  · subst hb; simp
  · have h : 1 + (b - 1) = b := by omega
    rw [h]

lemma wo_sin_mul_deriv_shape (a b : ℕ) (β : ℝ) :
    Real.sin β * deriv (fun t : ℝ => wo_shape a b t) β
      = -(a : ℝ) * wo_shape a (b + 2) β + (b : ℝ) * wo_shape (a + 2) b β := by
  rw [wo_sin_beta, wo_shape_deriv_eq]
  simp only [wo_shape, wo_h1, pow_one]
  have e1 : 2 * (Real.cos (β / 2) * Real.sin (β / 2)) *
      ((1 / 2 : ℝ) * (-(a : ℝ) * (Real.cos (β / 2) ^ (a - 1) * Real.sin (β / 2) ^ (b + 1))
        + (b : ℝ) * (Real.cos (β / 2) ^ (a + 1) * Real.sin (β / 2) ^ (b - 1))))
      = -((a : ℝ) * (Real.cos (β / 2) * Real.sin (β / 2) *
        (Real.cos (β / 2) ^ (a - 1) * Real.sin (β / 2) ^ (b + 1))))
        + (b : ℝ) * (Real.cos (β / 2) * Real.sin (β / 2) *
        (Real.cos (β / 2) ^ (a + 1) * Real.sin (β / 2) ^ (b - 1))) := by ring
  rw [e1]
  have e2 : Real.cos (β / 2) * Real.sin (β / 2) *
      (Real.cos (β / 2) ^ (a - 1) * Real.sin (β / 2) ^ (b + 1))
      = Real.cos (β / 2) ^ (1 + (a - 1)) * Real.sin (β / 2) ^ (1 + (b + 1)) := by
    rw [mul_mul_mul_comm, wo_mul_pow, wo_mul_pow]
  have e3 : Real.cos (β / 2) * Real.sin (β / 2) *
      (Real.cos (β / 2) ^ (a + 1) * Real.sin (β / 2) ^ (b - 1))
      = Real.cos (β / 2) ^ (1 + (a + 1)) * Real.sin (β / 2) ^ (1 + (b - 1)) := by
    rw [mul_mul_mul_comm, wo_mul_pow, wo_mul_pow]
  rw [e2, e3]
  have e4 : (a : ℝ) * (Real.cos (β / 2) ^ (1 + (a - 1)) * Real.sin (β / 2) ^ (1 + (b + 1)))
      = (a : ℝ) * (Real.cos (β / 2) ^ a * Real.sin (β / 2) ^ (b + 2)) := by
    by_cases ha : a = 0
    · subst ha; simp
    · have h1 : 1 + (a - 1) = a := by omega
      have h2 : 1 + (b + 1) = b + 2 := by omega
      rw [h1, h2]
  have e5 : (b : ℝ) * (Real.cos (β / 2) ^ (1 + (a + 1)) * Real.sin (β / 2) ^ (1 + (b - 1)))
      = (b : ℝ) * (Real.cos (β / 2) ^ (a + 2) * Real.sin (β / 2) ^ b) := by
    by_cases hb : b = 0
    · subst hb; simp
    · have h1 : 1 + (a + 1) = a + 2 := by omega
      have h2 : 1 + (b - 1) = b := by omega
      rw [h1, h2]
  rw [e4, e5]
  ring


lemma wo_shape_raise2a (a b : ℕ) (β : ℝ) :
    wo_shape (a + 2) b β = wo_shape (a + 4) b β + wo_shape (a + 2) (b + 2) β := by
  have h : Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
  have k1 : Real.cos (β / 2) ^ 2 = wo_shape 2 0 β := by simp [wo_shape, pow_zero, mul_one]
  have k2 : Real.sin (β / 2) ^ 2 = wo_shape 0 2 β := by simp [wo_shape, pow_zero, one_mul]
  have e : wo_shape (a + 2) b β
      = wo_shape (a + 2) b β * (Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2) := by rw [h, mul_one]
  rw [e, mul_add, k1, k2]
  have t1 : wo_shape (a + 2) b β * wo_shape 2 0 β = wo_shape (a + 4) b β :=
    (wo_shape_mul (a + 2) b 2 0 β).trans (wo_shape_eq_of β (by omega) (by omega))
  have t2 : wo_shape (a + 2) b β * wo_shape 0 2 β = wo_shape (a + 2) (b + 2) β :=
    (wo_shape_mul (a + 2) b 0 2 β).trans (wo_shape_eq_of β (by omega) (by omega))
  rw [t1, t2]

lemma wo_shape_raise2b (a b : ℕ) (β : ℝ) :
    wo_shape a (b + 2) β = wo_shape (a + 2) (b + 2) β + wo_shape a (b + 4) β := by
  have h : Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
  have k1 : Real.cos (β / 2) ^ 2 = wo_shape 2 0 β := by simp [wo_shape, pow_zero, mul_one]
  have k2 : Real.sin (β / 2) ^ 2 = wo_shape 0 2 β := by simp [wo_shape, pow_zero, one_mul]
  have e : wo_shape a (b + 2) β
      = wo_shape a (b + 2) β * (Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2) := by rw [h, mul_one]
  rw [e, mul_add, k1, k2]
  have t1 : wo_shape a (b + 2) β * wo_shape 2 0 β = wo_shape (a + 2) (b + 2) β :=
    (wo_shape_mul a (b + 2) 2 0 β).trans (wo_shape_eq_of β (by omega) (by omega))
  have t2 : wo_shape a (b + 2) β * wo_shape 0 2 β = wo_shape a (b + 4) β :=
    (wo_shape_mul a (b + 2) 0 2 β).trans (wo_shape_eq_of β (by omega) (by omega))
  rw [t1, t2]

lemma wo_shape_raise4 (a b : ℕ) (β : ℝ) :
    wo_shape a b β = wo_shape (a + 4) b β + 2 * wo_shape (a + 2) (b + 2) β + wo_shape a (b + 4) β := by
  have h : Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
  have q : (Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2) ^ 2
      = Real.cos (β / 2) ^ 4 + 2 * (Real.cos (β / 2) ^ 2 * Real.sin (β / 2) ^ 2)
          + Real.sin (β / 2) ^ 4 := by
    rw [add_sq]
    have u1 : (Real.cos (β / 2) ^ 2) ^ 2 = Real.cos (β / 2) ^ 4 := by rw [← pow_mul]
    have u2 : (Real.sin (β / 2) ^ 2) ^ 2 = Real.sin (β / 2) ^ 4 := by rw [← pow_mul]
    rw [u1, u2]
    ring
  have k0 : Real.cos (β / 2) ^ 4 = wo_shape 4 0 β := by simp [wo_shape, pow_zero, mul_one]
  have k2 : Real.cos (β / 2) ^ 2 * Real.sin (β / 2) ^ 2 = wo_shape 2 2 β := by simp [wo_shape]
  have k4 : Real.sin (β / 2) ^ 4 = wo_shape 0 4 β := by simp [wo_shape, pow_zero, one_mul]
  have e : wo_shape a b β
      = wo_shape a b β * (Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2) ^ 2 := by rw [h]; ring
  rw [e, q, mul_add, mul_add, k0, k2, k4]
  have t1 : wo_shape a b β * wo_shape 4 0 β = wo_shape (a + 4) b β :=
    (wo_shape_mul a b 4 0 β).trans (wo_shape_eq_of β (by omega) (by omega))
  have t2 : wo_shape a b β * (2 * wo_shape 2 2 β)
      = 2 * wo_shape (a + 2) (b + 2) β := by
    have j : wo_shape a b β * (2 * wo_shape 2 2 β) = 2 * (wo_shape a b β * wo_shape 2 2 β) := by ring
    rw [j]
    exact congrArg (fun z : ℝ => 2 * z) (wo_shape_mul a b 2 2 β)
  have t3 : wo_shape a b β * wo_shape 0 4 β = wo_shape a (b + 4) β :=
    (wo_shape_mul a b 0 4 β).trans (wo_shape_eq_of β (by omega) (by omega))
  rw [t1, t2, t3]

lemma wo_shape_second (a b : ℕ) (β : ℝ) :
    deriv (fun t : ℝ => Real.sin t * deriv (fun c : ℝ => wo_shape a b c) t) β * Real.sin β
      = (a : ℝ) ^ 2 * wo_shape a (b + 4) β
          - ((2 : ℝ) * a * b + 2 * a + 2 * b) * wo_shape (a + 2) (b + 2) β
          + (b : ℝ) ^ 2 * wo_shape (a + 4) b β := by
  have hfun : (fun t : ℝ => Real.sin t * deriv (fun c : ℝ => wo_shape a b c) t)
      = fun t : ℝ => -(a : ℝ) * wo_shape a (b + 2) t + (b : ℝ) * wo_shape (a + 2) b t :=
    funext fun t => wo_sin_mul_deriv_shape a b t
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ => -(a : ℝ) * wo_shape a (b + 2) t + (b : ℝ) * wo_shape (a + 2) b t)
      (-(a : ℝ) * wo_h1 a (b + 2) β + (b : ℝ) * wo_h1 (a + 2) b β) β :=
    (wo_shape_hasDeriv a (b + 2) β).const_mul (-(a : ℝ)) |>.add
      ((wo_shape_hasDeriv (a + 2) b β).const_mul (b : ℝ))
  rw [hd.deriv]
  have p1 : Real.sin β * wo_h1 a (b + 2) β
      = -(a : ℝ) * wo_shape a (b + 2 + 2) β + ((b + 2 : ℕ) : ℝ) * wo_shape (a + 2) (b + 2) β := by
    rw [← wo_shape_deriv_eq a (b + 2) β]
    exact wo_sin_mul_deriv_shape a (b + 2) β
  have p2 : Real.sin β * wo_h1 (a + 2) b β
      = -((a + 2 : ℕ) : ℝ) * wo_shape (a + 2) (b + 2) β + (b : ℝ) * wo_shape (a + 2 + 2) b β := by
    rw [← wo_shape_deriv_eq (a + 2) b β]
    exact wo_sin_mul_deriv_shape (a + 2) b β
  have e : (-(a : ℝ) * wo_h1 a (b + 2) β + (b : ℝ) * wo_h1 (a + 2) b β) * Real.sin β
      = -(a : ℝ) * (Real.sin β * wo_h1 a (b + 2) β)
          + (b : ℝ) * (Real.sin β * wo_h1 (a + 2) b β) := by ring
  rw [e, p1, p2]
  have n1 : b + 2 + 2 = b + 4 := by omega
  have n2 : a + 2 + 2 = a + 4 := by omega
  rw [n1, n2]
  push_cast
  ring

noncomputable def wo_b1 (m m' : ℤ) (_x y : ℤ) : ℝ := ((y ^ 2 - (m - m') ^ 2 : ℤ) : ℝ)

noncomputable def wo_b2 (l : ℕ) (m m' : ℤ) (x y : ℤ) : ℝ :=  -- x y: the term exponents
  ((-(2 * x * y + 2 * x + 2 * y) - 2 * (m ^ 2 + m' ^ 2) + 4 * (l : ℤ) * ((l : ℤ) + 1) : ℤ) : ℝ)

noncomputable def wo_b3 (m m' : ℤ) (x _y : ℤ) : ℝ := ((x ^ 2 - (m + m') ^ 2 : ℤ) : ℝ)

noncomputable def wo_rho (l : ℕ) (m m' : ℤ) (a b : ℕ) (β : ℝ) : ℝ :=
  ((a : ℝ) ^ 2 * wo_shape a (b + 4) β
      - ((2 : ℝ) * a * b + 2 * a + 2 * b) * wo_shape (a + 2) (b + 2) β
      + (b : ℝ) ^ 2 * wo_shape (a + 4) b β)
    - (((m : ℝ) ^ 2 + (m' : ℝ) ^ 2 - 2 * m * m' * Real.cos β) * wo_shape a b β)
    + ((l : ℝ) * (l + 1) * Real.sin β ^ 2 * wo_shape a b β)

lemma wo_rho_deriv (l : ℕ) (m m' : ℤ) (a b : ℕ) (β : ℝ) :
    deriv (fun t : ℝ => Real.sin t * deriv (fun c : ℝ => wo_shape a b c) t) β * Real.sin β
      - (((m : ℝ) ^ 2 + (m' : ℝ) ^ 2 - 2 * m * m' * Real.cos β) * wo_shape a b β)
      + ((l : ℝ) * (l + 1) * Real.sin β ^ 2 * wo_shape a b β)
    = wo_rho l m m' a b β := by
  rw [wo_shape_second]
  rfl

lemma wo_rho_beta (l : ℕ) (m m' : ℤ) (a b : ℕ) (β : ℝ) :
    wo_rho l m m' a b β
      = wo_b1 m m' a b * wo_shape (a + 4) b β
        + wo_b2 l m m' a b * wo_shape (a + 2) (b + 2) β
        + wo_b3 m m' a b * wo_shape a (b + 4) β := by
  simp only [wo_rho]
  rw [wo_cos_beta, wo_sin_sq]
  have c1 : (wo_shape 2 0 β - wo_shape 0 2 β) * wo_shape a b β
      = wo_shape (a + 2) b β - wo_shape a (b + 2) β := by
    rw [sub_mul]
    have t1 : wo_shape 2 0 β * wo_shape a b β = wo_shape (a + 2) b β :=
      (wo_shape_mul 2 0 a b β).trans (wo_shape_eq_of β (by omega) (by omega))
    have t2 : wo_shape 0 2 β * wo_shape a b β = wo_shape a (b + 2) β :=
      (wo_shape_mul 0 2 a b β).trans (wo_shape_eq_of β (by omega) (by omega))
    rw [t1, t2]
  have c2 : wo_shape 2 2 β * wo_shape a b β = wo_shape (a + 2) (b + 2) β :=
    (wo_shape_mul 2 2 a b β).trans (wo_shape_eq_of β (by omega) (by omega))
  have d1 : (((m : ℝ) ^ 2 + (m' : ℝ) ^ 2 - 2 * m * m' * (wo_shape 2 0 β - wo_shape 0 2 β))
      * wo_shape a b β)
      = ((m : ℝ) ^ 2 + (m' : ℝ) ^ 2) * wo_shape a b β
          - 2 * m * m' * ((wo_shape 2 0 β - wo_shape 0 2 β) * wo_shape a b β) := by ring
  have d2 : ((l : ℝ) * (l + 1) * (4 * wo_shape 2 2 β) * wo_shape a b β)
      = 4 * ((l : ℝ) * (l + 1)) * (wo_shape 2 2 β * wo_shape a b β) := by ring
  rw [d1, d2, c1, c2]
  rw [wo_shape_raise4 a b β, wo_shape_raise2a a b β, wo_shape_raise2b a b β]
  simp only [wo_b1, wo_b2, wo_b3]
  push_cast
  ring


noncomputable def wo_kkz (l : ℕ) (m m' : ℤ) (s : ℤ) : ℝ :=
  (-1 : ℝ) ^ (m' - m + s).natAbs *
    ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - s) * SphereLib.Wigner.invFacZ s *
        SphereLib.Wigner.invFacZ (m' - m + s) * SphereLib.Wigner.invFacZ ((l : ℤ) - m' - s) : ℚ) : ℝ)

noncomputable def wo_kk (l : ℕ) (m m' : ℤ) (s : ℕ) : ℝ := wo_kkz l m m' s

noncomputable def wo_aaz (l : ℕ) (m m' : ℤ) (s : ℤ) : ℤ := 2 * (l : ℤ) + m - m' - 2 * s

noncomputable def wo_bbz (l : ℕ) (m m' : ℤ) (s : ℤ) : ℤ := m' - m + 2 * s

noncomputable def wo_aa (l : ℕ) (m m' : ℤ) (s : ℕ) : ℕ := (wo_aaz l m m' s).toNat

noncomputable def wo_bb (l : ℕ) (m m' : ℤ) (s : ℕ) : ℕ := (wo_bbz l m m' s).toNat

noncomputable def wo_vshape (l : ℕ) (m m' : ℤ) (v : ℤ) (β : ℝ) : ℝ :=
  wo_shape ((wo_aaz l m m' v + 2).toNat) ((wo_bbz l m m' v + 2).toNat) β

noncomputable def wo_C (l : ℕ) (m m' : ℤ) : ℝ :=
  Real.sqrt ((SphereLib.Wigner.facZ (l + m') * SphereLib.Wigner.facZ (l - m') *
    SphereLib.Wigner.facZ (l + m) * SphereLib.Wigner.facZ (l - m) : ℚ) : ℝ)

lemma wo_smallD_eq (l : ℕ) (m m' : ℤ) (β : ℝ) :
    SphereLib.Wigner.smallD l m' m β
      = wo_C l m m' * ∑ s ∈ Finset.range (2 * l + 1),
          wo_kk l m m' s * wo_shape (wo_aa l m m' s) (wo_bb l m m' s) β := by
  simp only [SphereLib.Wigner.smallD, wo_C]
  congr 1
  apply Finset.sum_congr rfl
  intro s _hs
  simp only [wo_kk, wo_kkz, wo_aa, wo_bb, wo_shape, wo_aaz, wo_bbz]
  ring

lemma wo_invFacZ_mul (z : ℤ) :
    (z : ℚ) * SphereLib.Wigner.invFacZ z = SphereLib.Wigner.invFacZ (z - 1) := by
  by_cases hz : 0 ≤ z
  · by_cases h1 : 1 ≤ z
    · have hz' : 0 ≤ z - 1 := by omega
      have hzt : z.toNat = (z - 1).toNat + 1 := by omega
      rw [SphereLib.Wigner.invFacZ_nonneg hz, SphereLib.Wigner.invFacZ_nonneg hz', hzt,
        Nat.factorial_succ]
      push_cast
      have e4 : (z : ℚ) = (((z.toNat : ℤ) : ℚ)) := by rw [Int.toNat_of_nonneg hz]
      have e5 : (((z.toNat : ℤ) : ℚ)) = ((((z - 1).toNat + 1 : ℕ) : ℚ)) := by rw [hzt]; rfl
      have e6 : ((((z - 1).toNat + 1 : ℕ) : ℚ))
          = (((z - 1).toNat : ℕ) : ℚ) + 1 := by push_cast; rfl
      have hzz : (z : ℚ) = (((z - 1).toNat : ℕ) : ℚ) + 1 := e4.trans (e5.trans e6)
      rw [hzz]
      have hN : ((((z - 1).toNat : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      have hF : ((((z - 1).toNat.factorial : ℕ) : ℚ)) ≠ 0 := by positivity
      field_simp [hN, hF]
      try ring
    · have he : z = 0 := by omega
      subst he
      rw [SphereLib.Wigner.invFacZ_zero]
      have hneg : (0 : ℤ) - 1 < 0 := by norm_num
      rw [SphereLib.Wigner.invFacZ_neg hneg]
      ring
  · have hzz : z < 0 := by omega
    have hz' : z - 1 < 0 := by omega
    rw [SphereLib.Wigner.invFacZ_neg hzz, SphereLib.Wigner.invFacZ_neg hz']
    ring

lemma wo_invFacZ_shift (z : ℤ) :
    ((z + 1 : ℤ) : ℚ) * SphereLib.Wigner.invFacZ (z + 1) = SphereLib.Wigner.invFacZ z := by
  have h := wo_invFacZ_mul (z + 1)
  have h2 : (z + 1 : ℤ) - 1 = z := by ring
  rw [h2] at h
  exact h

lemma wo_qq_rat (l : ℕ) (m m' : ℤ) (t : ℤ) :
    (SphereLib.Wigner.invFacZ ((l : ℤ) + m - (t + 1)) * SphereLib.Wigner.invFacZ (t + 1) *
        SphereLib.Wigner.invFacZ (m' - m + (t + 1)) * SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (t + 1)) : ℚ) *
      (((t + 1) * (m' - m + t + 1) : ℤ) : ℚ)
    = (SphereLib.Wigner.invFacZ ((l : ℤ) + m - t) * SphereLib.Wigner.invFacZ t *
        SphereLib.Wigner.invFacZ (m' - m + t) * SphereLib.Wigner.invFacZ ((l : ℤ) - m' - t) : ℚ) *
      ((((l : ℤ) + m - t) * ((l : ℤ) - m' - t) : ℤ) : ℚ) := by
  have E1 : (l : ℤ) + m - (t + 1) = (l : ℤ) + m - t - 1 := by ring
  have E2 : (l : ℤ) - m' - (t + 1) = (l : ℤ) - m' - t - 1 := by ring
  rw [E1, E2]
  push_cast
  rw [← wo_invFacZ_mul ((l : ℤ) + m - t), ← wo_invFacZ_mul ((l : ℤ) - m' - t),
    ← wo_invFacZ_shift t, ← wo_invFacZ_shift (m' - m + t)]
  push_cast
  ac_rfl

lemma wo_qq (l : ℕ) (m m' : ℤ) (t : ℤ) :
    (((SphereLib.Wigner.invFacZ ((l : ℤ) + m - (t + 1)) * SphereLib.Wigner.invFacZ (t + 1) *
          SphereLib.Wigner.invFacZ (m' - m + (t + 1)) *
          SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (t + 1)) : ℚ)) : ℝ) *
      (((((t + 1) * (m' - m + t + 1) : ℤ)) : ℝ))
    = (((SphereLib.Wigner.invFacZ ((l : ℤ) + m - t) * SphereLib.Wigner.invFacZ t *
          SphereLib.Wigner.invFacZ (m' - m + t) * SphereLib.Wigner.invFacZ ((l : ℤ) - m' - t) : ℚ)) : ℝ) *
      ((((((l : ℤ) + m - t) * ((l : ℤ) - m' - t) : ℤ)) : ℝ)) := by
  have h := congrArg ((↑) : ℚ → ℝ) (wo_qq_rat l m m' t)
  push_cast at h ⊢
  exact h

lemma wo_sign_shift (z : ℤ) : (-1 : ℝ) ^ (z + 1).natAbs = -(-1 : ℝ) ^ z.natAbs := by
  by_cases hz : 0 ≤ z
  · have h : (z + 1).natAbs = z.natAbs + 1 := by omega
    rw [h, pow_succ]
    ring
  · have hzz : z < 0 := by omega
    have h : (z + 1).natAbs + 1 = z.natAbs := by omega
    have hp : (-1 : ℝ) ^ z.natAbs = (-1 : ℝ) ^ ((z + 1).natAbs + 1) := by rw [← h]
    rw [pow_succ] at hp
    have h1 : (-1 : ℝ) ^ (z + 1).natAbs = -(-1 : ℝ) ^ z.natAbs := by
      rw [hp]
      ring
    exact h1

lemma wo_kkz_rec (l : ℕ) (m m' : ℤ) (t : ℤ) :
    wo_kkz l m m' (t + 1) * ((((t + 1) * (m' - m + t + 1) : ℤ)) : ℝ)
      + wo_kkz l m m' t * (((((l : ℤ) + m - t) * ((l : ℤ) - m' - t) : ℤ)) : ℝ) = 0 := by
  have sgn : (-1 : ℝ) ^ (m' - m + (t + 1)).natAbs = -(-1 : ℝ) ^ (m' - m + t).natAbs := by
    have h := wo_sign_shift (m' - m + t)
    rw [show (m' - m + t) + 1 = m' - m + (t + 1) by ring] at h
    exact h
  simp only [wo_kkz]
  rw [sgn]
  push_cast
  have qq := wo_qq l m m' t
  push_cast at qq
  simp only [mul_assoc] at qq ⊢
  rw [qq]
  ring

lemma wo_e1 (l : ℕ) (m m' : ℤ) (t : ℤ) :
    (wo_aaz l m m' t) ^ 2 - (m + m') ^ 2
      = 4 * ((l : ℤ) + m - t) * ((l : ℤ) - m' - t) := by
  simp only [wo_aaz]
  ring

lemma wo_e2 (l : ℕ) (m m' : ℤ) (t : ℤ) :
    (wo_bbz l m m' (t + 2)) ^ 2 - (m - m') ^ 2
      = 4 * (t + 2) * (m' - m + t + 2) := by
  simp only [wo_bbz]
  ring

lemma wo_e3 (l : ℕ) (m m' : ℤ) (t : ℤ) :
    (-(2 * wo_aaz l m m' (t + 1) * wo_bbz l m m' (t + 1)
        + 2 * wo_aaz l m m' (t + 1) + 2 * wo_bbz l m m' (t + 1))
      - 2 * (m ^ 2 + m' ^ 2) + 4 * (l : ℤ) * ((l : ℤ) + 1))
      = 4 * (t + 1) * (m' - m + t + 1)
          + 4 * ((l : ℤ) + m - (t + 1)) * ((l : ℤ) - m' - (t + 1)) := by
  simp only [wo_aaz, wo_bbz]
  ring

lemma wo_b3_eq (l : ℕ) (m m' : ℤ) (t : ℤ) :
    wo_b3 m m' (wo_aaz l m m' t) (wo_bbz l m m' t)
      = (4 : ℝ) * (((((l : ℤ) + m - t) * ((l : ℤ) - m' - t) : ℤ)) : ℝ) := by
  simp only [wo_b3]
  rw [wo_e1 l m m' t]
  push_cast
  ring

lemma wo_b1_eq (l : ℕ) (m m' : ℤ) (t : ℤ) :
    wo_b1 m m' (wo_aaz l m m' (t + 2)) (wo_bbz l m m' (t + 2))
      = (4 : ℝ) * ((((t + 2) * (m' - m + t + 2) : ℤ) : ℝ)) := by
  simp only [wo_b1]
  rw [wo_e2 l m m' t]
  push_cast
  ring

lemma wo_b2_eq (l : ℕ) (m m' : ℤ) (t : ℤ) :
    wo_b2 l m m' (wo_aaz l m m' (t + 1)) (wo_bbz l m m' (t + 1))
      = (4 : ℝ) * ((((t + 1) * (m' - m + t + 1) : ℤ) : ℝ))
          + (4 : ℝ) * ((((((l : ℤ) + m - (t + 1)) * ((l : ℤ) - m' - (t + 1)) : ℤ)) : ℝ)) := by
  simp only [wo_b2]
  rw [wo_e3 l m m' t]
  push_cast
  ring

lemma wo_master (l : ℕ) (m m' : ℤ) (t : ℤ) :
    wo_kkz l m m' t * wo_b3 m m' (wo_aaz l m m' t) (wo_bbz l m m' t)
      + wo_kkz l m m' (t + 1) * wo_b2 l m m' (wo_aaz l m m' (t + 1)) (wo_bbz l m m' (t + 1))
      + wo_kkz l m m' (t + 2) * wo_b1 m m' (wo_aaz l m m' (t + 2)) (wo_bbz l m m' (t + 2)) = 0 := by
  rw [wo_b3_eq, wo_b2_eq, wo_b1_eq]
  push_cast
  have r1 := wo_kkz_rec l m m' t
  have r2 := wo_kkz_rec l m m' (t + 1)
  push_cast at r1 r2
  have ek : wo_kkz l m m' (t + 2) = wo_kkz l m m' (t + 1 + 1) := by
    rw [show (t + 2 : ℤ) = t + 1 + 1 by ring]
  rw [ek]
  linear_combination 4 * r1 + 4 * r2


noncomputable def wo_h2 (a b : ℕ) (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-(a : ℝ) * wo_h1 (a - 1) (b + 1) β + (b : ℝ) * wo_h1 (a + 1) (b - 1) β)

lemma wo_rho_split (l : ℕ) (m m' : ℤ) (a b : ℕ) (β : ℝ) :
    (Real.cos β * (Real.sin β * wo_h1 a b β) + Real.sin β * (Real.sin β * wo_h2 a b β))
      - (((m : ℝ) ^ 2 + (m' : ℝ) ^ 2 - 2 * m * m' * Real.cos β) * wo_shape a b β)
      + ((l : ℝ) * (l + 1) * Real.sin β ^ 2 * wo_shape a b β)
    = wo_rho l m m' a b β := by
  have d1 : deriv (fun t : ℝ => Real.sin t * wo_h1 a b t) β
      = Real.cos β * wo_h1 a b β + Real.sin β * wo_h2 a b β :=
    (Real.hasDerivAt_sin β).mul (wo_h1_hasDeriv a b β) |>.deriv
  have fe : (fun t : ℝ => Real.sin t * wo_h1 a b t)
      = fun t : ℝ => Real.sin t * deriv (fun c : ℝ => wo_shape a b c) t :=
    funext fun t => by rw [wo_shape_deriv_eq]
  rw [fe] at d1
  have hr := wo_rho_deriv l m m' a b β
  rw [d1] at hr
  have e : (Real.cos β * wo_h1 a b β + Real.sin β * wo_h2 a b β) * Real.sin β
      = Real.cos β * (Real.sin β * wo_h1 a b β) + Real.sin β * (Real.sin β * wo_h2 a b β) := by ring
  rw [e] at hr
  exact hr

lemma wo_sum_rho (S : Finset ℕ) (κ : ℕ → ℝ) (a b : ℕ → ℕ) (l : ℕ) (m m' : ℤ) (β : ℝ) :
    (deriv (fun t : ℝ => Real.sin t * deriv (fun x : ℝ => ∑ s ∈ S, κ s * wo_shape (a s) (b s) x) t) β)
        * Real.sin β
      - (((m : ℝ) ^ 2 + (m' : ℝ) ^ 2 - 2 * m * m' * Real.cos β)
          * (∑ s ∈ S, κ s * wo_shape (a s) (b s) β))
      + ((l : ℝ) * (l + 1) * Real.sin β ^ 2 * (∑ s ∈ S, κ s * wo_shape (a s) (b s) β))
    = ∑ s ∈ S, κ s * wo_rho l m m' (a s) (b s) β := by
  have hFd : ∀ x : ℝ, deriv (fun y : ℝ => ∑ s ∈ S, κ s * wo_shape (a s) (b s) y) x
      = ∑ s ∈ S, κ s * wo_h1 (a s) (b s) x := by
    intro x
    have h : deriv (∑ s ∈ S, fun y : ℝ => κ s * wo_shape (a s) (b s) y) x
        = ∑ s ∈ S, κ s * wo_h1 (a s) (b s) x :=
      (HasDerivAt.sum
        (fun s _hs => (wo_shape_hasDeriv (a s) (b s) x).const_mul (κ s))).deriv
    have hh : (∑ s ∈ S, fun y : ℝ => κ s * wo_shape (a s) (b s) y)
        = fun y : ℝ => ∑ s ∈ S, κ s * wo_shape (a s) (b s) y := by
      funext y
      simp
    rw [hh] at h
    exact h
  have fe1 : (fun t : ℝ => Real.sin t * deriv (fun x : ℝ => ∑ s ∈ S, κ s * wo_shape (a s) (b s) x) t)
      = fun t : ℝ => Real.sin t * (∑ s ∈ S, κ s * wo_h1 (a s) (b s) t) :=
    funext fun t => by rw [hFd]
  rw [fe1]
  have fe2 : (fun t : ℝ => Real.sin t * (∑ s ∈ S, κ s * wo_h1 (a s) (b s) t))
      = fun t : ℝ => ∑ s ∈ S, Real.sin t * (κ s * wo_h1 (a s) (b s) t) :=
    funext fun t => by rw [Finset.mul_sum]
  rw [fe2]
  have hd : deriv (fun t : ℝ => ∑ s ∈ S, Real.sin t * (κ s * wo_h1 (a s) (b s) t)) β
      = ∑ s ∈ S, (Real.cos β * (κ s * wo_h1 (a s) (b s) β)
          + Real.sin β * (κ s * wo_h2 (a s) (b s) β)) := by
    have h : deriv (∑ s ∈ S, fun t : ℝ => Real.sin t * (κ s * wo_h1 (a s) (b s) t)) β
        = ∑ s ∈ S, (Real.cos β * (κ s * wo_h1 (a s) (b s) β)
            + Real.sin β * (κ s * wo_h2 (a s) (b s) β)) :=
      (HasDerivAt.sum (fun s _hs => (Real.hasDerivAt_sin β).mul
        ((wo_h1_hasDeriv (a s) (b s) β).const_mul (κ s)))).deriv
    have hh : (∑ s ∈ S, fun t : ℝ => Real.sin t * (κ s * wo_h1 (a s) (b s) t))
        = fun t : ℝ => ∑ s ∈ S, Real.sin t * (κ s * wo_h1 (a s) (b s) t) := by
      funext t
      simp
    rw [hh] at h
    exact h
  rw [hd]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _hs
  have h := wo_rho_split l m m' (a s) (b s) β
  rw [← h]
  ring

lemma wo_kkz_zero_of_neg (l : ℕ) (m m' : ℤ) (s : ℤ) (hs : s < 0) : wo_kkz l m m' s = 0 := by
  simp only [wo_kkz]
  rw [SphereLib.Wigner.invFacZ_neg hs]
  push_cast
  ring

lemma wo_kkz_zero_of_big (l : ℕ) (m m' : ℤ) (s : ℤ) (hm' : |m'| ≤ (l : ℤ)) (hm : |m| ≤ (l : ℤ))
    (hs : 2 * (l : ℤ) + 1 ≤ s) : wo_kkz l m m' s = 0 := by
  have ha := abs_le.mp hm'
  have hb := abs_le.mp hm
  have h : (l : ℤ) - m' - s < 0 := by omega
  simp only [wo_kkz]
  rw [SphereLib.Wigner.invFacZ_neg h]
  push_cast
  ring

lemma wo_kkz_zero_of_notgood (l : ℕ) (m m' : ℤ) (s : ℤ)
    (h : ¬ (0 ≤ (l : ℤ) + m - s ∧ 0 ≤ s ∧ 0 ≤ m' - m + s ∧ 0 ≤ (l : ℤ) - m' - s)) :
    wo_kkz l m m' s = 0 := by
  rw [not_and_or, not_and_or, not_and_or] at h
  rcases h with h | h | h | h
  · have : (l : ℤ) + m - s < 0 := by omega
    simp only [wo_kkz]
    rw [SphereLib.Wigner.invFacZ_neg this]
    push_cast
    ring
  · have : s < 0 := by omega
    exact wo_kkz_zero_of_neg l m m' s this
  · have : m' - m + s < 0 := by omega
    simp only [wo_kkz]
    rw [SphereLib.Wigner.invFacZ_neg this]
    push_cast
    ring
  · have : (l : ℤ) - m' - s < 0 := by omega
    simp only [wo_kkz]
    rw [SphereLib.Wigner.invFacZ_neg this]
    push_cast
    ring

lemma wo_good_exps (l : ℕ) (m m' : ℤ) (s : ℕ)
    (h : 0 ≤ (l : ℤ) + m - (s : ℤ) ∧ 0 ≤ (s : ℤ) ∧ 0 ≤ m' - m + (s : ℤ) ∧ 0 ≤ (l : ℤ) - m' - (s : ℤ)) :
    0 ≤ wo_aaz l m m' s ∧ 0 ≤ wo_bbz l m m' s := by
  simp only [wo_aaz, wo_bbz] at *
  omega

lemma wo_sum_ite3 (S : Finset ℤ) (x y z : ℤ) (f : ℤ → ℝ)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (∑ v ∈ S, (if v = x then f x else if v = y then f y else if v = z then f z else 0))
      = f x + f y + f z := by
  have key : ∀ v : ℤ, (if v = x then f x else if v = y then f y else if v = z then f z else 0)
      = (if v = x then f x else 0) + (if v = y then f y else 0) + (if v = z then f z else 0) := by
    intro v
    by_cases hv1 : v = x
    · subst hv1
      simp only [if_pos rfl, if_neg hxy, if_neg hxz]
      ring
    · by_cases hv2 : v = y
      · subst hv2
        simp only [if_pos rfl, if_neg (Ne.symm hxy), if_neg hyz]
        ring
      · by_cases hv3 : v = z
        · subst hv3
          simp only [if_pos rfl, if_neg (Ne.symm hxz), if_neg (Ne.symm hyz)]
          ring
        · simp only [if_neg hv1, if_neg hv2, if_neg hv3]
          ring
  conv_lhs => rw [Finset.sum_congr rfl (fun v _hv => key v)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [hx, hy, hz]

lemma wo_sum_ite_cast (N : ℕ) (w : ℤ) (f : ℕ → ℝ) :
    (∑ s ∈ Finset.range N, (if (s : ℤ) = w then f s else 0))
      = if 0 ≤ w ∧ w < N then f w.toNat else 0 := by
  by_cases hw : 0 ≤ w ∧ w < N
  · obtain ⟨hw1, hw2⟩ := hw
    have hmem : w.toNat ∈ Finset.range N := by
      simp only [Finset.mem_range]
      omega
    have h2 : (∑ s ∈ Finset.range N, (if (s : ℤ) = w then f s else 0))
        = ∑ s ∈ Finset.range N, (if s = w.toNat then f s else 0) := by
      apply Finset.sum_congr rfl
      intro s hs
      by_cases hss : (s : ℤ) = w
      · have : s = w.toNat := by omega
        rw [if_pos hss, if_pos this]
      · have : s ≠ w.toNat := by
          intro hh
          apply hss
          have e1 : ((s : ℕ) : ℤ) = ((w.toNat : ℕ) : ℤ) := congrArg ((↑) : ℕ → ℤ) hh
          rw [e1, Int.toNat_of_nonneg hw1]
        rw [if_neg hss, if_neg this]
    rw [h2]
    rw [Finset.sum_ite_eq_of_mem' _ _ _ hmem]
    rw [if_pos ⟨hw1, hw2⟩]
  · have h3 : (∑ s ∈ Finset.range N, (if (s : ℤ) = w then f s else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rw [if_neg]
      intro hh
      apply hw
      constructor
      · omega
      · simp only [Finset.mem_range] at hs
        omega
    rw [h3, if_neg hw]


noncomputable def wo_M (l : ℕ) (m m' : ℤ) (s : ℕ) (v : ℤ) : ℝ :=
  if v = (s : ℤ) - 1 then wo_kk l m m' s * wo_b1 m m' (wo_aaz l m m' s) (wo_bbz l m m' s)
  else if v = (s : ℤ) then wo_kk l m m' s * wo_b2 l m m' (wo_aaz l m m' s) (wo_bbz l m m' s)
  else if v = (s : ℤ) + 1 then wo_kk l m m' s * wo_b3 m m' (wo_aaz l m m' s) (wo_bbz l m m' s)
  else 0

lemma wo_vshape_core (l : ℕ) (m m' : ℤ) (s : ℤ) (a b : ℕ) (β : ℝ)
    (e1 : wo_aaz l m m' s + 2 = (a : ℤ)) (e2 : wo_bbz l m m' s + 2 = (b : ℤ)) :
    wo_shape a b β = wo_vshape l m m' s β := by
  simp only [wo_vshape]
  apply wo_shape_eq_of β
  · rw [e1]; rfl
  · rw [e2]; rfl

lemma wo_vshape_s (l : ℕ) (m m' : ℤ) (s : ℕ) (β : ℝ) (ha : 0 ≤ wo_aaz l m m' s)
    (hb : 0 ≤ wo_bbz l m m' s) :
    wo_shape (wo_aa l m m' s + 2) (wo_bb l m m' s + 2) β = wo_vshape l m m' (s : ℤ) β := by
  have hA : ((wo_aa l m m' s : ℕ) : ℤ) = wo_aaz l m m' s := Int.toNat_of_nonneg ha
  have hB : ((wo_bb l m m' s : ℕ) : ℤ) = wo_bbz l m m' s := Int.toNat_of_nonneg hb
  refine wo_vshape_core l m m' (s : ℤ) (wo_aa l m m' s + 2) (wo_bb l m m' s + 2) β ?_ ?_
  · simp only [wo_aaz, wo_aa] at *
    omega
  · simp only [wo_aaz, wo_aa] at *
    omega

lemma wo_vshape_sm1 (l : ℕ) (m m' : ℤ) (s : ℕ) (β : ℝ) (ha : 0 ≤ wo_aaz l m m' s)
    (hb : 0 ≤ wo_bbz l m m' s) :
    wo_shape (wo_aa l m m' s + 4) (wo_bb l m m' s) β = wo_vshape l m m' ((s : ℤ) - 1) β := by
  have hA : ((wo_aa l m m' s : ℕ) : ℤ) = wo_aaz l m m' s := Int.toNat_of_nonneg ha
  have hB : ((wo_bb l m m' s : ℕ) : ℤ) = wo_bbz l m m' s := Int.toNat_of_nonneg hb
  refine wo_vshape_core l m m' ((s : ℤ) - 1) (wo_aa l m m' s + 4) (wo_bb l m m' s) β ?_ ?_
  · simp only [wo_aaz, wo_aa] at *
    omega
  · simp only [wo_aaz, wo_bbz, wo_aa, wo_bb] at *
    omega

lemma wo_vshape_sp1 (l : ℕ) (m m' : ℤ) (s : ℕ) (β : ℝ) (ha : 0 ≤ wo_aaz l m m' s)
    (hb : 0 ≤ wo_bbz l m m' s) :
    wo_shape (wo_aa l m m' s) (wo_bb l m m' s + 4) β = wo_vshape l m m' ((s : ℤ) + 1) β := by
  have hA : ((wo_aa l m m' s : ℕ) : ℤ) = wo_aaz l m m' s := Int.toNat_of_nonneg ha
  have hB : ((wo_bb l m m' s : ℕ) : ℤ) = wo_bbz l m m' s := Int.toNat_of_nonneg hb
  refine wo_vshape_core l m m' ((s : ℤ) + 1) (wo_aa l m m' s) (wo_bb l m m' s + 4) β ?_ ?_
  · simp only [wo_aaz, wo_aa] at *
    omega
  · simp only [wo_bbz, wo_bb] at *
    omega

lemma wo_term_split (l : ℕ) (m m' : ℤ) (s : ℕ) (β : ℝ) (hm' : |m'| ≤ (l : ℤ)) (hm : |m| ≤ (l : ℤ)) :
    wo_kk l m m' s * wo_rho l m m' (wo_aa l m m' s) (wo_bb l m m' s) β
      = ∑ v ∈ Finset.Ico (-1 : ℤ) (2 * l + 4), wo_M l m m' s v * wo_vshape l m m' v β := by
  by_cases hk : wo_kk l m m' s = 0
  · rw [hk, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro v _hv
    simp [wo_M, hk]
  · have hgood : 0 ≤ (l : ℤ) + m - (s : ℤ) ∧ 0 ≤ (s : ℤ) ∧ 0 ≤ m' - m + (s : ℤ)
        ∧ 0 ≤ (l : ℤ) - m' - (s : ℤ) := by
      by_contra hc
      exact hk (wo_kkz_zero_of_notgood l m m' s hc)
    have ha : 0 ≤ wo_aaz l m m' s ∧ 0 ≤ wo_bbz l m m' s := wo_good_exps l m m' s hgood
    have hA : ((wo_aa l m m' s : ℕ) : ℤ) = wo_aaz l m m' s := Int.toNat_of_nonneg ha.1
    have hB : ((wo_bb l m m' s : ℕ) : ℤ) = wo_bbz l m m' s := Int.toNat_of_nonneg ha.2
    have hle : (s : ℤ) ≤ 2 * (l : ℤ) := by
      have ha1 := abs_le.mp hm'
      have ha2 := abs_le.mp hm
      omega
    have hrw : wo_b1 m m' ((wo_aa l m m' s : ℕ) : ℤ) ((wo_bb l m m' s : ℕ) : ℤ)
          = wo_b1 m m' (wo_aaz l m m' s) (wo_bbz l m m' s)
        ∧ wo_b2 l m m' ((wo_aa l m m' s : ℕ) : ℤ) ((wo_bb l m m' s : ℕ) : ℤ)
          = wo_b2 l m m' (wo_aaz l m m' s) (wo_bbz l m m' s)
        ∧ wo_b3 m m' ((wo_aa l m m' s : ℕ) : ℤ) ((wo_bb l m m' s : ℕ) : ℤ)
          = wo_b3 m m' (wo_aaz l m m' s) (wo_bbz l m m' s) := by
      rw [hA, hB]
      exact ⟨rfl, rfl, rfl⟩
    have hr := wo_rho_beta l m m' (wo_aa l m m' s) (wo_bb l m m' s) β
    rw [hrw.1, hrw.2.1, hrw.2.2] at hr
    have hv1 := wo_vshape_sm1 l m m' s β ha.1 ha.2
    have hv2 := wo_vshape_s l m m' s β ha.1 ha.2
    have hv3 := wo_vshape_sp1 l m m' s β ha.1 ha.2
    have hm1 : wo_M l m m' s ((s : ℤ) - 1) * wo_vshape l m m' ((s : ℤ) - 1) β
        = wo_kk l m m' s * (wo_b1 m m' (wo_aaz l m m' s) (wo_bbz l m m' s)
            * wo_vshape l m m' ((s : ℤ) - 1) β) := by
      simp only [wo_M]
      split_ifs with h1 h2 h3 h4 h5 h6 <;> first | (exfalso; omega) | (rw [h1]; ring) | (rw [h2]; ring) | (rw [h3]; ring) | (rw [h4]; ring) | (rw [h5]; ring) | (rw [h6]; ring) | ring
    have hm2 : wo_M l m m' s (s : ℤ) * wo_vshape l m m' (s : ℤ) β
        = wo_kk l m m' s * (wo_b2 l m m' (wo_aaz l m m' s) (wo_bbz l m m' s)
            * wo_vshape l m m' (s : ℤ) β) := by
      simp only [wo_M]
      split_ifs with h1 h2 h3 h4 h5 h6 <;> first | (exfalso; omega) | (rw [h1]; ring) | (rw [h2]; ring) | (rw [h3]; ring) | (rw [h4]; ring) | (rw [h5]; ring) | (rw [h6]; ring) | ring
    have hm3 : wo_M l m m' s ((s : ℤ) + 1) * wo_vshape l m m' ((s : ℤ) + 1) β
        = wo_kk l m m' s * (wo_b3 m m' (wo_aaz l m m' s) (wo_bbz l m m' s)
            * wo_vshape l m m' ((s : ℤ) + 1) β) := by
      simp only [wo_M]
      split_ifs with h1 h2 h3 h4 h5 h6 <;> first | (exfalso; omega) | (rw [h1]; ring) | (rw [h2]; ring) | (rw [h3]; ring) | (rw [h4]; ring) | (rw [h5]; ring) | (rw [h6]; ring) | ring
    have hsum : (∑ v ∈ Finset.Ico (-1 : ℤ) (2 * l + 4), wo_M l m m' s v * wo_vshape l m m' v β)
        = wo_M l m m' s ((s : ℤ) - 1) * wo_vshape l m m' ((s : ℤ) - 1) β
          + wo_M l m m' s (s : ℤ) * wo_vshape l m m' (s : ℤ) β
          + wo_M l m m' s ((s : ℤ) + 1) * wo_vshape l m m' ((s : ℤ) + 1) β := by
      have key : ∀ v : ℤ, wo_M l m m' s v * wo_vshape l m m' v β
          = (if v = (s : ℤ) - 1 then wo_M l m m' s ((s : ℤ) - 1) * wo_vshape l m m' ((s : ℤ) - 1) β
            else if v = (s : ℤ) then wo_M l m m' s (s : ℤ) * wo_vshape l m m' (s : ℤ) β
            else if v = (s : ℤ) + 1 then wo_M l m m' s ((s : ℤ) + 1) * wo_vshape l m m' ((s : ℤ) + 1) β
            else 0) := by
        intro v
        by_cases e1 : v = (s : ℤ) - 1
        · subst e1
          simp only [wo_M, wo_kk]
          split_ifs with h1 h2 h3 h4 h5 h6 <;> first | (exfalso; omega) | (rw [h1]; ring) | (rw [h2]; ring) | (rw [h3]; ring) | (rw [h4]; ring) | (rw [h5]; ring) | (rw [h6]; ring) | ring
        · by_cases e2 : v = (s : ℤ)
          · subst e2
            simp only [wo_M, wo_kk]
            split_ifs with h1 h2 h3 h4 h5 h6 <;> first | (exfalso; omega) | (rw [h1]; ring) | (rw [h2]; ring) | (rw [h3]; ring) | (rw [h4]; ring) | (rw [h5]; ring) | (rw [h6]; ring) | ring
          · by_cases e3 : v = (s : ℤ) + 1
            · subst e3
              simp only [wo_M, wo_kk]
              split_ifs with h1 h2 h3 h4 h5 h6 <;> first | (exfalso; omega) | (rw [h1]; ring) | (rw [h2]; ring) | (rw [h3]; ring) | (rw [h4]; ring) | (rw [h5]; ring) | (rw [h6]; ring) | ring
            · have : wo_M l m m' s v = 0 := by
                simp only [wo_M]
                rw [if_neg e1, if_neg e2, if_neg e3]
              rw [this, zero_mul, if_neg e1, if_neg e2, if_neg e3]
      conv_lhs => rw [Finset.sum_congr rfl (fun v _hv => key v)]
      have hx : ((s : ℤ) - 1) ∈ Finset.Ico (-1 : ℤ) (2 * l + 4) := by
        simp only [Finset.mem_Ico]; omega
      have hy : ((s : ℤ)) ∈ Finset.Ico (-1 : ℤ) (2 * l + 4) := by
        simp only [Finset.mem_Ico]; omega
      have hz : ((s : ℤ) + 1) ∈ Finset.Ico (-1 : ℤ) (2 * l + 4) := by
        simp only [Finset.mem_Ico]; omega
      exact wo_sum_ite3 _ _ _ _
        (fun v => wo_M l m m' s v * wo_vshape l m m' v β) hx hy hz (by omega) (by omega) (by omega)
    rw [hsum, hm1, hm2, hm3]
    rw [hr, hv1, hv2, hv3]
    ring

lemma wo_inner (l : ℕ) (m m' : ℤ) (v : ℤ) (hm' : |m'| ≤ (l : ℤ)) (hm : |m| ≤ (l : ℤ)) :
    (∑ s ∈ Finset.range (2 * l + 3), wo_M l m m' s v) = 0 := by
  have key2 : ∀ s : ℕ,
      (wo_M l m m' s v)
      = (if (s : ℤ) = v + 1 then wo_kk l m m' s * wo_b1 m m' (wo_aaz l m m' s) (wo_bbz l m m' s) else 0)
        + (if (s : ℤ) = v then wo_kk l m m' s * wo_b2 l m m' (wo_aaz l m m' s) (wo_bbz l m m' s) else 0)
        + (if (s : ℤ) = v - 1 then wo_kk l m m' s * wo_b3 m m' (wo_aaz l m m' s) (wo_bbz l m m' s) else 0) := by
    intro s
    simp only [wo_M]
    by_cases e1 : (s : ℤ) = v + 1
    · have a1 : v = (s : ℤ) - 1 := by omega
      rw [if_pos a1, if_pos e1, if_neg (by omega : ¬(s : ℤ) = v), if_neg (by omega : ¬(s : ℤ) = v - 1)]
      ring
    · by_cases e2 : (s : ℤ) = v
      · have a1 : ¬ v = (s : ℤ) - 1 := by omega
        have a2 : v = (s : ℤ) := by omega
        rw [if_neg a1, if_pos a2, if_neg e1, if_pos e2, if_neg (by omega : ¬(s : ℤ) = v - 1)]
        ring
      · by_cases e3 : (s : ℤ) = v - 1
        · have a1 : ¬ v = (s : ℤ) - 1 := by omega
          have a2 : ¬ v = (s : ℤ) := by omega
          have a3 : v = (s : ℤ) + 1 := by omega
          rw [if_neg a1, if_neg a2, if_pos a3, if_neg e1, if_neg e2, if_pos e3]
          ring
        · rw [if_neg (by omega : ¬ v = (s : ℤ) - 1), if_neg (by omega : ¬ v = (s : ℤ)),
            if_neg (by omega : ¬ v = (s : ℤ) + 1), if_neg e1, if_neg e2, if_neg e3]
          ring
  have hsum : (∑ s ∈ Finset.range (2 * l + 3), wo_M l m m' s v)
      = ∑ s ∈ Finset.range (2 * l + 3), ((if (s : ℤ) = v + 1 then wo_kk l m m' s * wo_b1 m m' (wo_aaz l m m' s) (wo_bbz l m m' s) else 0)
          + (if (s : ℤ) = v then wo_kk l m m' s * wo_b2 l m m' (wo_aaz l m m' s) (wo_bbz l m m' s) else 0)
          + (if (s : ℤ) = v - 1 then wo_kk l m m' s * wo_b3 m m' (wo_aaz l m m' s) (wo_bbz l m m' s) else 0)) :=
    Finset.sum_congr rfl (fun s _hs => key2 s)
  rw [hsum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [wo_sum_ite_cast, wo_sum_ite_cast, wo_sum_ite_cast]
  have z1 : (if 0 ≤ v + 1 ∧ v + 1 < ((2 * l + 3 : ℕ) : ℤ) then
        wo_kk l m m' (v + 1).toNat *
          wo_b1 m m' (wo_aaz l m m' ((v + 1).toNat : ℤ)) (wo_bbz l m m' ((v + 1).toNat : ℤ))
      else 0)
      = wo_kkz l m m' (v + 1) * wo_b1 m m' (wo_aaz l m m' (v + 1)) (wo_bbz l m m' (v + 1)) := by
    by_cases h : 0 ≤ v + 1 ∧ v + 1 < ((2 * l + 3 : ℕ) : ℤ)
    · rw [if_pos h]
      have hv : (((v + 1).toNat : ℕ) : ℤ) = v + 1 := Int.toNat_of_nonneg h.1
      simp only [wo_kk]
      rw [hv]
    · rw [if_neg h]
      have hz : wo_kkz l m m' (v + 1) = 0 := by
        rcases (not_and_or.mp h) with h' | h'
        · exact wo_kkz_zero_of_neg l m m' (v + 1) (by omega)
        · exact wo_kkz_zero_of_big l m m' (v + 1) hm' hm (by omega)
      rw [hz]
      ring
  have z2 : (if 0 ≤ v ∧ v < ((2 * l + 3 : ℕ) : ℤ) then
        wo_kk l m m' v.toNat * wo_b2 l m m' (wo_aaz l m m' (v.toNat : ℤ)) (wo_bbz l m m' (v.toNat : ℤ))
      else 0)
      = wo_kkz l m m' v * wo_b2 l m m' (wo_aaz l m m' v) (wo_bbz l m m' v) := by
    by_cases h : 0 ≤ v ∧ v < ((2 * l + 3 : ℕ) : ℤ)
    · rw [if_pos h]
      have hv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg h.1
      simp only [wo_kk]
      rw [hv]
    · rw [if_neg h]
      have hz : wo_kkz l m m' v = 0 := by
        rcases (not_and_or.mp h) with h' | h'
        · exact wo_kkz_zero_of_neg l m m' v (by omega)
        · exact wo_kkz_zero_of_big l m m' v hm' hm (by omega)
      rw [hz]
      ring
  have z3 : (if 0 ≤ v - 1 ∧ v - 1 < ((2 * l + 3 : ℕ) : ℤ) then
        wo_kk l m m' (v - 1).toNat *
          wo_b3 m m' (wo_aaz l m m' ((v - 1).toNat : ℤ)) (wo_bbz l m m' ((v - 1).toNat : ℤ))
      else 0)
      = wo_kkz l m m' (v - 1) * wo_b3 m m' (wo_aaz l m m' (v - 1)) (wo_bbz l m m' (v - 1)) := by
    by_cases h : 0 ≤ v - 1 ∧ v - 1 < ((2 * l + 3 : ℕ) : ℤ)
    · rw [if_pos h]
      have hv : (((v - 1).toNat : ℕ) : ℤ) = v - 1 := Int.toNat_of_nonneg h.1
      simp only [wo_kk]
      rw [hv]
    · rw [if_neg h]
      have hz : wo_kkz l m m' (v - 1) = 0 := by
        rcases (not_and_or.mp h) with h' | h'
        · exact wo_kkz_zero_of_neg l m m' (v - 1) (by omega)
        · exact wo_kkz_zero_of_big l m m' (v - 1) hm' hm (by omega)
      rw [hz]
      ring
  rw [z1, z2, z3]
  have m0 := wo_master l m m' (v - 1)
  have e1 : (v - 1 : ℤ) + 1 = v := by ring
  have e2 : (v - 1 : ℤ) + 2 = v + 1 := by ring
  rw [e1, e2] at m0
  linear_combination m0

lemma wo_collect (l : ℕ) (m m' : ℤ) (β : ℝ) (hm' : |m'| ≤ (l : ℤ)) (hm : |m| ≤ (l : ℤ)) :
    (∑ s ∈ Finset.range (2 * l + 1),
      wo_kk l m m' s * wo_rho l m m' (wo_aa l m m' s) (wo_bb l m m' s) β) = 0 := by
  have hext : (∑ s ∈ Finset.range (2 * l + 1),
      wo_kk l m m' s * wo_rho l m m' (wo_aa l m m' s) (wo_bb l m m' s) β)
      = ∑ s ∈ Finset.range (2 * l + 3),
      wo_kk l m m' s * wo_rho l m m' (wo_aa l m m' s) (wo_bb l m m' s) β := by
    rw [Finset.sum_range_add, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have h1 : wo_kk l m m' (2 * l + 1) = 0 :=
      wo_kkz_zero_of_big l m m' ((2 * l + 1 : ℕ) : ℤ) hm' hm (by norm_num)
    have h2 : wo_kk l m m' (2 * l + 2) = 0 :=
      wo_kkz_zero_of_big l m m' ((2 * l + 2 : ℕ) : ℤ) hm' hm (by norm_num)
    rw [h1, h2, zero_mul, zero_mul]
    ring
  rw [hext]
  have hds : (∑ s ∈ Finset.range (2 * l + 3),
      wo_kk l m m' s * wo_rho l m m' (wo_aa l m m' s) (wo_bb l m m' s) β)
      = ∑ s ∈ Finset.range (2 * l + 3),
        ∑ v ∈ Finset.Ico (-1 : ℤ) (2 * l + 4), wo_M l m m' s v * wo_vshape l m m' v β := by
    apply Finset.sum_congr rfl
    intro s hs
    exact wo_term_split l m m' s β hm' hm
  rw [hds, Finset.sum_comm]
  have hmul : (∑ v ∈ Finset.Ico (-1 : ℤ) (2 * l + 4),
      ∑ s ∈ Finset.range (2 * l + 3), wo_M l m m' s v * wo_vshape l m m' v β)
      = ∑ v ∈ Finset.Ico (-1 : ℤ) (2 * l + 4),
        (∑ s ∈ Finset.range (2 * l + 3), wo_M l m m' s v) * wo_vshape l m m' v β := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_mul]
  rw [hmul]
  apply Finset.sum_eq_zero
  intro v hv
  rw [wo_inner l m m' v hm' hm]
  ring

theorem main : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woODE := by
  intro l m' m β hβ
  rcases hβ with ⟨hβ0, hβπ⟩
  by_cases hout : |m'| ≤ (l : ℤ) ∧ |m| ≤ (l : ℤ)
  · -- in range: the real work
    have hsin : 0 < Real.sin β := Real.sin_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨hβ0, hβπ⟩)
    have hsne : Real.sin β ≠ 0 := ne_of_gt hsin
    have hm' := hout.1
    have hm := hout.2
    have hsmall : (fun x : ℝ => SphereLib.Wigner.smallD l m' m x)
        = fun x : ℝ => ∑ s ∈ Finset.range (2 * l + 1),
          (wo_C l m m' * wo_kk l m m' s) * wo_shape (wo_aa l m m' s) (wo_bb l m m' s) x := by
      funext x
      rw [wo_smallD_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s _hs
      ring
    have hres := wo_sum_rho (Finset.range (2 * l + 1)) (fun s => wo_C l m m' * wo_kk l m m' s)
      (wo_aa l m m') (wo_bb l m m') l m m' β
    rw [← hsmall] at hres
    have hval : (∑ s ∈ Finset.range (2 * l + 1),
          (wo_C l m m' * wo_kk l m m' s) * wo_shape (wo_aa l m m' s) (wo_bb l m m' s) β)
        = SphereLib.Wigner.smallD l m' m β := by
      rw [wo_smallD_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s _hs
      ring
    rw [hval] at hres
    have hR : (∑ s ∈ Finset.range (2 * l + 1),
          (wo_C l m m' * wo_kk l m m' s) * wo_rho l m m' (wo_aa l m m' s) (wo_bb l m m' s) β)
        = wo_C l m m' * (∑ s ∈ Finset.range (2 * l + 1),
          wo_kk l m m' s * wo_rho l m m' (wo_aa l m m' s) (wo_bb l m m' s) β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s _hs
      ring
    rw [hR, wo_collect l m m' β hm' hm, mul_zero] at hres
    have hcleared : deriv (fun b : ℝ => Real.sin b *
          deriv (fun c : ℝ => SphereLib.Wigner.smallD l m' m c) b) β * Real.sin β
        - (((m : ℝ) ^ 2 + (m' : ℝ) ^ 2 - 2 * m * m' * Real.cos β)
            * SphereLib.Wigner.smallD l m' m β)
        + ((l : ℝ) * (l + 1) * Real.sin β ^ 2 * SphereLib.Wigner.smallD l m' m β) = 0 := hres
    have hs2 : Real.sin β ^ 2 ≠ 0 := pow_ne_zero 2 hsne
    field_simp [hsne, hs2]
    linear_combination hcleared
  · -- out of range: smallD vanishes identically
    have hbad : m' < -(l : ℤ) ∨ (l : ℤ) < m' ∨ m < -(l : ℤ) ∨ (l : ℤ) < m := by
      have h1 : (l : ℤ) < |m'| ∨ (l : ℤ) < |m| := by
        by_contra hc
        push_neg at hc
        exact hout hc
      rcases h1 with h1 | h1
      · by_cases hh : 0 ≤ m'
        · rw [abs_of_nonneg hh] at h1
          exact Or.inr (Or.inl (by omega))
        · have hh' : m' < 0 := by omega
          rw [abs_of_neg hh'] at h1
          exact Or.inl (by omega)
      · by_cases hh : 0 ≤ m
        · rw [abs_of_nonneg hh] at h1
          exact Or.inr (Or.inr (Or.inr (by omega)))
        · have hh' : m < 0 := by omega
          rw [abs_of_neg hh'] at h1
          exact Or.inr (Or.inr (Or.inl (by omega)))
    have hzero : ∀ x : ℝ, SphereLib.Wigner.smallD l m' m x = 0 := fun x =>
      SphereLib.Wigner.Internal.NegAngle.WDsmallD_zero_of_outside l m' m x hbad
    have f1 : (fun c : ℝ => SphereLib.Wigner.smallD l m' m c) = fun _ => (0 : ℝ) :=
      funext fun x => hzero x
    have f2 : (fun b : ℝ => Real.sin b * deriv (fun c : ℝ => SphereLib.Wigner.smallD l m' m c) b)
        = fun b : ℝ => Real.sin b * deriv (fun _ => (0 : ℝ)) b := by rw [f1]
    have f3 : (fun b : ℝ => Real.sin b * deriv (fun _ => (0 : ℝ)) b) = fun _ => (0 : ℝ) := by
      funext b
      simp
    rw [f2, f3, deriv_const, hzero]
    simp


end SphereLib.Wigner.Internal.IntegralOrthogonality.Ode
