import Mathlib

/-!
# Norm of the shifted Legendre polynomials

`∫₀¹ P̃ₙ(x)² dx = 1/(2n+1)` for Mathlib's `Polynomial.shiftedLegendre`: Rodrigues' formula, `n`-fold integration by
parts (boundary terms vanish), and the beta integral `∫₀¹ xᵐ (1-x)ⁿ dx = m! n! / (m+n+1)!`.

Proof by MiMo (agent job sphlean_1, item Q2, 2026-11-30), checked by `lean_judge.py`.  It proves its own orthogonality
step rather than using `integral_pow_mul_shiftedLegendre` (written before Q1 was in the library).
-/

namespace SphereLib.Legendre

private noncomputable def shiftP (n : ℕ) : Polynomial ℝ :=
  (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)

private noncomputable def vpoly (n : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ n * (1 - Polynomial.X) ^ n

private lemma nat_add_one_ne (k : ℕ) : ((k : ℕ) : ℝ) + 1 ≠ 0 := by
  have h : (k + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero k
  exact_mod_cast h

private lemma fact_cast_ne (k : ℕ) : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero k

private lemma shiftP_aeval (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre n) = (shiftP n).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rfl

private lemma vpoly_eval (n : ℕ) (x : ℝ) : (vpoly n).eval x = x ^ n * (1 - x) ^ n := by
  simp only [vpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]

private lemma shiftP_rodrigues (n : ℕ) :
    (Nat.factorial n : Polynomial ℝ) * shiftP n = Polynomial.derivative^[n] (vpoly n) := by
  have h := congrArg (Polynomial.map (algebraMap ℤ ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  simp only [Polynomial.map_mul, Polynomial.map_natCast,
    ← Polynomial.iterate_derivative_map] at h
  have hV : Polynomial.map (algebraMap ℤ ℝ) (Polynomial.X ^ n) *
      Polynomial.map (algebraMap ℤ ℝ) ((1 - Polynomial.X) ^ n) = vpoly n := by
    simp only [vpoly, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X]
  have key : (Nat.factorial n : Polynomial ℝ) * shiftP n
      = (Nat.factorial n : Polynomial ℝ) *
        Polynomial.map (algebraMap ℤ ℝ) (Polynomial.shiftedLegendre n) := by
    rfl
  rw [key, h, hV]

private lemma shiftP_natDegree (n : ℕ) : (shiftP n).natDegree ≤ n := by
  have h : ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)).natDegree
      ≤ (Polynomial.shiftedLegendre n).natDegree := Polynomial.natDegree_map_le
  rw [Polynomial.natDegree_shiftedLegendre] at h
  exact h

private lemma shiftP_coeff (n : ℕ) :
    (shiftP n).coeff n = (-1 : ℝ) ^ n * ((2 * n).choose n : ℕ) := by
  show ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)).coeff n = _
  rw [Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre n n]
  have h1 : n.choose n = 1 := Nat.choose_self n
  have h2 : n + n = 2 * n := (Nat.two_mul n).symm
  rw [h1, h2]
  push_cast
  ring

private lemma iterate_derivative_eq_C (p : Polynomial ℝ) (n : ℕ) (hp : p.natDegree ≤ n) :
    Polynomial.derivative^[n] p = Polynomial.C ((Nat.factorial n : ℝ) * p.coeff n) := by
  have hnd : (Polynomial.derivative^[n] p).natDegree ≤ 0 := by
    have h1 : (Polynomial.derivative^[n] p).natDegree ≤ p.natDegree - n :=
      Polynomial.natDegree_iterate_derivative p n
    omega
  rw [Polynomial.eq_C_of_natDegree_le_zero hnd]
  congr 1
  rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

private lemma vpoly_boundary (n : ℕ) :
    ∀ j < n, (Polynomial.derivative^[j] (vpoly n)).eval 0 = 0 ∧
      (Polynomial.derivative^[j] (vpoly n)).eval 1 = 0 := by
  intro j hj
  have hm : n - j ≠ 0 := Nat.sub_ne_zero_of_lt hj
  have h0 : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ n ∣ vpoly n := by
    have : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ n = Polynomial.X ^ n := by
      rw [Polynomial.C_0, sub_zero]
    rw [this]
    show Polynomial.X ^ n ∣ Polynomial.X ^ n * (1 - Polynomial.X) ^ n
    exact dvd_mul_right _ _
  have h1 : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ n ∣ vpoly n := by
    have hsub : ((-1 : Polynomial ℝ) * (Polynomial.X - Polynomial.C 1)) = 1 - Polynomial.X := by
      rw [Polynomial.C_1]
      ring
    have hkey : Polynomial.X ^ n * (1 - Polynomial.X) ^ n
        = (Polynomial.X ^ n * (-1 : Polynomial ℝ) ^ n) * (Polynomial.X - Polynomial.C 1) ^ n := by
      calc Polynomial.X ^ n * (1 - Polynomial.X) ^ n
          = Polynomial.X ^ n * (((-1 : Polynomial ℝ) * (Polynomial.X - Polynomial.C 1))) ^ n := by
            rw [hsub]
        _ = Polynomial.X ^ n * ((-1 : Polynomial ℝ) ^ n * (Polynomial.X - Polynomial.C 1) ^ n) := by
            rw [mul_pow]
        _ = (Polynomial.X ^ n * (-1 : Polynomial ℝ) ^ n) * (Polynomial.X - Polynomial.C 1) ^ n := by
            ring
    show (Polynomial.X - Polynomial.C (1 : ℝ)) ^ n ∣ Polynomial.X ^ n * (1 - Polynomial.X) ^ n
    rw [hkey]
    exact dvd_mul_left _ _
  constructor
  · exact Polynomial.dvd_iff_isRoot.mp
      ((dvd_pow_self _ hm).trans (Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j h0))
  · exact Polynomial.dvd_iff_isRoot.mp
      ((dvd_pow_self _ hm).trans (Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j h1))

private lemma ibp_iter : ∀ (n : ℕ) (u v : Polynomial ℝ),
    (∀ j < n, (Polynomial.derivative^[j] v).eval 0 = 0 ∧
      (Polynomial.derivative^[j] v).eval 1 = 0) →
    ∫ x in (0:ℝ)..1, (Polynomial.eval x u) * (Polynomial.eval x (Polynomial.derivative^[n] v))
      = (-1 : ℝ) ^ n *
        ∫ x in (0:ℝ)..1, (Polynomial.eval x (Polynomial.derivative^[n] u)) * (Polynomial.eval x v) := by
  intro n
  induction n with
  | zero =>
    intro u v hv
    simp
  | succ n ih =>
    intro u v hv
    have hparts0 : ∫ x in (0:ℝ)..1,
          (Polynomial.eval x u) * (Polynomial.eval x (Polynomial.derivative^[Nat.succ n] v))
        = (Polynomial.eval 1 u) * (Polynomial.eval 1 (Polynomial.derivative^[n] v))
          - (Polynomial.eval 0 u) * (Polynomial.eval 0 (Polynomial.derivative^[n] v))
          - ∫ x in (0:ℝ)..1, (Polynomial.eval x (Polynomial.derivative u)) *
            (Polynomial.eval x (Polynomial.derivative^[n] v)) := by
      refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x => Polynomial.eval x u) (u' := fun x => Polynomial.eval x (Polynomial.derivative u))
        (v := fun x => Polynomial.eval x (Polynomial.derivative^[n] v))
        (v' := fun x => Polynomial.eval x (Polynomial.derivative^[Nat.succ n] v))
        (a := 0) (b := 1) ?_ ?_ ?_ ?_
      · intro x _hx
        exact Polynomial.hasDerivAt u x
      · intro x _hx
        have hh := Polynomial.hasDerivAt (Polynomial.derivative^[n] v) x
        convert hh using 1
        rw [Function.iterate_succ_apply']
      · exact Continuous.intervalIntegrable (Polynomial.differentiable _).continuous 0 1
      · exact Continuous.intervalIntegrable (Polynomial.differentiable _).continuous 0 1
    have hb : (Polynomial.eval 1 u) * (Polynomial.eval 1 (Polynomial.derivative^[n] v))
        - (Polynomial.eval 0 u) * (Polynomial.eval 0 (Polynomial.derivative^[n] v)) = 0 := by
      have hh := hv n (Nat.lt_succ_self n)
      rw [hh.1, hh.2]
      ring
    have hih := ih (Polynomial.derivative u) v
      (fun j hj => hv j (Nat.lt_of_lt_of_le hj (Nat.le_succ n)))
    rw [hparts0, hb, zero_sub, hih, ← Function.iterate_succ_apply, pow_succ]
    ring

private lemma beta_integral : ∀ (m n : ℕ),
    ∫ x in (0:ℝ)..1, x ^ n * (1 - x) ^ m
      = (((Nat.factorial n * Nat.factorial m : ℕ)) : ℝ) / ((Nat.factorial (n + m + 1) : ℕ) : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro n
    have h : (fun x : ℝ => x ^ n * (1 - x) ^ (0 : ℕ)) = fun x : ℝ => x ^ n := by
      funext x
      simp
    rw [h, integral_pow]
    have e1 : (1 : ℝ) ^ (n + 1) = 1 := one_pow _
    have e2 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
    rw [e1, e2, sub_zero, Nat.factorial_zero, Nat.mul_one, Nat.add_zero, Nat.factorial_succ n]
    push_cast
    field_simp [nat_add_one_ne n, fact_cast_ne n]
    try ring
  | succ m ih =>
    intro n
    have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (1 - y) ^ (m + 1))
        (-(((m + 1 : ℕ) : ℝ) * (1 - x) ^ m)) x := by
      intro x
      have hbase : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x :=
        (hasDerivAt_id' x).const_sub 1
      have heq : (((m + 1 : ℕ) : ℝ) * (1 - x) ^ ((m + 1) - 1) * (-1))
          = -(((m + 1 : ℕ) : ℝ) * (1 - x) ^ m) := by
        rw [Nat.add_sub_cancel m 1]
        ring
      rw [← heq]
      exact hbase.pow (m + 1)
    have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (x ^ n) x := by
      intro x
      have heq : ((((n + 1 : ℕ) : ℝ) * x ^ ((n + 1) - 1)) / ((n + 1 : ℕ) : ℝ)) = x ^ n := by
        rw [Nat.add_sub_cancel n 1]
        push_cast
        field_simp [nat_add_one_ne n]
        try ring
      rw [← heq]
      exact (hasDerivAt_pow (n + 1) x).div_const ((n + 1 : ℕ) : ℝ)
    have hparts0 : ∫ x in (0:ℝ)..1, (1 - x) ^ (m + 1) * x ^ n
        = ((1 - (1 : ℝ)) ^ (m + 1) * ((1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
          - ((1 - (0 : ℝ)) ^ (m + 1) * ((0 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
          - ∫ x in (0:ℝ)..1, (-(((m + 1 : ℕ) : ℝ) * (1 - x) ^ m)) *
            (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
      refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x : ℝ => (1 - x) ^ (m + 1))
        (u' := fun x : ℝ => -(((m + 1 : ℕ) : ℝ) * (1 - x) ^ m))
        (v := fun x : ℝ => x ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        (v' := fun x : ℝ => x ^ n) (a := 0) (b := 1) ?_ ?_ ?_ ?_
      · intro x _hx
        exact hu x
      · intro x _hx
        exact hv x
      · exact Continuous.intervalIntegrable (by continuity) 0 1
      · exact Continuous.intervalIntegrable (by continuity) 0 1
    have hb : ((1 - (1 : ℝ)) ^ (m + 1) * ((1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
        - ((1 - (0 : ℝ)) ^ (m + 1) * ((0 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) = 0 := by
      have e1 : (0 : ℝ) ^ (m + 1) = 0 := zero_pow (Nat.succ_ne_zero m)
      have e2 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
      rw [show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - 0 = 1 by ring, e1, e2, zero_mul, zero_div,
        mul_zero, sub_zero]
    have hsym : ∫ x in (0:ℝ)..1, x ^ n * (1 - x) ^ (m + 1)
        = ∫ x in (0:ℝ)..1, (1 - x) ^ (m + 1) * x ^ n := by
      refine intervalIntegral.integral_congr fun x _hx => mul_comm _ _
    rw [hsym, hparts0, hb, zero_sub]
    have hconj : (fun x : ℝ => (-(((m + 1 : ℕ) : ℝ) * (1 - x) ^ m)) *
          (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
        = fun x : ℝ => (-(((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) *
          (x ^ (n + 1) * (1 - x) ^ m) := by
      funext x
      field_simp [nat_add_one_ne n]
      try ring
    rw [hconj, intervalIntegral.integral_const_mul, ih (n + 1)]
    have hnm : (n + 1) + m + 1 = n + (m + 1) + 1 := by omega
    rw [hnm, Nat.factorial_succ n, Nat.factorial_succ m]
    push_cast
    field_simp [fact_cast_ne, nat_add_one_ne]
    try ring

theorem integral_shiftedLegendre_sq : ∀ n : ℕ, ∫ x in (0:ℝ)..1, (Polynomial.aeval x (Polynomial.shiftedLegendre n)) ^ 2 = 1 / (2 * n + 1) := by
  intro n
  have h1 : ∫ x in (0:ℝ)..1, (Polynomial.aeval x (Polynomial.shiftedLegendre n)) ^ 2
      = ∫ x in (0:ℝ)..1, (shiftP n).eval x * (shiftP n).eval x := by
    refine intervalIntegral.integral_congr fun x _hx => ?_
    rw [shiftP_aeval]
    ring
  have hI : ∫ x in (0:ℝ)..1, (shiftP n).eval x * (shiftP n).eval x
      = (-1 : ℝ) ^ n * (shiftP n).coeff n * ∫ x in (0:ℝ)..1, (vpoly n).eval x := by
    have hrod : ∀ x : ℝ, (Nat.factorial n : ℝ) * (shiftP n).eval x
        = (Polynomial.derivative^[n] (vpoly n)).eval x := by
      intro x
      have h := congrArg (fun q : Polynomial ℝ => Polynomial.eval x q) (shiftP_rodrigues n)
      rw [Polynomial.eval_natCast_mul] at h
      exact h
    have hmul : (Nat.factorial n : ℝ) * ∫ x in (0:ℝ)..1, (shiftP n).eval x * (shiftP n).eval x
        = ∫ x in (0:ℝ)..1, (shiftP n).eval x * ((Nat.factorial n : ℝ) * (shiftP n).eval x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _hx => ?_
      ring
    have hchain : ∫ x in (0:ℝ)..1, (shiftP n).eval x * ((Nat.factorial n : ℝ) * (shiftP n).eval x)
        = (-1 : ℝ) ^ n * ((Nat.factorial n : ℝ) * (shiftP n).coeff n) * ∫ x in (0:ℝ)..1, (vpoly n).eval x := by
      have ha : ∫ x in (0:ℝ)..1, (shiftP n).eval x * ((Nat.factorial n : ℝ) * (shiftP n).eval x)
          = ∫ x in (0:ℝ)..1, (shiftP n).eval x * (Polynomial.derivative^[n] (vpoly n)).eval x := by
        refine intervalIntegral.integral_congr fun x _hx => ?_
        rw [hrod x]
      rw [ha, ibp_iter n (shiftP n) (vpoly n) (vpoly_boundary n)]
      have hder : Polynomial.derivative^[n] (shiftP n)
          = Polynomial.C ((Nat.factorial n : ℝ) * (shiftP n).coeff n) :=
        iterate_derivative_eq_C (shiftP n) n (shiftP_natDegree n)
      rw [hder]
      have hp : ∫ x in (0:ℝ)..1,
          (Polynomial.C ((Nat.factorial n : ℝ) * (shiftP n).coeff n)).eval x * (vpoly n).eval x
          = ((Nat.factorial n : ℝ) * (shiftP n).coeff n) * ∫ x in (0:ℝ)..1, (vpoly n).eval x := by
        have hconj : (fun x : ℝ => (Polynomial.C ((Nat.factorial n : ℝ) * (shiftP n).coeff n)).eval x
            * (vpoly n).eval x)
            = fun x : ℝ => ((Nat.factorial n : ℝ) * (shiftP n).coeff n) * (vpoly n).eval x := by
          funext x
          simp
        rw [hconj, intervalIntegral.integral_const_mul]
      rw [hp]
      ring
    have hn0 : (Nat.factorial n : ℝ) ≠ 0 := fact_cast_ne n
    have hmul' : (Nat.factorial n : ℝ) * ∫ x in (0:ℝ)..1, (shiftP n).eval x * (shiftP n).eval x
        = (Nat.factorial n : ℝ) * ((-1 : ℝ) ^ n * (shiftP n).coeff n * ∫ x in (0:ℝ)..1, (vpoly n).eval x) := by
      rw [hmul, hchain]
      ring
    exact mul_left_cancel₀ hn0 hmul'
  rw [h1, hI]
  have hv : ∫ x in (0:ℝ)..1, (vpoly n).eval x = ∫ x in (0:ℝ)..1, x ^ n * (1 - x) ^ n := by
    refine intervalIntegral.integral_congr fun x _hx => ?_
    rw [vpoly_eval]
  rw [hv, beta_integral n n, shiftP_coeff]
  have hpow : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← pow_add, ← Nat.two_mul, pow_mul, neg_one_sq, one_pow]
  simp only [← mul_assoc, hpow, one_mul]
  have hnn : n + n = 2 * n := (Nat.two_mul n).symm
  rw [hnn]
  have hch : (2 * n).choose n * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
    have h : (2 * n).choose n * Nat.factorial n * Nat.factorial (2 * n - n) = Nat.factorial (2 * n) :=
      Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at h
  have hcast : (((2 * n).choose n : ℕ) : ℝ) * ((Nat.factorial n : ℕ) : ℝ) * ((Nat.factorial n : ℕ) : ℝ)
      = ((Nat.factorial (2 * n) : ℕ) : ℝ) := by exact_mod_cast hch
  have hcast' : (((2 * n).choose n : ℕ) : ℝ) *
      (((Nat.factorial n : ℕ) : ℝ) * ((Nat.factorial n : ℕ) : ℝ))
      = ((Nat.factorial (2 * n) : ℕ) : ℝ) := by
    rw [← mul_assoc]
    exact hcast
  push_cast
  rw [mul_div, hcast']
  rw [Nat.factorial_succ (2 * n)]
  push_cast
  have hB : (2 : ℝ) * ((n : ℕ) : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  field_simp [fact_cast_ne (2 * n), hB]
  try ring

end SphereLib.Legendre
