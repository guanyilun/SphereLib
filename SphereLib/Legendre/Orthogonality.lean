import Mathlib

/-!
# Orthogonality of the shifted Legendre polynomials to lower powers

`∫₀¹ xᵏ P̃ₙ(x) dx = 0` for `k < n`, for Mathlib's `Polynomial.shiftedLegendre`: by Rodrigues' formula
(`Polynomial.factorial_mul_shiftedLegendre_eq`) and repeated integration by parts; the boundary terms vanish because
`Dʲ (xⁿ (1-x)ⁿ)` has the factor `xⁿ⁻ʲ (1-x)ⁿ⁻ʲ` for `j < n`.

Proof by MiMo (agent job sphlean_1, item Q1, 2026-11-30), checked by `lean_judge.py`.
-/

namespace SphereLib.Legendre

-- Orthogonality of the shifted Legendre polynomials on [0,1]:
-- for k < n,  ∫_0^1 x^k P_n(x) dx = 0, where P_n = Polynomial.shiftedLegendre n.
-- Route: Rodrigues (Polynomial.factorial_mul_shiftedLegendre_eq) and repeated
-- integration by parts; the boundary terms vanish because
-- derivative^[j] (X^n (1-X)^n) = 0 at 0 and 1 for j < n.

-- Boundary vanishing at 0 for j < n.
private lemma boundary_zero (n j : ℕ) (hj : j < n) :
    Polynomial.aeval (0:ℝ) (Polynomial.derivative^[j]
      (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) = 0 := by
  rw [mul_comm, Polynomial.iterate_derivative_mul_X_pow]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk2 : k ≤ min n j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
  have hp : n - k ≠ 0 := by omega
  simp [zero_pow hp]

-- Boundary vanishing at 1 for j < n, by the symmetry X ↦ 1 - X.
private lemma boundary_one (n j : ℕ) (hj : j < n) :
    Polynomial.aeval (1:ℝ) (Polynomial.derivative^[j]
      (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) = 0 := by
  have h : ((1 - (Polynomial.X : Polynomial ℤ))).comp (1 - Polynomial.X) = Polynomial.X := by
    rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    ring
  have hself : (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n).comp (1 - Polynomial.X)
      = Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n := by
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.X_comp, h]
    exact mul_comm _ _
  have hs : Polynomial.derivative^[j] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)
      = (-1 : Polynomial ℤ) ^ j *
          (Polynomial.derivative^[j]
            (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)).comp (1 - Polynomial.X) := by
    have h1 : Polynomial.derivative^[j] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)
        = Polynomial.derivative^[j]
            ((Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n).comp (1 - Polynomial.X)) := by
      rw [hself]
    conv_lhs => rw [h1]
    exact Polynomial.iterate_derivative_comp_one_sub_X
      (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n) j
  have ha : Polynomial.aeval (1:ℝ)
        ((Polynomial.derivative^[j]
          (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)).comp (1 - Polynomial.X))
      = Polynomial.aeval (0:ℝ)
          (Polynomial.derivative^[j] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) := by
    rw [Polynomial.aeval_comp]
    simp
  rw [hs, map_mul, map_pow, ha, boundary_zero n j hj, mul_zero]

-- The integral vanishes for all r < j ≤ n, by induction on r and
-- integration by parts (moving one derivative at a time from
-- derivative^[j] (X^n (1-X)^n) onto x^r; after r+1 steps the derivative of
-- x^r is zero, and all boundary terms vanish by boundary_zero / boundary_one).
private lemma key (n : ℕ) : ∀ (r j : ℕ), r < j → j ≤ n →
    ∫ x in (0:ℝ)..1, x ^ r * Polynomial.aeval x
      (Polynomial.derivative^[j] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) = 0 := by
  intro r
  induction r with
  | zero =>
    intro j hj1 hj2
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hlt : j' < n := by omega
    simp only [pow_zero, one_mul]
    have hit : Polynomial.derivative^[j' + 1]
          (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)
        = Polynomial.derivative
            (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) :=
      Function.iterate_succ_apply' Polynomial.derivative j' _
    have hv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
          (fun y => Polynomial.aeval y
            (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)))
          (Polynomial.aeval x
            (Polynomial.derivative^[j' + 1] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)))
          x := by
      intro x _
      rw [hit]
      exact Polynomial.hasDerivAt_aeval
        (q := Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) x
    have hint : IntervalIntegrable
          (fun y => Polynomial.aeval y
            (Polynomial.derivative^[j' + 1] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)))
          MeasureTheory.volume (0:ℝ) 1 :=
      (Polynomial.differentiable_aeval
        (q := Polynomial.derivative^[j' + 1]
          (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n))).continuous.intervalIntegrable _ _
    have hftc : ∫ x in (0:ℝ)..1, Polynomial.aeval x
          (Polynomial.derivative^[j' + 1] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n))
        = Polynomial.aeval (1:ℝ)
            (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n))
          - Polynomial.aeval (0:ℝ)
            (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hv hint
    rw [hftc, boundary_one n j' hlt, boundary_zero n j' hlt, sub_zero]
  | succ r ih =>
    intro j hj1 hj2
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    show ∫ x in (0:ℝ)..1, x ^ (r + 1) * Polynomial.aeval x
      (Polynomial.derivative^[j' + 1] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) = 0
    have hlt : j' < n := by omega
    have hlt2 : r < j' := by omega
    have hle : j' ≤ n := by omega
    have hit : Polynomial.derivative^[j' + 1]
          (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)
        = Polynomial.derivative
            (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) :=
      Function.iterate_succ_apply' Polynomial.derivative j' _
    have hu : ∀ x ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun y => y ^ (r + 1)) (((r + 1 : ℕ) : ℝ) * x ^ r) x := by
      intro x _
      simpa using hasDerivAt_pow (r + 1) x
    have hv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
          (fun y => Polynomial.aeval y
            (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)))
          (Polynomial.aeval x
            (Polynomial.derivative^[j' + 1] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)))
          x := by
      intro x _
      rw [hit]
      exact Polynomial.hasDerivAt_aeval
        (q := Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) x
    have hu' : IntervalIntegrable (fun x : ℝ => ((r + 1 : ℕ) : ℝ) * x ^ r) MeasureTheory.volume (0:ℝ) 1 :=
      (by fun_prop : Continuous (fun x : ℝ => ((r + 1 : ℕ) : ℝ) * x ^ r)).intervalIntegrable _ _
    have hv' : IntervalIntegrable
          (fun y => Polynomial.aeval y
            (Polynomial.derivative^[j' + 1] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)))
          MeasureTheory.volume (0:ℝ) 1 :=
      (Polynomial.differentiable_aeval
        (q := Polynomial.derivative^[j' + 1]
          (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n))).continuous.intervalIntegrable _ _
    have hIBP : ∫ x in (0:ℝ)..1, x ^ (r + 1) * Polynomial.aeval x
          (Polynomial.derivative^[j' + 1] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n))
        = (1:ℝ) ^ (r + 1) * Polynomial.aeval (1:ℝ)
            (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n))
          - (0:ℝ) ^ (r + 1) * Polynomial.aeval (0:ℝ)
            (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n))
          - ∫ x in (0:ℝ)..1, ((r + 1 : ℕ) : ℝ) * x ^ r * Polynomial.aeval x
              (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x => x ^ (r + 1)) (u' := fun x => ((r + 1 : ℕ) : ℝ) * x ^ r)
        (v := fun x => Polynomial.aeval x
          (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)))
        (v' := fun x => Polynomial.aeval x
          (Polynomial.derivative^[j' + 1] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)))
        hu hv hu' hv'
    have hbd : (1:ℝ) ^ (r + 1) * Polynomial.aeval (1:ℝ)
          (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n))
        - (0:ℝ) ^ (r + 1) * Polynomial.aeval (0:ℝ)
          (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) = 0 := by
      rw [boundary_one n j' hlt, boundary_zero n j' hlt, mul_zero, mul_zero, sub_zero]
    have hrec : ∫ x in (0:ℝ)..1, x ^ r * Polynomial.aeval x
          (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) = 0 :=
      ih j' hlt2 hle
    have hrec' : ∫ x in (0:ℝ)..1, ((r + 1 : ℕ) : ℝ) * x ^ r * Polynomial.aeval x
          (Polynomial.derivative^[j'] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) = 0 := by
      simp only [mul_assoc, intervalIntegral.integral_const_mul, hrec, mul_zero]
    rw [hIBP, hbd, hrec', sub_zero]

theorem integral_pow_mul_shiftedLegendre : ∀ n k : ℕ, k < n → ∫ x in (0:ℝ)..1, x ^ k * Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0 := by
  intro n k hk
  have hkey : ∫ x in (0:ℝ)..1, x ^ k * Polynomial.aeval x
        (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) = 0 :=
    key n k n hk le_rfl
  have hrod : ∀ x : ℝ, x ^ k * Polynomial.aeval x
        (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n))
      = (Nat.factorial n : ℝ) * (x ^ k * Polynomial.aeval x (Polynomial.shiftedLegendre n)) := by
    intro x
    have h1 : Polynomial.aeval x ((Nat.factorial n : Polynomial ℤ) * Polynomial.shiftedLegendre n)
        = Polynomial.aeval x
          (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - (Polynomial.X : Polynomial ℤ)) ^ n)) := by
      rw [Polynomial.factorial_mul_shiftedLegendre_eq]
    rw [map_mul, Polynomial.aeval_natCast] at h1
    rw [← h1]
    ring
  have h2 : ∫ x in (0:ℝ)..1, (Nat.factorial n : ℝ) * (x ^ k * Polynomial.aeval x (Polynomial.shiftedLegendre n)) = 0 :=
    (intervalIntegral.integral_congr (fun x _ => (hrod x).symm)).trans hkey
  rw [intervalIntegral.integral_const_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)

end SphereLib.Legendre
