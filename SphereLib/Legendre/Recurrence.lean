import Mathlib

/-!
# Three-term recurrence of the shifted Legendre polynomials

For Mathlib's `Polynomial.shiftedLegendre` (`P̃ₙ(x) = Pₙ(1 - 2x)`), and `n ≥ 1`:
`(n+1) P̃ₙ₊₁ = (2n+1)(1 - 2X) P̃ₙ - n P̃ₙ₋₁` in `ℤ[X]`, proved by comparing coefficients
(`Polynomial.coeff_shiftedLegendre`), which reduces it to binomial identities.

Proof by MiMo (agent job sphlean_cal, item C2, 2026-11-30), checked by `lean_judge.py`.
-/

namespace SphereLib.Legendre

private theorem coeff_one_sub_two_X_mul_succ (p : Polynomial ℤ) (m : ℕ) :
    ((1 - 2 * Polynomial.X) * p).coeff (m + 1) = p.coeff (m + 1) - 2 * p.coeff m := by
  rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_mul]

private theorem coeff_one_sub_two_X_mul_zero (p : Polynomial ℤ) :
    ((1 - 2 * Polynomial.X) * p).coeff 0 = p.coeff 0 := by
  rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_mul_zero]
  ring

-- transfer lemma 1 (general k): (n+1-k) E(n+1,k) = (n+1+k) E(n,k)
private theorem binom_r1_gen (n k : ℕ) :
    (n + 1 - k) * (Nat.choose (n + 1) k * Nat.choose (n + 1 + k) (n + 1))
      = (n + 1 + k) * (Nat.choose n k * Nat.choose (n + k) n) := by
  have h1 : Nat.choose (n + 1) k * (n + 1 - k) = Nat.choose n k * (n + 1) :=
    (Nat.choose_mul_succ_eq n k).symm
  have h2 : Nat.choose (n + 1 + k) k * (n + 1) = Nat.choose (n + k) k * (n + 1 + k) := by
    have h := Nat.choose_mul_succ_eq (n + k) k
    rw [Nat.add_right_comm n k 1, Nat.add_sub_cancel] at h
    exact h.symm
  have hs1 : Nat.choose (n + 1 + k) (n + 1) = Nat.choose (n + 1 + k) k :=
    Nat.choose_symm_of_eq_add rfl
  have hs2 : Nat.choose (n + k) n = Nat.choose (n + k) k :=
    Nat.choose_symm_of_eq_add rfl
  calc (n + 1 - k) * (Nat.choose (n + 1) k * Nat.choose (n + 1 + k) (n + 1))
      = (Nat.choose (n + 1) k * (n + 1 - k)) * Nat.choose (n + 1 + k) (n + 1) := by ring
    _ = (Nat.choose n k * (n + 1)) * Nat.choose (n + 1 + k) (n + 1) := by rw [h1]
    _ = Nat.choose n k * (Nat.choose (n + 1 + k) (n + 1) * (n + 1)) := by ring
    _ = Nat.choose n k * (Nat.choose (n + 1 + k) k * (n + 1)) := by rw [hs1]
    _ = Nat.choose n k * (Nat.choose (n + k) k * (n + 1 + k)) := by rw [h2]
    _ = (n + 1 + k) * (Nat.choose n k * Nat.choose (n + k) k) := by ring
    _ = (n + 1 + k) * (Nat.choose n k * Nat.choose (n + k) n) := by rw [← hs2]

-- transfer lemma 2 (general k): (n+k) E(n-1,k) = (n-k) E(n,k)
private theorem binom_r2_gen (n k : ℕ) (hn : 1 ≤ n) :
    (n + k) * (Nat.choose (n - 1) k * Nat.choose (n - 1 + k) (n - 1))
      = (n - k) * (Nat.choose n k * Nat.choose (n + k) n) := by
  have h1 : Nat.choose (n - 1) k * n = Nat.choose n k * (n - k) := by
    have h := Nat.choose_mul_succ_eq (n - 1) k
    rw [Nat.sub_add_cancel hn] at h
    exact h
  have h2 : Nat.choose (n + k - 1) k * (n + k) = Nat.choose (n + k) k * n := by
    have h := Nat.choose_mul_succ_eq (n + k - 1) k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n + k)] at h
    rw [Nat.add_sub_cancel] at h
    exact h
  have hs1 : Nat.choose (n - 1 + k) (n - 1) = Nat.choose (n - 1 + k) k :=
    Nat.choose_symm_of_eq_add rfl
  have hs2 : Nat.choose (n + k) n = Nat.choose (n + k) k :=
    Nat.choose_symm_of_eq_add rfl
  have hnk : n + k - 1 = n - 1 + k := by omega
  calc (n + k) * (Nat.choose (n - 1) k * Nat.choose (n - 1 + k) (n - 1))
      = (n + k) * (Nat.choose (n - 1) k * Nat.choose (n - 1 + k) k) := by rw [hs1]
    _ = (n + k) * (Nat.choose (n - 1) k * Nat.choose (n + k - 1) k) := by rw [← hnk]
    _ = Nat.choose (n - 1) k * (Nat.choose (n + k - 1) k * (n + k)) := by ring
    _ = Nat.choose (n - 1) k * (Nat.choose (n + k) k * n) := by rw [h2]
    _ = (Nat.choose (n - 1) k * n) * Nat.choose (n + k) n := by rw [← hs2]; ring
    _ = (Nat.choose n k * (n - k)) * Nat.choose (n + k) n := by rw [h1]
    _ = (n - k) * (Nat.choose n k * Nat.choose (n + k) n) := by ring

-- transfer lemma 3 (1 <= k <= n): (n-k+1)(n+k) E'(n,k) = k^2 E(n,k)
private theorem binom_r3_gen (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n - k + 1) * (n + k) * (Nat.choose n (k - 1) * Nat.choose (n + k - 1) n)
      = k * k * (Nat.choose n k * Nat.choose (n + k) n) := by
  have hsub : n - (k - 1) = n - k + 1 := by omega
  have h1 : k * Nat.choose n k = (n - k + 1) * Nat.choose n (k - 1) := by
    have h := Nat.choose_succ_right_eq n (k - 1)
    rw [Nat.sub_add_cancel hk, hsub] at h
    rw [mul_comm k, mul_comm (n - k + 1)]
    exact h
  have h2 : k * Nat.choose (n + k) k = (n + k) * Nat.choose (n + k - 1) (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (n + k - 1) (k - 1)
    rw [Nat.sub_add_cancel hk] at h
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n + k)] at h
    rw [mul_comm (Nat.choose (n + k) k) k] at h
    exact h.symm
  have hs4 : Nat.choose (n + k - 1) (k - 1) = Nat.choose (n + k - 1) n := by
    apply Nat.choose_symm_of_eq_add
    omega
  have hs2 : Nat.choose (n + k) n = Nat.choose (n + k) k :=
    Nat.choose_symm_of_eq_add rfl
  calc (n - k + 1) * (n + k) * (Nat.choose n (k - 1) * Nat.choose (n + k - 1) n)
      = (n - k + 1) * (n + k) * (Nat.choose n (k - 1) * Nat.choose (n + k - 1) (k - 1)) := by
        rw [← hs4]
    _ = ((n - k + 1) * Nat.choose n (k - 1)) * ((n + k) * Nat.choose (n + k - 1) (k - 1)) := by
        ring
    _ = (k * Nat.choose n k) * (k * Nat.choose (n + k) k) := by rw [← h1, ← h2]
    _ = k * k * (Nat.choose n k * Nat.choose (n + k) k) := by ring
    _ = k * k * (Nat.choose n k * Nat.choose (n + k) n) := by rw [hs2]

-- m-forms (k = m + 1)
private theorem binom_r1 (n m : ℕ) :
    (n - m) * (Nat.choose (n + 1) (m + 1) * Nat.choose (n + 1 + (m + 1)) (n + 1))
      = (n + m + 2) * (Nat.choose n (m + 1) * Nat.choose (n + (m + 1)) n) := by
  have h := binom_r1_gen n (m + 1)
  have e1 : n + 1 - (m + 1) = n - m := by omega
  have e2 : n + 1 + (m + 1) = n + m + 2 := by omega
  rw [← e1, ← e2]
  exact h

private theorem binom_r2 (n m : ℕ) (hn : 1 ≤ n) :
    (n + m + 1) * (Nat.choose (n - 1) (m + 1) * Nat.choose (n - 1 + (m + 1)) (n - 1))
      = (n - (m + 1)) * (Nat.choose n (m + 1) * Nat.choose (n + (m + 1)) n) := by
  have h := binom_r2_gen n (m + 1) hn
  have e : n + (m + 1) = n + m + 1 := by omega
  rw [← e]
  exact h

private theorem binom_r3 (n m : ℕ) (hm : m + 1 ≤ n) :
    (n - (m + 1) + 1) * (n + m + 1) * (Nat.choose n m * Nat.choose (n + m) n)
      = (m + 1) * (m + 1) * (Nat.choose n (m + 1) * Nat.choose (n + (m + 1)) n) := by
  have h := binom_r3_gen n (m + 1) (by omega) hm
  have e : n + (m + 1) = n + m + 1 := by omega
  rw [← e]
  exact h

-- the three-term coefficient identity in ℤ
private theorem binom_main (n m : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℤ) *
        (((Nat.choose (n + 1) (m + 1) : ℕ) : ℤ) * ((Nat.choose (n + 1 + (m + 1)) (n + 1) : ℕ) : ℤ))
      + ((n : ℕ) : ℤ) *
        (((Nat.choose (n - 1) (m + 1) : ℕ) : ℤ) * ((Nat.choose (n - 1 + (m + 1)) (n - 1) : ℕ) : ℤ))
      = ((2 * n + 1 : ℕ) : ℤ) *
        (((Nat.choose n (m + 1) : ℕ) : ℤ) * ((Nat.choose (n + (m + 1)) n : ℕ) : ℤ))
      + 2 * ((2 * n + 1 : ℕ) : ℤ) *
        (((Nat.choose n m : ℕ) : ℤ) * ((Nat.choose (n + m) n : ℕ) : ℤ)) := by
  rcases le_or_gt (m + 1) n with hkn | hkn
  · -- case m + 1 <= n
    have r1 := binom_r1 n m
    have r2 := binom_r2 n m hn
    have r3 := binom_r3 n m hkn
    have r1z := congrArg (fun x : ℕ => (x : ℤ)) r1
    have r2z := congrArg (fun x : ℕ => (x : ℤ)) r2
    have r3z := congrArg (fun x : ℕ => (x : ℤ)) r3
    push_cast at r1z r2z r3z ⊢
    rw [Nat.cast_sub (by omega : m ≤ n)] at r1z
    rw [Nat.cast_sub (by omega : m + 1 ≤ n)] at r2z r3z
    push_cast at r1z r2z r3z ⊢
    have key :
        (((n : ℤ) - m) * ((n : ℤ) - m) * ((n : ℤ) + m + 1) * ((m : ℤ) + 1) * ((m : ℤ) + 1)) *
          (((n : ℤ) + 1) *
              (((Nat.choose (n + 1) (m + 1) : ℕ) : ℤ) *
                ((Nat.choose (n + 1 + (m + 1)) (n + 1) : ℕ) : ℤ))
            + (n : ℤ) *
              (((Nat.choose (n - 1) (m + 1) : ℕ) : ℤ) *
                ((Nat.choose (n - 1 + (m + 1)) (n - 1) : ℕ) : ℤ)))
      = (((n : ℤ) - m) * ((n : ℤ) - m) * ((n : ℤ) + m + 1) * ((m : ℤ) + 1) * ((m : ℤ) + 1)) *
          ((2 * (n : ℤ) + 1) *
              (((Nat.choose n (m + 1) : ℕ) : ℤ) *
                ((Nat.choose (n + (m + 1)) n : ℕ) : ℤ))
            + 2 * (2 * (n : ℤ) + 1) *
              (((Nat.choose n m : ℕ) : ℤ) * ((Nat.choose (n + m) n : ℕ) : ℤ))) := by
      linear_combination
        r1z * (((n : ℤ) - m) * ((n : ℤ) + m + 1) * ((m : ℤ) + 1) * ((m : ℤ) + 1) * ((n : ℤ) + 1))
        + r2z * (((n : ℤ) - m) * ((n : ℤ) - m) * ((m : ℤ) + 1) * ((m : ℤ) + 1) * (n : ℤ))
        + r3z * (-2 * (2 * (n : ℤ) + 1) * ((n : ℤ) - m) * ((m : ℤ) + 1) * ((m : ℤ) + 1))
    have ha : 0 < (n : ℤ) - m := by omega
    have hb : 0 < (n : ℤ) + m + 1 := by omega
    have hc : 0 < (m : ℤ) + 1 := by omega
    have hW : (((n : ℤ) - m) * ((n : ℤ) - m) * ((n : ℤ) + m + 1) * ((m : ℤ) + 1) * ((m : ℤ) + 1)) ≠ 0 :=
      ne_of_gt (mul_pos (mul_pos (mul_pos (mul_pos ha ha) hb) hc) hc)
    exact mul_left_cancel₀ hW key
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkn) with he | hl
    · -- case m = n
      subst he
      have z1 : Nat.choose (n - 1) (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have z2 : Nat.choose n (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have e1 : n + 1 + (n + 1) = 2 * n + 2 := by omega
      have e3 : n + n = 2 * n := by omega
      have h2 : Nat.choose (2 * n + 2) (n + 1) = 2 * Nat.choose (2 * n + 1) n := by
        have hp := Nat.choose_succ_succ' (2 * n + 1) n
        have hs : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n :=
          Nat.choose_symm_of_eq_add (by omega : 2 * n + 1 = (n + 1) + n)
        rw [hs] at hp
        linarith
      have h3 : Nat.choose (2 * n + 1) n * (n + 1) = Nat.choose (2 * n) n * (2 * n + 1) := by
        have h := Nat.choose_mul_succ_eq (2 * n) n
        rw [show 2 * n + 1 - n = n + 1 by omega] at h
        exact h.symm
      rw [z1, z2, Nat.choose_self, Nat.choose_self, e1, e3, h2]
      push_cast
      simp only [one_mul, mul_zero, zero_mul, zero_add, add_zero]
      have h3z : ((Nat.choose (2 * n + 1) n : ℕ) : ℤ) * ((n : ℤ) + 1)
          = ((Nat.choose (2 * n) n : ℕ) : ℤ) * (2 * (n : ℤ) + 1) := by
        exact_mod_cast h3
      linear_combination h3z * 2
    · -- case n < m (all binomials vanish)
      have z1 : Nat.choose (n + 1) (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have z2 : Nat.choose (n - 1) (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have z3 : Nat.choose n (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have z4 : Nat.choose n m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [z1, z2, z3, z4]
      push_cast
      ring

private theorem coeff_id (n m : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℤ) *
        ((-1) ^ (m + 1) * ((Nat.choose (n + 1) (m + 1) : ℕ) : ℤ) *
          ((Nat.choose (n + 1 + (m + 1)) (n + 1) : ℕ) : ℤ))
    = ((2 * n + 1 : ℕ) : ℤ) *
        (((-1) ^ (m + 1) * ((Nat.choose n (m + 1) : ℕ) : ℤ) *
            ((Nat.choose (n + (m + 1)) n : ℕ) : ℤ))
          - 2 * ((-1) ^ m * ((Nat.choose n m : ℕ) : ℤ) *
            ((Nat.choose (n + m) n : ℕ) : ℤ)))
      - ((n : ℕ) : ℤ) *
        ((-1) ^ (m + 1) * ((Nat.choose (n - 1) (m + 1) : ℕ) : ℤ) *
          ((Nat.choose (n - 1 + (m + 1)) (n - 1) : ℕ) : ℤ)) := by
  have h := binom_main n m hn
  push_cast at h ⊢
  have hm1 : (-1 : ℤ) ^ m = -(-1) ^ (m + 1) := by
    rw [pow_succ]
    ring
  rw [hm1]
  linear_combination h * ((-1 : ℤ) ^ (m + 1))

theorem shiftedLegendre_recurrence :
    ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.shiftedLegendre (n + 1)
        = ((2 * n + 1 : ℕ) : Polynomial ℤ) * (1 - 2 * Polynomial.X) * Polynomial.shiftedLegendre n
          - (n : Polynomial ℤ) * Polynomial.shiftedLegendre (n - 1) := by
  intro n hn
  refine Polynomial.ext ?_
  intro k
  rcases k with _ | m
  · rw [Polynomial.coeff_sub, mul_assoc]
    simp only [Polynomial.coeff_natCast_mul]
    rw [coeff_one_sub_two_X_mul_zero, Polynomial.coeff_shiftedLegendre,
      Polynomial.coeff_shiftedLegendre, Polynomial.coeff_shiftedLegendre]
    push_cast
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.choose_self, mul_one, Nat.cast_one]
    ring
  · rw [Polynomial.coeff_sub, mul_assoc]
    simp only [Polynomial.coeff_natCast_mul]
    rw [coeff_one_sub_two_X_mul_succ, Polynomial.coeff_shiftedLegendre,
      Polynomial.coeff_shiftedLegendre, Polynomial.coeff_shiftedLegendre,
      Polynomial.coeff_shiftedLegendre]
    exact coeff_id n m hn

end SphereLib.Legendre
