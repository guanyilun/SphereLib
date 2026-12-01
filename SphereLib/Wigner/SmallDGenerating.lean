import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip

/-!
# The generating function of the Wigner small-d functions

`d^l_{m'm}(β)` is, up to a factorial ratio, the coefficient of `X^(l+m')` in
`(c X + s)^(l+m) (-s X + c)^(l-m)` with `c = cos(β/2)`, `s = sin(β/2)`: the rotation acting on spinor monomials.
`coeff_linear_pow_mul` is the general coefficient formula for a product of two binomial powers.

The proofs were found by the riemann project's formalization service (2026-11-30) and checked by Lean;
they are kept as found in `Internal` namespaces.
-/

open SphereLib.Wigner

namespace SphereLib.Wigner.Internal.Coeff

theorem wgen_coeff_pow_lin (p q : ℝ) (a k : ℕ) :
    ((Polynomial.C p * Polynomial.X + Polynomial.C q) ^ a).coeff k
      = (a.choose k : ℝ) * p ^ k * q ^ (a - k) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have h : ∀ m ∈ Finset.range (a + 1),
      ((Polynomial.C p * Polynomial.X) ^ m * (Polynomial.C q) ^ (a - m)
          * ((a.choose m : ℕ) : Polynomial ℝ)).coeff k
        = if k = m then p ^ m * q ^ (a - m) * (a.choose m : ℝ) else 0 := by
    intro m _
    have e : (Polynomial.C p * Polynomial.X) ^ m * (Polynomial.C q) ^ (a - m)
          * ((a.choose m : ℕ) : Polynomial ℝ)
        = Polynomial.C (p ^ m * q ^ (a - m) * (a.choose m : ℝ)) * Polynomial.X ^ m := by
      rw [mul_pow]
      simp only [map_mul, map_pow, map_natCast]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hk
  · ring
  · have hc : a.choose k = 0 :=
      Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk)
    simp [hc]

theorem main :
    ∀ (x y : ℝ) (a b n : ℕ), ((Polynomial.C x * Polynomial.X + Polynomial.C y) ^ a * (Polynomial.C (-y) * Polynomial.X + Polynomial.C x) ^ b).coeff n = ∑ k ∈ Finset.range (n + 1), (a.choose k : ℝ) * x ^ k * y ^ (a - k) * ((b.choose (n - k) : ℝ) * (-y) ^ (n - k) * x ^ (b - (n - k))) := by
  intro x y a b n
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [wgen_coeff_pow_lin, wgen_coeff_pow_lin]

end SphereLib.Wigner.Internal.Coeff

namespace SphereLib.Wigner.Internal.Match

theorem wgen_sqrt_mul (X Y S : ℝ) (hX : 0 ≤ X) (hY : 0 < Y) :
    Real.sqrt (X / Y) * (Y * S) = Real.sqrt (X * Y) * S := by
  have h1 : Real.sqrt (X * Y) = Real.sqrt (X / Y) * Y := by
    have h2 : X * Y = X / Y * Y ^ 2 := by field_simp
    rw [h2, Real.sqrt_mul (div_nonneg hX hY.le), Real.sqrt_sq hY.le]
  rw [h1]; ring

theorem wgen_invFac_nat (z : ℕ) :
    SphereLib.Wigner.invFacZ (z : ℤ) = 1 / (z.factorial : ℚ) := by
  rw [SphereLib.Wigner.invFacZ_nonneg (by positivity)]
  simp

theorem wgen_term (l : ℕ) (m' m : ℤ) (x y : ℝ) (a b n k : ℕ) (ha : (a : ℤ) = l + m)
    (hb : (b : ℤ) = l - m) (hn : (n : ℤ) = l + m') (hk : k ≤ a) (hkn : k ≤ n) (hq : n - k ≤ b) :
    ((a.choose k : ℕ) : ℝ) * x ^ k * y ^ (a - k) *
        (((b.choose (n - k) : ℕ) : ℝ) * (-y) ^ (n - k) * x ^ (b - (n - k))) =
      ((a.factorial * b.factorial : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (m' - m + ((a - k : ℕ) : ℤ)).natAbs *
          ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - ((a - k : ℕ) : ℤ)) *
            SphereLib.Wigner.invFacZ ((a - k : ℕ) : ℤ) *
            SphereLib.Wigner.invFacZ (m' - m + ((a - k : ℕ) : ℤ)) *
            SphereLib.Wigner.invFacZ ((l : ℤ) - m' - ((a - k : ℕ) : ℤ)) : ℚ) : ℝ) *
          x ^ (2 * (l : ℤ) + m - m' - 2 * ((a - k : ℕ) : ℤ)).toNat *
          y ^ (m' - m + 2 * ((a - k : ℕ) : ℤ)).toNat) := by
  obtain ⟨s, hs⟩ : ∃ s, a - k = s := ⟨_, rfl⟩
  rw [hs]
  obtain ⟨q, hq'⟩ : ∃ q, n - k = q := ⟨_, rfl⟩
  rw [hq'] at hq ⊢
  obtain ⟨r, hr⟩ : ∃ r, b - q = r := ⟨_, rfl⟩
  rw [hr]
  have hks : k + s = a := by omega
  have hqr : q + r = b := by omega
  have e1 : m' - m + (s : ℤ) = (q : ℤ) := by omega
  have e2 : (l : ℤ) + m - (s : ℤ) = (k : ℤ) := by omega
  have e3 : (l : ℤ) - m' - (s : ℤ) = (r : ℤ) := by omega
  have e4 : 2 * (l : ℤ) + m - m' - 2 * (s : ℤ) = ((k + r : ℕ) : ℤ) := by push_cast; omega
  have e5 : m' - m + 2 * (s : ℤ) = ((s + q : ℕ) : ℤ) := by push_cast; omega
  rw [e1, e2, e3, e4, e5, Int.natAbs_natCast, Int.toNat_natCast, Int.toNat_natCast,
    wgen_invFac_nat, wgen_invFac_nat, wgen_invFac_nat, wgen_invFac_nat]
  subst hks hqr
  rw [Nat.cast_choose ℝ (Nat.le_add_right k s), Nat.cast_choose ℝ (Nat.le_add_right q r)]
  simp only [Nat.add_sub_cancel_left]
  rw [neg_pow]
  push_cast
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hs0 : (s.factorial : ℝ) ≠ 0 := by positivity
  have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
  have hr0 : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem wgen_G_zero (l : ℕ) (m' m : ℤ) (s : ℕ) (h : (l : ℤ) + m - (s : ℤ) < 0 ∨
    m' - m + (s : ℤ) < 0 ∨ (l : ℤ) - m' - (s : ℤ) < 0) :
    ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - (s : ℤ)) *
            SphereLib.Wigner.invFacZ (s : ℤ) *
            SphereLib.Wigner.invFacZ (m' - m + (s : ℤ)) *
            SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) : ℚ) : ℝ) = 0 := by
  rcases h with h | h | h <;> simp [SphereLib.Wigner.invFacZ_neg h]

theorem wgen_sum (l : ℕ) (m' m : ℤ) (x y : ℝ) (a b n : ℕ) (hm : m ≤ (l : ℤ))
    (ha : (a : ℤ) = l + m) (hb : (b : ℤ) = l - m) (hn : (n : ℤ) = l + m') :
    (∑ k ∈ Finset.range (n + 1), ((a.choose k : ℕ) : ℝ) * x ^ k * y ^ (a - k) *
        (((b.choose (n - k) : ℕ) : ℝ) * (-y) ^ (n - k) * x ^ (b - (n - k)))) =
      ((a.factorial * b.factorial : ℕ) : ℝ) *
        ∑ s ∈ Finset.range (2 * l + 1), (-1 : ℝ) ^ (m' - m + (s : ℤ)).natAbs *
          ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - (s : ℤ)) *
            SphereLib.Wigner.invFacZ (s : ℤ) *
            SphereLib.Wigner.invFacZ (m' - m + (s : ℤ)) *
            SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) : ℚ) : ℝ) *
          x ^ (2 * (l : ℤ) + m - m' - 2 * (s : ℤ)).toNat *
          y ^ (m' - m + 2 * (s : ℤ)).toNat := by
  rw [Finset.mul_sum]
  have hL : (∑ k ∈ Finset.range (n + 1), ((a.choose k : ℕ) : ℝ) * x ^ k * y ^ (a - k) *
        (((b.choose (n - k) : ℕ) : ℝ) * (-y) ^ (n - k) * x ^ (b - (n - k)))) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ a ∧ n - k ≤ b),
        ((a.choose k : ℕ) : ℝ) * x ^ k * y ^ (a - k) *
        (((b.choose (n - k) : ℕ) : ℝ) * (-y) ^ (n - k) * x ^ (b - (n - k))) := by
    symm
    apply Finset.sum_filter_of_ne
    intro k _ hfk
    by_contra hc
    apply hfk
    by_cases h1 : k ≤ a
    · have h2 : b < n - k := by
        by_contra h3
        exact hc ⟨h1, by omega⟩
      simp [Nat.choose_eq_zero_of_lt h2]
    · simp [Nat.choose_eq_zero_of_lt (by omega : a < k)]
  have hR : (∑ s ∈ Finset.range (2 * l + 1), ((a.factorial * b.factorial : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (m' - m + (s : ℤ)).natAbs *
          ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - (s : ℤ)) *
            SphereLib.Wigner.invFacZ (s : ℤ) *
            SphereLib.Wigner.invFacZ (m' - m + (s : ℤ)) *
            SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) : ℚ) : ℝ) *
          x ^ (2 * (l : ℤ) + m - m' - 2 * (s : ℤ)).toNat *
          y ^ (m' - m + 2 * (s : ℤ)).toNat)) =
      ∑ s ∈ (Finset.range (2 * l + 1)).filter (fun s => s ≤ a ∧ a - s ≤ n ∧ n - (a - s) ≤ b),
        ((a.factorial * b.factorial : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (m' - m + (s : ℤ)).natAbs *
          ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - (s : ℤ)) *
            SphereLib.Wigner.invFacZ (s : ℤ) *
            SphereLib.Wigner.invFacZ (m' - m + (s : ℤ)) *
            SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) : ℚ) : ℝ) *
          x ^ (2 * (l : ℤ) + m - m' - 2 * (s : ℤ)).toNat *
          y ^ (m' - m + 2 * (s : ℤ)).toNat) := by
    symm
    apply Finset.sum_filter_of_ne
    intro s _ hfs
    by_contra hc
    apply hfs
    have hneg : (l : ℤ) + m - (s : ℤ) < 0 ∨ m' - m + (s : ℤ) < 0 ∨ (l : ℤ) - m' - (s : ℤ) < 0 := by
      omega
    simp [wgen_G_zero l m' m s hneg]
  rw [hL, hR]
  refine Finset.sum_nbij' (fun k => a - k) (fun s => a - s) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact wgen_term l m' m x y a b n k ha hb hn hk.2.1 (by omega) hk.2.2

theorem main : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), |m'| ≤ (l : ℤ) → |m| ≤ (l : ℤ) → SphereLib.Wigner.smallD l m' m β = Real.sqrt (((((l : ℤ) + m').toNat.factorial * ((l : ℤ) - m').toNat.factorial : ℕ) : ℝ) / ((((l : ℤ) + m).toNat.factorial * ((l : ℤ) - m).toNat.factorial : ℕ) : ℝ)) * ∑ k ∈ Finset.range (((l : ℤ) + m').toNat + 1), ((((l : ℤ) + m).toNat.choose k : ℕ) : ℝ) * Real.cos (β / 2) ^ k * Real.sin (β / 2) ^ (((l : ℤ) + m).toNat - k) * (((((l : ℤ) - m).toNat.choose (((l : ℤ) + m').toNat - k) : ℕ) : ℝ) * (-Real.sin (β / 2)) ^ (((l : ℤ) + m').toNat - k) * Real.cos (β / 2) ^ (((l : ℤ) - m).toNat - (((l : ℤ) + m').toNat - k))) := by
  intro l m' m β hm' hm
  have hm1 := abs_le.mp hm
  have hm'1 := abs_le.mp hm'
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ((l : ℤ) + m).toNat = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ((l : ℤ) - m).toNat = b := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((l : ℤ) + m').toNat = n := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ((l : ℤ) - m').toNat = c := ⟨_, rfl⟩
  have ha' : (a : ℤ) = l + m := by omega
  have hb' : (b : ℤ) = l - m := by omega
  have hn' : (n : ℤ) = l + m' := by omega
  have hc' : (c : ℤ) = l - m' := by omega
  rw [ha, hb, hn, hc]
  have hf : ((SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') *
      SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ) =
      ((n.factorial * c.factorial * a.factorial * b.factorial : ℕ) : ℝ) := by
    rw [SphereLib.Wigner.facZ_nonneg (by omega : (0 : ℤ) ≤ (l : ℤ) + m'),
      SphereLib.Wigner.facZ_nonneg (by omega : (0 : ℤ) ≤ (l : ℤ) - m'),
      SphereLib.Wigner.facZ_nonneg (by omega : (0 : ℤ) ≤ (l : ℤ) + m),
      SphereLib.Wigner.facZ_nonneg (by omega : (0 : ℤ) ≤ (l : ℤ) - m), hn, hc, ha, hb]
    push_cast
    ring
  unfold SphereLib.Wigner.smallD
  rw [hf, wgen_sum l m' m (Real.cos (β / 2)) (Real.sin (β / 2)) a b n hm1.2 ha' hb' hn']
  rw [mul_assoc, wgen_sqrt_mul _ _ _ (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b)))]
  congr 1
  push_cast
  ring

end SphereLib.Wigner.Internal.Match

namespace SphereLib.Wigner

/-- The coefficients of `(x X + y)^a (-y X + x)^b`. -/
theorem coeff_linear_pow_mul : ∀ (x y : ℝ) (a b n : ℕ),
    ((Polynomial.C x * Polynomial.X + Polynomial.C y) ^ a * (Polynomial.C (-y) * Polynomial.X + Polynomial.C x) ^ b).coeff n =
      ∑ k ∈ Finset.range (n + 1), (a.choose k : ℝ) * x ^ k * y ^ (a - k) *
        ((b.choose (n - k) : ℝ) * (-y) ^ (n - k) * x ^ (b - (n - k))) :=
  Internal.Coeff.main

/-- The generating function: `d^l_{m'm}(β)` as a coefficient of `(c X + s)^(l+m) (-s X + c)^(l-m)`. -/
theorem smallD_eq_coeff : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), |m'| ≤ (l : ℤ) → |m| ≤ (l : ℤ) →
  smallD l m' m β =
    Real.sqrt (((((l : ℤ) + m').toNat.factorial * ((l : ℤ) - m').toNat.factorial : ℕ) : ℝ) /
        ((((l : ℤ) + m).toNat.factorial * ((l : ℤ) - m).toNat.factorial : ℕ) : ℝ)) *
      ((Polynomial.C (Real.cos (β / 2)) * Polynomial.X + Polynomial.C (Real.sin (β / 2))) ^ ((l : ℤ) + m).toNat *
        (Polynomial.C (-Real.sin (β / 2)) * Polynomial.X + Polynomial.C (Real.cos (β / 2))) ^ ((l : ℤ) - m).toNat).coeff
        ((l : ℤ) + m').toNat := by
  intro l m' m β h' h
  rw [coeff_linear_pow_mul, Internal.Match.main l m' m β h' h]

end SphereLib.Wigner
