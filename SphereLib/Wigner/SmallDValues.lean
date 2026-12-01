import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip

/-!
# Special values of the Wigner small-d functions

The sign convention `d^1_{10}`, and the values at `β = 0` and `β = π`.

The proofs were found by the riemann project's formalization service (2026-11-30) and checked by Lean;
they are kept as found in `Internal` namespaces.
-/

open SphereLib.Wigner

namespace SphereLib.Wigner.Internal.OneOneZero

theorem main : ∀ β : ℝ, SphereLib.Wigner.smallD 1 1 0 β = -Real.sin β / Real.sqrt 2 := by
  intro β
  simp [SphereLib.Wigner.smallD, SphereLib.Wigner.facZ, SphereLib.Wigner.invFacZ,
    Finset.sum_range_succ]
  have hs : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    calc
      Real.sin β = Real.sin (2 * (β / 2)) := by congr 1 <;> ring
      _ = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by rw [Real.sin_two_mul]
  rw [hs]
  have hroot : Real.sqrt 2 ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [hroot]
  rw [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]

end SphereLib.Wigner.Internal.OneOneZero

namespace SphereLib.Wigner.Internal.Zero

noncomputable def smallDZeroTerm (l : ℕ) (m' m : ℤ) (s : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m' - m + (s : ℤ)).natAbs *
    ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - (s : ℤ)) *
      SphereLib.Wigner.invFacZ (s : ℤ) *
      SphereLib.Wigner.invFacZ (m' - m + (s : ℤ)) *
      SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) : ℚ) : ℝ) *
    Real.cos ((0 : ℝ) / 2) ^ (2 * (l : ℤ) + m - m' - 2 * (s : ℤ)).toNat *
    Real.sin ((0 : ℝ) / 2) ^ (m' - m + 2 * (s : ℤ)).toNat

theorem smallDZeroTerm_pos (l : ℕ) (m' m : ℤ) (s : ℕ) (hs : 0 < s) :
    smallDZeroTerm l m' m s = 0 := by
  dsimp [smallDZeroTerm]
  by_cases hneg : m' - m + (s : ℤ) < 0
  · rw [SphereLib.Wigner.invFacZ_neg hneg]
    simp
  · have hp : 0 < m' - m + 2 * (s : ℤ) := by omega
    have hnat : 0 < (m' - m + 2 * (s : ℤ)).toNat := by
      by_contra h
      have hz : (m' - m + 2 * (s : ℤ)).toNat = 0 := by omega
      have hc : (((m' - m + 2 * (s : ℤ)).toNat : ℕ) : ℤ) = m' - m + 2 * (s : ℤ) :=
        Int.toNat_of_nonneg (le_of_lt hp)
      rw [hz] at hc
      omega
    have hsin : Real.sin ((0 : ℝ) / 2) ^ (m' - m + 2 * (s : ℤ)).toNat = 0 := by
      have hv : Real.sin ((0 : ℝ) / 2) = 0 := by norm_num [Real.sin_zero]
      rw [hv]
      exact zero_pow (Nat.ne_of_gt hnat)
    rw [hsin]
    ring

theorem smallDZeroTerm_zero_ne (l : ℕ) (m' m : ℤ) (h : m' ≠ m) :
    smallDZeroTerm l m' m 0 = 0 := by
  dsimp [smallDZeroTerm]
  simp only [add_zero, sub_zero, mul_zero]
  have hq : m' - m ≠ 0 := sub_ne_zero.mpr h
  by_cases hneg : m' - m < 0
  · rw [SphereLib.Wigner.invFacZ_neg hneg]
    simp
  · have hp : 0 < m' - m := by omega
    have hnat : 0 < (m' - m).toNat := by
      by_contra hh
      have hz : (m' - m).toNat = 0 := by omega
      have hc : (((m' - m).toNat : ℕ) : ℤ) = m' - m :=
        Int.toNat_of_nonneg (le_of_lt hp)
      rw [hz] at hc
      omega
    have hsin : Real.sin ((0 : ℝ) / 2) ^ (m' - m).toNat = 0 := by
      have hv : Real.sin ((0 : ℝ) / 2) = 0 := by norm_num [Real.sin_zero]
      rw [hv]
      exact zero_pow (Nat.ne_of_gt hnat)
    rw [hsin]
    ring

theorem main : ∀ (l : ℕ) (m' m : ℤ), |m'| ≤ l → |m| ≤ l → SphereLib.Wigner.smallD l m' m 0 = if m' = m then 1 else 0 := by
  intro l m' m hm' hm
  classical
  have hsum : (∑ s ∈ Finset.range (2 * l + 1), smallDZeroTerm l m' m s) =
      smallDZeroTerm l m' m 0 := by
    rw [Finset.sum_eq_single 0]
    · intro s hs hne
      exact smallDZeroTerm_pos l m' m s (Nat.pos_of_ne_zero hne)
    · simp
  unfold SphereLib.Wigner.smallD
  change Real.sqrt ((SphereLib.Wigner.facZ ((l : ℤ) + m') *
      SphereLib.Wigner.facZ ((l : ℤ) - m') *
      SphereLib.Wigner.facZ ((l : ℤ) + m) *
      SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ) *
      (∑ s ∈ Finset.range (2 * l + 1), smallDZeroTerm l m' m s) =
      (if m' = m then 1 else 0)
  rw [hsum]
  by_cases hEq : m' = m
  · subst m'
    have hml : m ≤ (l : ℤ) := (abs_le.mp hm).2
    have hml' : -(l : ℤ) ≤ m := (abs_le.mp hm).1
    simp [smallDZeroTerm, SphereLib.Wigner.facZ, SphereLib.Wigner.invFacZ,
      Int.not_lt_of_ge (show 0 ≤ (l : ℤ) + m by omega),
      Int.not_lt_of_ge (show 0 ≤ (l : ℤ) - m by omega)]
    let A : ℝ := ↑((↑l + m).toNat.factorial)
    let B : ℝ := ↑((↑l - m).toNat.factorial)
    change Real.sqrt A * Real.sqrt B * Real.sqrt A * Real.sqrt B * (A⁻¹ * B⁻¹) = 1
    have hAp : 0 < A := by dsimp [A]; positivity
    have hBp : 0 < B := by dsimp [B]; positivity
    have hAsq : Real.sqrt A * Real.sqrt A = A := by
      calc
        Real.sqrt A * Real.sqrt A = Real.sqrt A ^ 2 := by ring
        _ = A := Real.sq_sqrt (le_of_lt hAp)
    have hBsq : Real.sqrt B * Real.sqrt B = B := by
      calc
        Real.sqrt B * Real.sqrt B = Real.sqrt B ^ 2 := by ring
        _ = B := Real.sq_sqrt (le_of_lt hBp)
    calc
      Real.sqrt A * Real.sqrt B * Real.sqrt A * Real.sqrt B * (A⁻¹ * B⁻¹) =
          (Real.sqrt A * Real.sqrt A) * (Real.sqrt B * Real.sqrt B) * (A⁻¹ * B⁻¹) := by ring
      _ = A * B * (A⁻¹ * B⁻¹) := by rw [hAsq, hBsq]
      _ = 1 := by field_simp [ne_of_gt hAp, ne_of_gt hBp] <;> ring
  · simp [hEq, smallDZeroTerm_zero_ne l m' m hEq]

end SphereLib.Wigner.Internal.Zero

namespace SphereLib.Wigner.Internal.Pi

noncomputable abbrev wdPiTerm (l : ℕ) (m' m : ℤ) (s : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m' - m + (s : ℤ)).natAbs *
    ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - (s : ℤ)) * SphereLib.Wigner.invFacZ (s : ℤ) *
      SphereLib.Wigner.invFacZ (m' - m + (s : ℤ)) * SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) : ℚ) : ℝ) *
    Real.cos (Real.pi / 2) ^ (2 * (l : ℤ) + m - m' - 2 * (s : ℤ)).toNat *
    Real.sin (Real.pi / 2) ^ (m' - m + 2 * (s : ℤ)).toNat

lemma wdPiTerm_zero_A {l : ℕ} {m' m : ℤ} {s : ℕ}
    (hA : (l : ℤ) + m - (s : ℤ) < 0) : wdPiTerm l m' m s = 0 := by
  unfold wdPiTerm
  simp [SphereLib.Wigner.invFacZ_neg hA]

lemma wdPiTerm_zero_D {l : ℕ} {m' m : ℤ} {s : ℕ}
    (hD : (l : ℤ) - m' - (s : ℤ) < 0) : wdPiTerm l m' m s = 0 := by
  unfold wdPiTerm
  simp [SphereLib.Wigner.invFacZ_neg hD]

lemma wdPiTerm_zero_q {l : ℕ} {m' m : ℤ} {s : ℕ}
    (hA : 0 ≤ (l : ℤ) + m - (s : ℤ))
    (hD : 0 ≤ (l : ℤ) - m' - (s : ℤ))
    (hq : 2 * (l : ℤ) + m - m' - 2 * (s : ℤ) ≠ 0) : wdPiTerm l m' m s = 0 := by
  have hqpos : 0 < (2 * (l : ℤ) + m - m' - 2 * (s : ℤ)).toNat := by
    have hnonneg : 0 ≤ 2 * (l : ℤ) + m - m' - 2 * (s : ℤ) := by omega
    have hcast : (((2 * (l : ℤ) + m - m' - 2 * (s : ℤ)).toNat : ℕ) : ℤ) =
        2 * (l : ℤ) + m - m' - 2 * (s : ℤ) := Int.toNat_of_nonneg hnonneg
    have hn : (2 * (l : ℤ) + m - m' - 2 * (s : ℤ)).toNat ≠ 0 := by
      intro hz
      apply hq
      rw [← hcast, hz]
      norm_num
    omega
  have hnat : (2 * (l : ℤ) + m - m' - 2 * (s : ℤ)).toNat ≠ 0 := by omega
  unfold wdPiTerm
  rw [Real.cos_pi_div_two, zero_pow hnat]
  simp

lemma wdPiTerm_zero_of_neq {l : ℕ} {m' m : ℤ} {s : ℕ}
    (hneq : m' ≠ -m)
    (hA : (l : ℤ) + m - (s : ℤ) ≥ 0)
    (hD : (l : ℤ) - m' - (s : ℤ) ≥ 0) : wdPiTerm l m' m s = 0 := by
  apply wdPiTerm_zero_q hA hD
  intro hq
  have hsum : ((l : ℤ) + m - (s : ℤ)) + ((l : ℤ) - m' - (s : ℤ)) = 0 := by omega
  have hA0 : (l : ℤ) + m - (s : ℤ) = 0 := by omega
  have hD0 : (l : ℤ) - m' - (s : ℤ) = 0 := by omega
  apply hneq
  omega

lemma wdPiMatchedProduct (l : ℕ) (m : ℤ)
    (hmlo : -(l : ℤ) ≤ m) (hmhi : m ≤ (l : ℤ)) :
    Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) - m) * SphereLib.Wigner.facZ ((l : ℤ) + m) *
      SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ)) *
      wdPiTerm l (-m) m ((l : ℤ) + m).toNat = (-1 : ℝ) ^ ((l : ℤ) - m).natAbs := by
  have hp : 0 ≤ (l : ℤ) + m := by omega
  have hn : 0 ≤ (l : ℤ) - m := by omega
  have hsc : ((((l : ℤ) + m).toNat : ℕ) : ℤ) = (l : ℤ) + m := Int.toNat_of_nonneg hp
  have hA : (l : ℤ) + m - ((((l : ℤ) + m).toNat : ℕ) : ℤ) = 0 := by rw [hsc]; ring
  have hC : -m - m + ((((l : ℤ) + m).toNat : ℕ) : ℤ) = (l : ℤ) - m := by rw [hsc]; ring
  have hD : (l : ℤ) - (-m) - ((((l : ℤ) + m).toNat : ℕ) : ℤ) = 0 := by rw [hsc]; ring
  have hq : 2 * (l : ℤ) + m - (-m) - 2 * ((((l : ℤ) + m).toNat : ℕ) : ℤ) = 0 := by rw [hsc]; ring
  have hsin : -m - m + 2 * ((((l : ℤ) + m).toNat : ℕ) : ℤ) = 2 * (l : ℤ) := by rw [hsc]; ring
  have hroot : Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) - m) * SphereLib.Wigner.facZ ((l : ℤ) + m) *
      SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ)) =
      (SphereLib.Wigner.facZ ((l : ℤ) - m) : ℝ) * (SphereLib.Wigner.facZ ((l : ℤ) + m) : ℝ) := by
    have hf1 : SphereLib.Wigner.facZ ((l : ℤ) - m) = ((((l : ℤ) - m).toNat.factorial : ℕ) : ℚ) :=
      SphereLib.Wigner.facZ_nonneg hn
    have hf2 : SphereLib.Wigner.facZ ((l : ℤ) + m) = ((((l : ℤ) + m).toNat.factorial : ℕ) : ℚ) :=
      SphereLib.Wigner.facZ_nonneg hp
    rw [hf1, hf2]
    push_cast
    have hpos1 : 0 ≤ (((l : ℤ) - m).toNat.factorial : ℝ) := by positivity
    have hpos2 : 0 ≤ (((l : ℤ) + m).toNat.factorial : ℝ) := by positivity
    have hprod : 0 ≤ (((l : ℤ) - m).toNat.factorial : ℝ) * (((l : ℤ) + m).toNat.factorial : ℝ) := mul_nonneg hpos1 hpos2
    have hsquare : (((l : ℤ) - m).toNat.factorial : ℝ) ^ 2 * (((l : ℤ) + m).toNat.factorial : ℝ) ^ 2 =
        ((((l : ℤ) - m).toNat.factorial : ℝ) * (((l : ℤ) + m).toNat.factorial : ℝ)) ^ 2 := by ring
    rw [show (((l : ℤ) - m).toNat.factorial : ℝ) * (((l : ℤ) + m).toNat.factorial : ℝ) *
        (((l : ℤ) + m).toNat.factorial : ℝ) * (((l : ℤ) - m).toNat.factorial : ℝ) =
        (((l : ℤ) - m).toNat.factorial : ℝ) ^ 2 * (((l : ℤ) + m).toNat.factorial : ℝ) ^ 2 by ring]
    rw [hsquare, Real.sqrt_sq_eq_abs, abs_of_nonneg hprod]
  unfold wdPiTerm
  rw [hA, hC, hD, hq, hsin]
  simp only [SphereLib.Wigner.invFacZ_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hroot]
  have hspos : 0 ≤ ((((l : ℤ) + m).toNat : ℕ) : ℤ) := by omega
  rw [SphereLib.Wigner.invFacZ_nonneg hspos, SphereLib.Wigner.invFacZ_nonneg hn]
  rw [SphereLib.Wigner.facZ_nonneg hn, SphereLib.Wigner.facZ_nonneg hp]
  have hf1 : (((l : ℤ) - m).toNat.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : (((l : ℤ) + m).toNat.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  simp only [Int.toNat_natCast]
  <;> ring

theorem main : ∀ (l : ℕ) (m' m : ℤ), |m'| ≤ l → |m| ≤ l →
    SphereLib.Wigner.smallD l m' m Real.pi =
      if m' = -m then (-1 : ℝ) ^ ((l : ℤ) + m').natAbs else 0 := by
  intro l m' m hm' hm
  have hm'cast : |m'| ≤ (l : ℤ) := by exact_mod_cast hm'
  have hmcast : |m| ≤ (l : ℤ) := by exact_mod_cast hm
  have hm'bounds := abs_le.mp hm'cast
  have hmbounds := abs_le.mp hmcast
  by_cases hmatch : m' = -m
  · subst m'
    have hnorm1 : (l : ℤ) + (-m) = (l : ℤ) - m := by ring
    have hnorm2 : (l : ℤ) - (-m) = (l : ℤ) + m := by ring
    have hp : 0 ≤ (l : ℤ) + m := by omega
    have hs0 : ((l : ℤ) + m).toNat < 2 * l + 1 := by
      have hle : (((l : ℤ) + m).toNat : ℕ) ≤ 2 * l := by
        have hc : ((((l : ℤ) + m).toNat : ℕ) : ℤ) = (l : ℤ) + m := Int.toNat_of_nonneg hp
        omega
      omega
    have hsum : (∑ s ∈ Finset.range (2 * l + 1), wdPiTerm l (-m) m s) =
        wdPiTerm l (-m) m ((l : ℤ) + m).toNat := by
      rw [Finset.sum_eq_single ((l : ℤ) + m).toNat]
      · intro s hs hne
        by_cases hAneg : (l : ℤ) + m - (s : ℤ) < 0
        · exact wdPiTerm_zero_A hAneg
        · have hA : 0 ≤ (l : ℤ) + m - (s : ℤ) := by omega
          have hD : 0 ≤ (l : ℤ) - (-m) - (s : ℤ) := by rw [hnorm2]; omega
          have hsc : ((((l : ℤ) + m).toNat : ℕ) : ℤ) = (l : ℤ) + m := Int.toNat_of_nonneg hp
          have hne' : (s : ℤ) ≠ (l : ℤ) + m := by
            intro heq
            have heq' : (s : ℤ) = ((((l : ℤ) + m).toNat : ℕ) : ℤ) := by rw [hsc]; exact heq
            have heq'' : s = ((l : ℤ) + m).toNat := by exact_mod_cast heq'
            exact hne heq''
          have hq : 2 * (l : ℤ) + m - (-m) - 2 * (s : ℤ) ≠ 0 := by
            intro hq
            omega
          exact wdPiTerm_zero_q hA hD hq
      · intro hnot
        simp only [Finset.mem_range] at hnot
        omega
    have hpref : Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) - m) * SphereLib.Wigner.facZ ((l : ℤ) + m) *
        SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ)) *
        wdPiTerm l (-m) m ((l : ℤ) + m).toNat = (-1 : ℝ) ^ ((l : ℤ) - m).natAbs :=
      wdPiMatchedProduct l m hmbounds.1 hmbounds.2
    unfold SphereLib.Wigner.smallD
    have hsum' := hsum
    simp only [wdPiTerm] at hsum'
    rw [hsum']
    simpa only [wdPiTerm, hnorm1, hnorm2, if_true] using hpref
  · have hsum : (∑ s ∈ Finset.range (2 * l + 1), wdPiTerm l m' m s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      by_cases hAneg : (l : ℤ) + m - (s : ℤ) < 0
      · exact wdPiTerm_zero_A hAneg
      · by_cases hDneg : (l : ℤ) - m' - (s : ℤ) < 0
        · exact wdPiTerm_zero_D hDneg
        · apply wdPiTerm_zero_of_neq hmatch
          · omega
          · omega
    unfold SphereLib.Wigner.smallD
    have hsum' := hsum
    simp only [wdPiTerm] at hsum'
    rw [hsum']
    simp [hmatch]

end SphereLib.Wigner.Internal.Pi

namespace SphereLib.Wigner

/-- The convention check: `d^1_{10}(β) = -sin β / √2`. -/
theorem smallD_one_one_zero : ∀ β : ℝ, smallD 1 1 0 β = -Real.sin β / Real.sqrt 2 :=
  Internal.OneOneZero.main

/-- At `β = 0` the small-d matrix is the identity. -/
theorem smallD_zero : ∀ (l : ℕ) (m' m : ℤ), |m'| ≤ l → |m| ≤ l → smallD l m' m 0 = if m' = m then 1 else 0 :=
  Internal.Zero.main

/-- At `β = π`: `d^l_{m'm}(π) = (-1)^(l+m') δ_{m',-m}`. -/
theorem smallD_pi : ∀ (l : ℕ) (m' m : ℤ), |m'| ≤ l → |m| ≤ l → smallD l m' m Real.pi = if m' = -m then (-1 : ℝ) ^ ((l : ℤ) + m').natAbs else 0 :=
  Internal.Pi.main

end SphereLib.Wigner
