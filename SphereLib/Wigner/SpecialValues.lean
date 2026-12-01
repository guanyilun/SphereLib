import SphereLib.Wigner.ThreeJ

/-!
# Basic facts about the 3j factorial helpers, and the special value `(j j 0; m -m 0)`

`(j j 0; m -m 0) = (-1)^(j-m) / √(2j+1)` for `|m| ≤ j`: with `j₃ = 0` the Racah sum has the single term
`k = j - m`.  Along the way: values of `facZ` and `invFacZ`, the triangle coefficient `Δ(j j 0) = 1/(2j+1)` and the
`m`-factor `((j-m)!(j+m)!)²`.

Proof by Luna (agent job sph3j_1, item W4, 2026-11-30), checked by `lean_judge.py --import SphereLib`.
-/

namespace SphereLib.Wigner

lemma facZ_zero : SphereLib.Wigner.facZ 0 = 1 := by
  simp [SphereLib.Wigner.facZ]

lemma invFacZ_zero : SphereLib.Wigner.invFacZ 0 = 1 := by
  simp [SphereLib.Wigner.invFacZ]

lemma invFacZ_neg {z : ℤ} (hz : z < 0) : SphereLib.Wigner.invFacZ z = 0 := by
  simp [SphereLib.Wigner.invFacZ, hz]

lemma facZ_nonneg {z : ℤ} (hz : 0 ≤ z) :
    SphereLib.Wigner.facZ z = (z.toNat.factorial : ℚ) := by
  simp [SphereLib.Wigner.facZ, not_lt_of_ge hz]

lemma invFacZ_nonneg {z : ℤ} (hz : 0 ≤ z) :
    SphereLib.Wigner.invFacZ z = 1 / (z.toNat.factorial : ℚ) := by
  simp [SphereLib.Wigner.invFacZ, not_lt_of_ge hz]

lemma facZ_nat (n : ℕ) :
    SphereLib.Wigner.facZ (n : ℤ) = (n.factorial : ℚ) := by
  rw [facZ_nonneg (by omega)]
  simp

lemma facZ_pos {z : ℤ} (hz : 0 ≤ z) : 0 < SphereLib.Wigner.facZ z := by
  rw [facZ_nonneg hz]
  positivity

lemma triangleCoeff_jj0 (j : ℕ) :
    SphereLib.Wigner.triangleCoeff j j 0 = 1 / ((2 * j + 1 : ℕ) : ℚ) := by
  have hnum : (j : ℤ) + (j : ℤ) - 0 = ((2 * j : ℕ) : ℤ) := by
    simp only [sub_zero]
    exact_mod_cast (show j + j = 2 * j by omega)
  have hden : (j : ℤ) + (j : ℤ) + 0 + 1 = ((2 * j + 1 : ℕ) : ℤ) := by
    exact_mod_cast (show j + j + 0 + 1 = 2 * j + 1 by omega)
  have hzero₁ : (j : ℤ) - (j : ℤ) + 0 = 0 := by omega
  have hzero₂ : -(j : ℤ) + (j : ℤ) + 0 = 0 := by omega
  unfold SphereLib.Wigner.triangleCoeff
  rw [hnum, hzero₁, hzero₂, hden]
  rw [facZ_nat, facZ_nat]
  simp only [facZ_zero]
  have hfac : (2 * j + 1).factorial = (2 * j + 1) * (2 * j).factorial := by
    rw [Nat.factorial_succ]
  rw [hfac]
  push_cast
  field_simp

lemma mFactor_jj0 (j : ℕ) (m : ℤ) :
    SphereLib.Wigner.mFactor j j 0 m (-m) 0 =
      (SphereLib.Wigner.facZ ((j : ℤ) + m) * SphereLib.Wigner.facZ ((j : ℤ) - m)) ^ 2 := by
  unfold SphereLib.Wigner.mFactor
  have h₁ : (j : ℤ) + -m = (j : ℤ) - m := by ring
  have h₂ : (j : ℤ) - -m = (j : ℤ) + m := by ring
  simp only [h₁, h₂, Nat.cast_zero, zero_add, sub_zero, facZ_zero]
  ring

lemma racahSum_jj0 (j : ℕ) (m : ℤ) (hbound : |m| ≤ (j : ℤ)) :
    SphereLib.Wigner.racahSum j j 0 m (-m) =
      (-1 : ℚ) ^ ((j : ℤ) - m).toNat *
        (SphereLib.Wigner.invFacZ ((j : ℤ) - m) *
          SphereLib.Wigner.invFacZ ((j : ℤ) + m)) := by
  let y : ℤ := (j : ℤ) - m
  let x : ℤ := (j : ℤ) + m
  let n : ℕ := y.toNat
  have hm : -(j : ℤ) ≤ m ∧ m ≤ (j : ℤ) := abs_le.mp hbound
  have hy : 0 ≤ y := by dsimp [y]; omega
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hn : (n : ℤ) = y := by
    dsimp [n]
    exact Int.toNat_of_nonneg hy
  have hnle : n ≤ 2 * j := by
    have ht : (n : ℤ) ≤ 2 * (j : ℤ) := by rw [hn]; dsimp [y]; omega
    exact_mod_cast ht
  have hmem : n ∈ Finset.range (j + j + 1) := by
    simp only [Finset.mem_range]
    omega
  unfold SphereLib.Wigner.racahSum
  rw [Finset.sum_eq_single n]
  · simp only [Nat.cast_zero, zero_sub, sub_zero, neg_neg]
    have h₁ : -(j : ℤ) + (n : ℤ) + m = 0 := by rw [hn]; dsimp [y]; omega
    have h₁' : -(j : ℤ) + (n : ℤ) - -m = 0 := by rw [hn]; dsimp [y]; omega
    have h₂ : (j : ℤ) + (j : ℤ) - (n : ℤ) = x := by rw [hn]; dsimp [x, y]; omega
    have h₃ : (j : ℤ) - (n : ℤ) - m = 0 := by rw [hn]; dsimp [y]; omega
    have h₃' : (j : ℤ) - (n : ℤ) + -m = 0 := by rw [hn]; dsimp [y]; omega
    rw [h₁, h₁', h₂, h₃, h₃']
    simp only [invFacZ_zero, mul_one]
    rw [hn]
  · intro k hk hkn
    have hkn' : (k : ℤ) ≠ y := by
      have hcast : (k : ℤ) ≠ (n : ℤ) := by exact_mod_cast hkn
      simpa only [← hn] using hcast
    have hcases : (k : ℤ) < y ∨ y < (k : ℤ) := by omega
    rcases hcases with hlt | hgt
    · have hbad : -(j : ℤ) + (k : ℤ) + m < 0 := by dsimp [y] at hlt ⊢; omega
      simp only [Nat.cast_zero, zero_sub]
      rw [invFacZ_neg hbad]
      simp
    · have hbad : (j : ℤ) - (k : ℤ) + -m < 0 := by dsimp [y] at hgt ⊢; omega
      simp only [Nat.cast_zero, zero_sub]
      rw [invFacZ_neg hbad]
      simp
  · intro hnot
    exact False.elim (hnot hmem)

 theorem main : ∀ (j : ℕ) (m : ℤ), |m| ≤ j →
    SphereLib.Wigner.threeJ j j 0 m (-m) 0 =
      (-1 : ℝ) ^ ((j : ℤ) - m).natAbs / Real.sqrt (2 * j + 1) := by
  intro j m hbound
  let y : ℤ := (j : ℤ) - m
  let x : ℤ := (j : ℤ) + m
  let A : ℚ := SphereLib.Wigner.facZ y * SphereLib.Wigner.facZ x
  have hm : -(j : ℤ) ≤ m ∧ m ≤ (j : ℤ) := abs_le.mp hbound
  have hy : 0 ≤ y := by dsimp [y]; omega
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hApos : 0 < A := by
    dsimp [A]
    exact mul_pos (facZ_pos hy) (facZ_pos hx)
  have hAposR : 0 < (A : ℝ) := by exact_mod_cast hApos
  have htri : SphereLib.Wigner.triangleCoeff j j 0 = 1 / ((2 * j + 1 : ℕ) : ℚ) :=
    triangleCoeff_jj0 j
  have hmf : SphereLib.Wigner.mFactor j j 0 m (-m) 0 = A ^ 2 := by
    rw [mFactor_jj0]
    dsimp [A, y, x]
    ring
  have hsum : SphereLib.Wigner.racahSum j j 0 m (-m) =
      (-1 : ℚ) ^ y.toNat *
        (SphereLib.Wigner.invFacZ y * SphereLib.Wigner.invFacZ x) := by
    simpa [y, x] using racahSum_jj0 j m hbound
  have hInv : SphereLib.Wigner.invFacZ y * SphereLib.Wigner.invFacZ x = A⁻¹ := by
    dsimp [A]
    rw [invFacZ_nonneg hy, invFacZ_nonneg hx,
      facZ_nonneg hy, facZ_nonneg hx]
    field_simp <;> ring
  have hsumQ : SphereLib.Wigner.racahSum j j 0 m (-m) = (-1 : ℚ) ^ y.toNat / A := by
    rw [hsum, hInv]
    ring
  have hsumR : (SphereLib.Wigner.racahSum j j 0 m (-m) : ℝ) =
      (-1 : ℝ) ^ y.toNat / (A : ℝ) := by
    exact_mod_cast hsumQ
  have hmfRad : SphereLib.Wigner.triangleCoeff j j 0 *
        SphereLib.Wigner.mFactor j j 0 m (-m) 0 =
      A ^ 2 / ((2 * j + 1 : ℕ) : ℚ) := by
    rw [htri, hmf]
    ring
  have hradR : ((SphereLib.Wigner.triangleCoeff j j 0 *
        SphereLib.Wigner.mFactor j j 0 m (-m) 0 : ℚ) : ℝ) =
      (A : ℝ) ^ 2 / ((2 * j + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmfRad
  have hNpos : 0 < ((2 * j + 1 : ℕ) : ℝ) := by positivity
  have hsqrt : Real.sqrt ((SphereLib.Wigner.triangleCoeff j j 0 *
        SphereLib.Wigner.mFactor j j 0 m (-m) 0 : ℚ) : ℝ) =
      (A : ℝ) / Real.sqrt ((2 * j + 1 : ℕ) : ℝ) := by
    rw [hradR, Real.sqrt_div' _ hNpos.le, Real.sqrt_sq_eq_abs, abs_of_pos hAposR]
  have hnatAbs : ((j : ℤ) - m).natAbs = y.toNat := by
    have hz : 0 ≤ (j : ℤ) - m := by dsimp [y] at hy; exact hy
    have hcast₁ : (((j : ℤ) - m).natAbs : ℤ) = (j : ℤ) - m :=
      Int.natAbs_of_nonneg hz
    have hcast₂ : (((j : ℤ) - m).toNat : ℤ) = (j : ℤ) - m :=
      Int.toNat_of_nonneg hz
    exact Int.ofNat.inj (hcast₁.trans hcast₂.symm)
  have hzero : m + -m + 0 = 0 := by ring
  unfold SphereLib.Wigner.threeJ
  rw [if_pos hzero]
  simp only [Nat.cast_zero, sub_self, sub_zero, Int.natAbs_zero, pow_zero, one_mul]
  rw [hsqrt, hsumR, hnatAbs]
  have hsqrtN : Real.sqrt ((2 * j + 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 hNpos).ne'
  field_simp [ne_of_gt hAposR, hsqrtN]
  congr 1
  push_cast
  ring

end SphereLib.Wigner
