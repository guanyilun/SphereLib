import SphereLib.Wigner.ThreeJ

/-!
# Flipping the signs of all `m`

`(j₁ j₂ j₃; -m₁ -m₂ -m₃) = (-1)^(j₁+j₂+j₃) (j₁ j₂ j₃; m₁ m₂ m₃)`.  The flipped Racah sum equals the original with the
index reflected, `k ↦ j₁ + j₂ - j₃ - k`; `mFactor` and `triangleCoeff` are unchanged, and the sign prefactors combine.

Proof by Luna (agent job sph3j_1, item W2, 2026-11-30), checked by `lean_judge.py --import SphereLib`.
-/

namespace SphereLib.Wigner

theorem mFactor_neg (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    SphereLib.Wigner.mFactor j₁ j₂ j₃ (-m₁) (-m₂) (-m₃) =
      SphereLib.Wigner.mFactor j₁ j₂ j₃ m₁ m₂ m₃ := by
  have h1 : (j₁ : ℤ) - -m₁ = (j₁ : ℤ) + m₁ := by omega
  have h2 : (j₂ : ℤ) - -m₂ = (j₂ : ℤ) + m₂ := by omega
  have h3 : (j₃ : ℤ) - -m₃ = (j₃ : ℤ) + m₃ := by omega
  simp only [SphereLib.Wigner.mFactor, h1, h2, h3]
  ac_rfl

def racahDenom (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℕ) : ℚ :=
  SphereLib.Wigner.invFacZ k *
    SphereLib.Wigner.invFacZ ((j₃ : ℤ) - j₂ + k + m₁) *
    SphereLib.Wigner.invFacZ ((j₃ : ℤ) - j₁ + k - m₂) *
    SphereLib.Wigner.invFacZ ((j₁ : ℤ) + j₂ - j₃ - k) *
    SphereLib.Wigner.invFacZ ((j₁ : ℤ) - k - m₁) *
    SphereLib.Wigner.invFacZ ((j₂ : ℤ) - k + m₂)

def racahTerm (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * racahDenom j₁ j₂ j₃ m₁ m₂ k

theorem racahDenom_flip_reflect (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℕ)
    (htri : j₃ ≤ j₁ + j₂) (hk : k ≤ j₁ + j₂ - j₃) :
    racahDenom j₁ j₂ j₃ (-m₁) (-m₂) k =
      racahDenom j₁ j₂ j₃ m₁ m₂ (j₁ + j₂ - j₃ - k) := by
  let A : ℕ := j₁ + j₂ - j₃
  have hA : (A : ℤ) = (j₁ : ℤ) + j₂ - j₃ := by
    dsimp [A]
    rw [Nat.cast_sub htri]
    simp
  have hkA : k ≤ A := by dsimp [A]; exact hk
  have hr : ((A - k : ℕ) : ℤ) = (A : ℤ) - k := Nat.cast_sub hkA
  have h0 : (k : ℤ) = (j₁ : ℤ) + j₂ - j₃ - (A - k : ℕ) := by omega
  have h1 : (j₃ : ℤ) - j₂ + k + (-m₁) = (j₁ : ℤ) - (A - k : ℕ) - m₁ := by omega
  have h2 : (j₃ : ℤ) - j₁ + k - -m₂ = (j₂ : ℤ) - (A - k : ℕ) + m₂ := by omega
  have h3 : (j₁ : ℤ) + j₂ - j₃ - k = (A - k : ℕ) := by omega
  have h4 : (j₁ : ℤ) - k - -m₁ = (j₃ : ℤ) - j₂ + (A - k : ℕ) + m₁ := by omega
  have h5 : (j₂ : ℤ) - k + -m₂ = (j₃ : ℤ) - j₁ + (A - k : ℕ) - m₂ := by omega
  dsimp [racahDenom]
  rw [h1, h2, h3, h4, h5, ← h0]
  ac_rfl

theorem racahTerm_flip_reflect (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℕ)
    (htri : j₃ ≤ j₁ + j₂) (hk : k ≤ j₁ + j₂ - j₃) :
    racahTerm j₁ j₂ j₃ (-m₁) (-m₂) k =
      (-1 : ℚ) ^ (j₁ + j₂ - j₃) *
        racahTerm j₁ j₂ j₃ m₁ m₂ (j₁ + j₂ - j₃ - k) := by
  let A : ℕ := j₁ + j₂ - j₃
  have hp : (-1 : ℚ) ^ k = (-1 : ℚ) ^ A * (-1 : ℚ) ^ (A - k) := by
    have hs : (-1 : ℚ) ^ (A - k) * (-1 : ℚ) ^ (A - k) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℚ) ^ k = (-1 : ℚ) ^ k * 1 := by simp
      _ = (-1 : ℚ) ^ k * ((-1 : ℚ) ^ (A - k) * (-1 : ℚ) ^ (A - k)) := by rw [hs]
      _ = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ (A - k)) * (-1 : ℚ) ^ (A - k) := by ac_rfl
      _ = (-1 : ℚ) ^ (k + (A - k)) * (-1 : ℚ) ^ (A - k) := by rw [← pow_add]
      _ = (-1 : ℚ) ^ A * (-1 : ℚ) ^ (A - k) := by rw [Nat.add_sub_of_le hk]
  rw [show j₁ + j₂ - j₃ = A by rfl] at *
  unfold racahTerm
  rw [racahDenom_flip_reflect j₁ j₂ j₃ m₁ m₂ k htri hk, hp]
  ac_rfl

theorem racahTerm_zero_above (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℕ)
    (htri : j₃ ≤ j₁ + j₂) (hk : j₁ + j₂ - j₃ < k) :
    racahTerm j₁ j₂ j₃ m₁ m₂ k = 0 := by
  have hA : ((j₁ + j₂ - j₃ : ℕ) : ℤ) = (j₁ : ℤ) + j₂ - j₃ := by
    rw [Nat.cast_sub htri]
    simp
  have hk' : (j₁ : ℤ) + j₂ - j₃ < k := by
    have h : ((j₁ + j₂ - j₃ : ℕ) : ℤ) < k := by exact_mod_cast hk
    rw [hA] at h
    exact h
  unfold racahTerm racahDenom
  simp [SphereLib.Wigner.invFacZ, sub_neg_eq_add, hk']

theorem racahSum_eq_terms (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) :
    SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ =
      ∑ k ∈ Finset.range (j₁ + j₂ + j₃ + 1), racahTerm j₁ j₂ j₃ m₁ m₂ k := by
  rfl

theorem racahSum_truncate (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ)
    (htri : j₃ ≤ j₁ + j₂) :
    SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ =
      ∑ k ∈ Finset.range (j₁ + j₂ - j₃ + 1), racahTerm j₁ j₂ j₃ m₁ m₂ k := by
  rw [racahSum_eq_terms]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hnot
  have hkA : j₁ + j₂ - j₃ < k := by
    have hn : ¬ k < j₁ + j₂ - j₃ + 1 := by simpa using hnot
    omega
  exact racahTerm_zero_above j₁ j₂ j₃ m₁ m₂ k htri hkA

theorem racahSum_flip (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ)
    (htri : j₃ ≤ j₁ + j₂) :
    SphereLib.Wigner.racahSum j₁ j₂ j₃ (-m₁) (-m₂) =
      (-1 : ℚ) ^ (j₁ + j₂ - j₃) * SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ := by
  let A : ℕ := j₁ + j₂ - j₃
  let φ : ℕ → ℕ := fun k => if k ≤ A then A - k else k
  have hφ : Function.Involutive φ := by
    intro k
    dsimp [φ]
    by_cases hk : k ≤ A
    · simp [hk, Nat.sub_sub_self hk]
    · simp [hk]
  have hbij : Function.Bijective φ := hφ.bijective
  have hst : ∀ k, k ∈ Finset.range (A + 1) ↔ φ k ∈ Finset.range (A + 1) := by
    intro k
    simp only [Finset.mem_range]
    dsimp [φ]
    split_ifs <;> omega
  have hsum : (∑ k ∈ Finset.range (A + 1), racahTerm j₁ j₂ j₃ (-m₁) (-m₂) k) =
      ∑ k ∈ Finset.range (A + 1), (-1 : ℚ) ^ A *
        racahTerm j₁ j₂ j₃ m₁ m₂ k := by
    apply Finset.sum_bijective φ hbij hst
    intro k hk
    have hkA : k ≤ A := by
      have := Finset.mem_range.mp hk
      dsimp [A] at this ⊢
      omega
    dsimp [φ]
    rw [if_pos hkA]
    simpa [A] using racahTerm_flip_reflect j₁ j₂ j₃ m₁ m₂ k htri hkA
  rw [racahSum_truncate j₁ j₂ j₃ (-m₁) (-m₂) htri,
      racahSum_truncate j₁ j₂ j₃ m₁ m₂ htri]
  calc
    (∑ k ∈ Finset.range (A + 1), racahTerm j₁ j₂ j₃ (-m₁) (-m₂) k) =
        ∑ k ∈ Finset.range (A + 1), (-1 : ℚ) ^ A *
          racahTerm j₁ j₂ j₃ m₁ m₂ k := hsum
    _ = (-1 : ℚ) ^ A *
          ∑ k ∈ Finset.range (A + 1), racahTerm j₁ j₂ j₃ m₁ m₂ k := by rw [Finset.mul_sum]

theorem sign_natAbs_modEq (x y : ℤ) (hxy : x ≡ y [ZMOD 2]) :
    (-1 : ℝ) ^ x.natAbs = (-1 : ℝ) ^ y.natAbs := by
  have hx : (x.natAbs : ℤ) = |x| := by simp
  have hy : (y.natAbs : ℤ) = |y| := by simp
  have habs : (x.natAbs : ℤ) ≡ (y.natAbs : ℤ) [ZMOD 2] := by
    rw [hx, hy]
    exact Int.abs_modEq_two.trans (hxy.trans Int.abs_modEq_two.symm)
  have hmodz : (x.natAbs : ℤ) % 2 = (y.natAbs : ℤ) % 2 := habs.eq
  have hmod : x.natAbs % 2 = y.natAbs % 2 := by exact_mod_cast hmodz
  have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [pow_eq_pow_mod (m := x.natAbs) (n := 2) hsq,
      pow_eq_pow_mod (m := y.natAbs) (n := 2) hsq, hmod]

theorem triangleCoeff_zero_of_not_first (j₁ j₂ j₃ : ℕ)
    (h : ¬ j₃ ≤ j₁ + j₂) : SphereLib.Wigner.triangleCoeff j₁ j₂ j₃ = 0 := by
  have hn : (j₁ : ℤ) + j₂ - j₃ < 0 := by omega
  unfold SphereLib.Wigner.triangleCoeff
  simp [SphereLib.Wigner.facZ, hn]

theorem threeJ_neg_m : ∀ (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ),
    SphereLib.Wigner.threeJ j₁ j₂ j₃ (-m₁) (-m₂) (-m₃) =
      (-1 : ℝ) ^ (j₁ + j₂ + j₃) * SphereLib.Wigner.threeJ j₁ j₂ j₃ m₁ m₂ m₃ := by
  intro j₁ j₂ j₃ m₁ m₂ m₃
  by_cases hm : m₁ + m₂ + m₃ = 0
  · by_cases ht : j₃ ≤ j₁ + j₂
    · have hmflip : -m₁ + -m₂ + -m₃ = 0 := by omega
      have hmod : (j₁ : ℤ) - j₂ + m₃ ≡ (j₁ : ℤ) - j₂ - m₃ [ZMOD 2] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-m₃, ?_⟩
        ring
      have hpref : (-1 : ℝ) ^ ((j₁ : ℤ) - j₂ - -m₃).natAbs =
          (-1 : ℝ) ^ ((j₁ : ℤ) - j₂ - m₃).natAbs := by
        simpa [sub_neg_eq_add] using
          sign_natAbs_modEq ((j₁ : ℤ) - j₂ + m₃) ((j₁ : ℤ) - j₂ - m₃) hmod
      have hsumR : (SphereLib.Wigner.racahSum j₁ j₂ j₃ (-m₁) (-m₂) : ℝ) =
          (-1 : ℝ) ^ (j₁ + j₂ - j₃) *
            (SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ : ℝ) := by
        exact_mod_cast racahSum_flip j₁ j₂ j₃ m₁ m₂ ht
      have hpA : (-1 : ℝ) ^ (j₁ + j₂ - j₃) =
          (-1 : ℝ) ^ (j₁ + j₂ + j₃) := by
        have hn : j₁ + j₂ + j₃ = (j₁ + j₂ - j₃) + 2 * j₃ := by omega
        rw [hn, pow_add, pow_mul]
        norm_num
      simp only [SphereLib.Wigner.threeJ, if_pos hm, if_pos hmflip]
      rw [mFactor_neg, hpref, hsumR, hpA]
      ring
    · have hcoeff := triangleCoeff_zero_of_not_first j₁ j₂ j₃ ht
      have hmflip : -m₁ + -m₂ + -m₃ = 0 := by omega
      simp [SphereLib.Wigner.threeJ, hm, hmflip, hcoeff]
  · have hmflip : -m₁ + -m₂ + -m₃ ≠ 0 := by omega
    simp [SphereLib.Wigner.threeJ, hm, hmflip]

end SphereLib.Wigner
