import SphereLib.Wigner.ThreeJ

/-!
# Swapping the first two columns of the 3j symbol

`(j₂ j₁ j₃; m₂ m₁ m₃) = (-1)^(j₁+j₂+j₃) (j₁ j₂ j₃; m₁ m₂ m₃)`, by reflecting the Racah sum's index
`k ↦ j₁ + j₂ - j₃ - k`.  The helpers duplicate `Flip.lean`'s (written in parallel) and are kept private.

Proof by Luna (agent job sph3j_1, item W1, 2026-11-30), checked by `lean_judge.py --import SphereLib`.
-/

namespace SphereLib.Wigner

private theorem W1_facZ_zero_of_neg (z : ℤ) (hz : z < 0) :
    SphereLib.Wigner.facZ z = 0 := by
  simp [SphereLib.Wigner.facZ, hz]

private theorem W1_invFacZ_zero_of_neg (z : ℤ) (hz : z < 0) :
    SphereLib.Wigner.invFacZ z = 0 := by
  simp [SphereLib.Wigner.invFacZ, hz]

private theorem W1_triangleCoeff_swap (a b c : ℕ) :
    SphereLib.Wigner.triangleCoeff b a c = SphereLib.Wigner.triangleCoeff a b c := by
  unfold SphereLib.Wigner.triangleCoeff
  have h1 : (b : ℤ) + a - c = (a : ℤ) + b - c := by omega
  have h2 : (b : ℤ) - a + c = -(a : ℤ) + b + c := by omega
  have h3 : -(b : ℤ) + a + c = (a : ℤ) - b + c := by omega
  have h4 : (b : ℤ) + a + c + 1 = (a : ℤ) + b + c + 1 := by omega
  rw [h1, h2, h3, h4]
  ring

private theorem W1_mFactor_swap (a b c : ℕ) (x y z : ℤ) :
    SphereLib.Wigner.mFactor b a c y x z =
      SphereLib.Wigner.mFactor a b c x y z := by
  unfold SphereLib.Wigner.mFactor
  ring

private def W1_racahDenom (a b c : ℕ) (x y : ℤ) (k : ℕ) : ℚ :=
  SphereLib.Wigner.invFacZ k *
    SphereLib.Wigner.invFacZ ((c : ℤ) - b + k + x) *
    SphereLib.Wigner.invFacZ ((c : ℤ) - a + k - y) *
    SphereLib.Wigner.invFacZ ((a : ℤ) + b - c - k) *
    SphereLib.Wigner.invFacZ ((a : ℤ) - k - x) *
    SphereLib.Wigner.invFacZ ((b : ℤ) - k + y)

private def W1_racahTerm (a b c : ℕ) (x y : ℤ) (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * W1_racahDenom a b c x y k

private theorem W1_racahDenom_swap_reflect (a b c : ℕ) (x y : ℤ) (k : ℕ)
    (htri : c ≤ a + b) (hk : k ≤ a + b - c) :
    W1_racahDenom b a c y x k =
      W1_racahDenom a b c x y (a + b - c - k) := by
  let A : ℕ := a + b - c
  have hA : (A : ℤ) = (a : ℤ) + b - c := by
    dsimp [A]
    rw [Nat.cast_sub htri]
    simp
  have hkA : k ≤ A := by dsimp [A]; exact hk
  have hr : ((A - k : ℕ) : ℤ) = (A : ℤ) - k := Nat.cast_sub hkA
  have h1 : (c : ℤ) - a + k + y = (b : ℤ) - (A - k : ℕ) + y := by omega
  have h2 : (c : ℤ) - b + k - x = (a : ℤ) - (A - k : ℕ) - x := by omega
  have h0 : (k : ℤ) = (a : ℤ) + b - c - (A - k : ℕ) := by omega
  have h3 : (b : ℤ) + a - c - k = (A - k : ℕ) := by omega
  have h4 : (b : ℤ) - k - y = (c : ℤ) - a + (A - k : ℕ) - y := by omega
  have h5 : (a : ℤ) - k + x = (c : ℤ) - b + (A - k : ℕ) + x := by omega
  dsimp [W1_racahDenom]
  rw [h1, h2, h3, h4, h5, ← h0]
  ac_rfl

private theorem W1_racahTerm_swap_reflect (a b c : ℕ) (x y : ℤ) (k : ℕ)
    (htri : c ≤ a + b) (hk : k ≤ a + b - c) :
    W1_racahTerm b a c y x k =
      (-1 : ℚ) ^ (a + b - c) * W1_racahTerm a b c x y (a + b - c - k) := by
  let A : ℕ := a + b - c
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
  unfold W1_racahTerm
  rw [W1_racahDenom_swap_reflect a b c x y k htri hk, hp]
  ac_rfl

private theorem W1_racahTerm_zero_above (a b c : ℕ) (x y : ℤ) (k : ℕ)
    (htri : c ≤ a + b) (hk : a + b - c < k) :
    W1_racahTerm a b c x y k = 0 := by
  have hA : ((a + b - c : ℕ) : ℤ) = (a : ℤ) + b - c := by
    rw [Nat.cast_sub htri]
    simp
  have hk' : (a : ℤ) + b - c < k := by
    have h : ((a + b - c : ℕ) : ℤ) < k := by exact_mod_cast hk
    rw [hA] at h
    exact h
  unfold W1_racahTerm W1_racahDenom
  rw [W1_invFacZ_zero_of_neg _ (by omega : (a : ℤ) + b - c - (k : ℤ) < 0)]
  simp

private theorem W1_racahSum_eq_terms (a b c : ℕ) (x y : ℤ) :
    SphereLib.Wigner.racahSum a b c x y =
      ∑ k ∈ Finset.range (a + b + c + 1), W1_racahTerm a b c x y k := by
  rfl

private theorem W1_racahSum_truncate (a b c : ℕ) (x y : ℤ)
    (htri : c ≤ a + b) :
    SphereLib.Wigner.racahSum a b c x y =
      ∑ k ∈ Finset.range (a + b - c + 1), W1_racahTerm a b c x y k := by
  rw [W1_racahSum_eq_terms]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hnot
  have hkA : a + b - c < k := by
    have hn : ¬ k < a + b - c + 1 := by simpa using hnot
    omega
  exact W1_racahTerm_zero_above a b c x y k htri hkA

private theorem W1_racahSum_swap (a b c : ℕ) (x y : ℤ)
    (htri : c ≤ a + b) :
    SphereLib.Wigner.racahSum b a c y x =
      (-1 : ℚ) ^ (a + b - c) * SphereLib.Wigner.racahSum a b c x y := by
  let A : ℕ := a + b - c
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
  have hsum : (∑ k ∈ Finset.range (A + 1), W1_racahTerm b a c y x k) =
      ∑ k ∈ Finset.range (A + 1), (-1 : ℚ) ^ A * W1_racahTerm a b c x y k := by
    apply Finset.sum_bijective φ hbij hst
    intro k hk
    have hkA : k ≤ A := by
      have := Finset.mem_range.mp hk
      dsimp [A] at this ⊢
      omega
    dsimp [φ]
    rw [if_pos hkA]
    simpa [A] using W1_racahTerm_swap_reflect a b c x y k htri hkA
  have hRange : b + a - c + 1 = a + b - c + 1 := by omega
  rw [W1_racahSum_truncate b a c y x (by omega),
      W1_racahSum_truncate a b c x y htri]
  rw [hRange]
  calc
    (∑ k ∈ Finset.range (A + 1), W1_racahTerm b a c y x k) =
        ∑ k ∈ Finset.range (A + 1), (-1 : ℚ) ^ A *
          W1_racahTerm a b c x y k := hsum
    _ = (-1 : ℚ) ^ A *
          ∑ k ∈ Finset.range (A + 1), W1_racahTerm a b c x y k := by rw [Finset.mul_sum]

private theorem W1_sign_natAbs_modEq (x y : ℤ) (hxy : x ≡ y [ZMOD 2]) :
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

private theorem W1_triangleCoeff_zero_of_not_first (a b c : ℕ)
    (h : ¬ c ≤ a + b) : SphereLib.Wigner.triangleCoeff a b c = 0 := by
  have hn : (a : ℤ) + b - c < 0 := by omega
  unfold SphereLib.Wigner.triangleCoeff
  rw [W1_facZ_zero_of_neg _ hn]
  simp

private theorem W1_threeJ_swap_sign (a b c : ℕ) (m : ℤ) (h : c ≤ a + b) :
    (-1 : ℝ) ^ ((b : ℤ) - a - m).natAbs * (-1 : ℝ) ^ (a + b - c) =
      (-1 : ℝ) ^ (a + b + c) * (-1 : ℝ) ^ ((a : ℤ) - b - m).natAbs := by
  have hmod : (b : ℤ) - a - m ≡ (a : ℤ) - b - m [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(a : ℤ) - b, ?_⟩
    ring
  have hnat := W1_sign_natAbs_modEq ((b : ℤ) - a - m) ((a : ℤ) - b - m) hmod
  have hpar : a + b + c = (a + b - c) + 2 * c := by omega
  have hp : (-1 : ℝ) ^ (a + b - c) = (-1 : ℝ) ^ (a + b + c) := by
    rw [hpar, pow_add, pow_mul]
    norm_num
  rw [hnat, hp]
  ring

theorem threeJ_swap12 : ∀ (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ),
    SphereLib.Wigner.threeJ j₂ j₁ j₃ m₂ m₁ m₃ =
      (-1 : ℝ) ^ (j₁ + j₂ + j₃) * SphereLib.Wigner.threeJ j₁ j₂ j₃ m₁ m₂ m₃ := by
  intro j₁ j₂ j₃ m₁ m₂ m₃
  by_cases hm : m₁ + m₂ + m₃ = 0
  · have hm' : m₂ + m₁ + m₃ = 0 := by omega
    by_cases ht : j₃ ≤ j₁ + j₂
    · have hsumR : (SphereLib.Wigner.racahSum j₂ j₁ j₃ m₂ m₁ : ℝ) =
          (-1 : ℝ) ^ (j₁ + j₂ - j₃) *
            (SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ : ℝ) := by
        exact_mod_cast W1_racahSum_swap j₁ j₂ j₃ m₁ m₂ ht
      have hs := W1_threeJ_swap_sign j₁ j₂ j₃ m₃ ht
      simp only [SphereLib.Wigner.threeJ, if_pos hm, if_pos hm']
      rw [W1_triangleCoeff_swap, W1_mFactor_swap, hsumR]
      calc
        _ = (((-1 : ℝ) ^ ((j₂ : ℤ) - j₁ - m₃).natAbs *
              (-1 : ℝ) ^ (j₁ + j₂ - j₃)) *
              (Real.sqrt ((SphereLib.Wigner.triangleCoeff j₁ j₂ j₃ *
                SphereLib.Wigner.mFactor j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) : ℝ) *
                (SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ : ℝ))) := by ring
        _ = (((-1 : ℝ) ^ (j₁ + j₂ + j₃) *
              (-1 : ℝ) ^ ((j₁ : ℤ) - j₂ - m₃).natAbs) *
              (Real.sqrt ((SphereLib.Wigner.triangleCoeff j₁ j₂ j₃ *
                SphereLib.Wigner.mFactor j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) : ℝ) *
                (SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ : ℝ))) := by rw [hs]
        _ = _ := by ring
    · have hcoeff₁ := W1_triangleCoeff_zero_of_not_first j₂ j₁ j₃ (by omega)
      have hcoeff₂ := W1_triangleCoeff_zero_of_not_first j₁ j₂ j₃ (by omega)
      simp [SphereLib.Wigner.threeJ, hm, hm', hcoeff₁, hcoeff₂]
  · have hm' : m₂ + m₁ + m₃ ≠ 0 := by omega
    simp [SphereLib.Wigner.threeJ, hm, hm']

end SphereLib.Wigner
