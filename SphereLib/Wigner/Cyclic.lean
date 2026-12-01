import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.Swap

/-!
# Cyclic symmetry of the 3j symbol

`(j₂ j₃ j₁; m₂ m₃ m₁) = (j₁ j₂ j₃; m₁ m₂ m₃)`.  `triangleCoeff`, `mFactor` and the selection rule are visibly cyclic;
the Racah sum is cyclic up to the sign that the prefactor absorbs.  With `threeJ_swap12` this gives all six column
permutations.

Proof by MiMo at stage 2, after Luna stalled (agent job sph3j_1, item W3, 2026-11-30), checked by
`lean_judge.py --import SphereLib`.
-/

namespace SphereLib.Wigner

-- W3: cyclic invariance of the Wigner 3j symbol.
--
-- Proof idea.  Everything in `threeJ` except the Racah sum is visibly cyclic
-- (`triangleCoeff`, `mFactor`, the selection rule).  The Racah sum itself is cyclic up to
-- a shift of the summation index: with `m₁ + m₂ + m₃ = 0` and
-- `d = j₃ + m₃ - j₁ + m₁`, the six factorial slots of `racahSum j₂ j₃ j₁ m₂ m₃` at index
-- `k + d` are exactly (as a multiset) the six slots of `racahSum j₁ j₂ j₃ m₁ m₂` at index `k`,
-- so the summands agree up to `(-1)^d`.  Reindexing `k ↦ k + d` (or `k ↦ k - d` if `d < 0`)
-- turns one Racah sum into the other times `(-1)^d`; boundary terms vanish because the
-- corresponding `invFacZ` slot is negative.  The phase `(-1)^d` is exactly compensated by
-- the two prefactor signs `(-1)^(j₁-j₂-m₃)`, `(-1)^(j₂-j₃-m₁)`, since
-- `(j₂ - j₃ - m₁) + d = -(j₁ - j₂ - m₃)`.

private def racahTZ (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℤ) : ℚ :=
  (-1 : ℚ) ^ k.natAbs * (SphereLib.Wigner.invFacZ k *
    SphereLib.Wigner.invFacZ ((j₃ : ℤ) - j₂ + k + m₁) *
    SphereLib.Wigner.invFacZ ((j₃ : ℤ) - j₁ + k - m₂) *
    SphereLib.Wigner.invFacZ ((j₁ : ℤ) + j₂ - j₃ - k) *
    SphereLib.Wigner.invFacZ ((j₁ : ℤ) - k - m₁) *
    SphereLib.Wigner.invFacZ ((j₂ : ℤ) - k + m₂))

private theorem racahSum_eq_tz (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) :
    SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ =
      ∑ k ∈ Finset.range (j₁ + j₂ + j₃ + 1), racahTZ j₁ j₂ j₃ m₁ m₂ (k : ℤ) := by
  rfl

private theorem neg_one_pow_natAbs_add {R : Type*} [Monoid R] [HasDistribNeg R] (a b : ℤ) :
    (-1 : R) ^ (a + b).natAbs = (-1 : R) ^ a.natAbs * (-1 : R) ^ b.natAbs := by
  rw [← pow_add]
  refine neg_one_pow_congr ?_
  rw [Nat.even_add]
  simp only [Int.natAbs_even]
  exact Int.even_add

private theorem racahTZ_shift (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ) (h : m₁ + m₂ + m₃ = 0) (k : ℤ) :
    racahTZ j₂ j₃ j₁ m₂ m₃ (k + ((j₃ : ℤ) + m₃ - j₁ + m₁)) =
      (-1 : ℚ) ^ (((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs) * racahTZ j₁ j₂ j₃ m₁ m₂ k := by
  have eB : (j₁ : ℤ) - j₃ + (k + ((j₃ : ℤ) + m₃ - j₁ + m₁)) + m₂ = k := by omega
  have eC : (j₁ : ℤ) - j₂ + (k + ((j₃ : ℤ) + m₃ - j₁ + m₁)) - m₃
      = (j₃ : ℤ) - j₂ + k + m₁ := by omega
  have eD : (j₂ : ℤ) + j₃ - j₁ - (k + ((j₃ : ℤ) + m₃ - j₁ + m₁))
      = (j₂ : ℤ) - k + m₂ := by omega
  have eE : (j₂ : ℤ) - (k + ((j₃ : ℤ) + m₃ - j₁ + m₁)) - m₂
      = (j₁ : ℤ) + j₂ - j₃ - k := by omega
  have eF : (j₃ : ℤ) - (k + ((j₃ : ℤ) + m₃ - j₁ + m₁)) + m₃
      = (j₁ : ℤ) - k - m₁ := by omega
  have eA : k + ((j₃ : ℤ) + m₃ - j₁ + m₁) = (j₃ : ℤ) - j₁ + k - m₂ := by omega
  unfold racahTZ
  rw [neg_one_pow_natAbs_add, eB, eC, eD, eE, eF, eA]
  ac_rfl

private theorem racahTZ_zero_of_neg (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℤ) (hk : k < 0) :
    racahTZ j₁ j₂ j₃ m₁ m₂ k = 0 := by
  unfold racahTZ
  rw [SphereLib.Wigner.invFacZ_neg hk]
  simp

private theorem racahTZ_zero_of_slot2 (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℤ)
    (hk : (j₃ : ℤ) - j₂ + k + m₁ < 0) : racahTZ j₁ j₂ j₃ m₁ m₂ k = 0 := by
  unfold racahTZ
  rw [SphereLib.Wigner.invFacZ_neg hk]
  simp

private theorem racahTZ_zero_of_slot3 (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℤ)
    (hk : (j₃ : ℤ) - j₁ + k - m₂ < 0) : racahTZ j₁ j₂ j₃ m₁ m₂ k = 0 := by
  unfold racahTZ
  rw [SphereLib.Wigner.invFacZ_neg hk]
  simp

private theorem racahTZ_zero_of_slot4 (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) (k : ℤ)
    (hk : (j₁ : ℤ) + j₂ - j₃ - k < 0) : racahTZ j₁ j₂ j₃ m₁ m₂ k = 0 := by
  unfold racahTZ
  rw [SphereLib.Wigner.invFacZ_neg hk]
  simp

private theorem sum_shift_nat {f g : ℕ → ℚ} {D N : ℕ} {ε : ℚ}
    (hshift : ∀ k : ℕ, g (D + k) = ε * f k)
    (hsmall : ∀ k : ℕ, k < D → g k = 0)
    (hgz : ∀ k : ℕ, N ≤ k → g k = 0) :
    ∑ k ∈ Finset.range N, g k = ε * ∑ k ∈ Finset.range N, f k := by
  have h1 : ∑ k ∈ Finset.range (D + N), g k = ε * ∑ k ∈ Finset.range N, f k := by
    rw [Finset.sum_range_add g D N]
    have hs : ∑ k ∈ Finset.range D, g k = 0 :=
      Finset.sum_eq_zero (fun k hk => hsmall k (Finset.mem_range.mp hk))
    have ht : ∑ k ∈ Finset.range N, g (D + k) = ∑ k ∈ Finset.range N, ε * f k :=
      Finset.sum_congr rfl (fun k _ => hshift k)
    rw [hs, ht, zero_add]
    exact (Finset.mul_sum _ _ _).symm
  have h2 : ∑ k ∈ Finset.range (D + N), g k = ∑ k ∈ Finset.range N, g k := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left N D)) ?_
    intro k hk hnot
    have hkN : N ≤ k := by
      have h1 : k < D + N := Finset.mem_range.mp hk
      have h2 : ¬ k < N := by simpa [Finset.mem_range] using hnot
      omega
    exact hgz k hkN
  rw [← h2]
  exact h1

private theorem racahSum_cyclic_of_shift (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ) (h : m₁ + m₂ + m₃ = 0)
    (D : ℕ) (hD : ((D : ℕ) : ℤ) = (j₃ : ℤ) + m₃ - j₁ + m₁) :
    SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ =
      (-1 : ℚ) ^ D * SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ := by
  have hsumF : SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ =
      ∑ k ∈ Finset.range (j₁ + j₂ + j₃ + 1), racahTZ j₁ j₂ j₃ m₁ m₂ (k : ℤ) :=
    racahSum_eq_tz j₁ j₂ j₃ m₁ m₂
  have hsumG : SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ =
      ∑ k ∈ Finset.range (j₁ + j₂ + j₃ + 1), racahTZ j₂ j₃ j₁ m₂ m₃ (k : ℤ) := by
    rw [racahSum_eq_tz j₂ j₃ j₁ m₂ m₃]
    rw [show j₂ + j₃ + j₁ + 1 = j₁ + j₂ + j₃ + 1 by omega]
  have hshift : ∀ k : ℕ, racahTZ j₂ j₃ j₁ m₂ m₃ ((D + k : ℕ) : ℤ) =
      (-1 : ℚ) ^ D * racahTZ j₁ j₂ j₃ m₁ m₂ (k : ℤ) := by
    intro k
    have hcast : ((D + k : ℕ) : ℤ) = (k : ℤ) + ((j₃ : ℤ) + m₃ - j₁ + m₁) := by omega
    rw [hcast, racahTZ_shift j₁ j₂ j₃ m₁ m₂ m₃ h k]
    have hD' : D = ((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs := by
      rw [← hD, Int.natAbs_natCast]
    rw [hD']
  have hsmall : ∀ k : ℕ, k < D → racahTZ j₂ j₃ j₁ m₂ m₃ (k : ℤ) = 0 := by
    intro k hk
    have hslot : (j₁ : ℤ) - j₃ + k + m₂ < 0 := by omega
    exact racahTZ_zero_of_slot2 j₂ j₃ j₁ m₂ m₃ (k : ℤ) hslot
  have hgz : ∀ k : ℕ, j₁ + j₂ + j₃ + 1 ≤ k → racahTZ j₂ j₃ j₁ m₂ m₃ (k : ℤ) = 0 := by
    intro k hk
    have hslot : (j₂ : ℤ) + j₃ - j₁ - k < 0 := by omega
    exact racahTZ_zero_of_slot4 j₂ j₃ j₁ m₂ m₃ (k : ℤ) hslot
  have hkey := sum_shift_nat (f := fun k => racahTZ j₁ j₂ j₃ m₁ m₂ (k : ℤ))
    (g := fun k => racahTZ j₂ j₃ j₁ m₂ m₃ (k : ℤ)) (D := D) (N := j₁ + j₂ + j₃ + 1)
    (ε := (-1 : ℚ) ^ D) hshift hsmall hgz
  rw [hsumG, hsumF]
  exact hkey

private theorem racahSum_cyclic_of_shift_rev (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ) (h : m₁ + m₂ + m₃ = 0)
    (E : ℕ) (hE : ((E : ℕ) : ℤ) = -((j₃ : ℤ) + m₃ - j₁ + m₁)) :
    SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ =
      (-1 : ℚ) ^ E * SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ := by
  have hE' : E = ((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs := by
    have h1 : ((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs = (-((j₃ : ℤ) + m₃ - j₁ + m₁)).natAbs := by
      rw [Int.natAbs_neg]
    rw [h1, ← hE, Int.natAbs_natCast]
  have hsumF : SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ =
      ∑ k ∈ Finset.range (j₁ + j₂ + j₃ + 1), racahTZ j₁ j₂ j₃ m₁ m₂ (k : ℤ) :=
    racahSum_eq_tz j₁ j₂ j₃ m₁ m₂
  have hsumG : SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ =
      ∑ k ∈ Finset.range (j₁ + j₂ + j₃ + 1), racahTZ j₂ j₃ j₁ m₂ m₃ (k : ℤ) := by
    rw [racahSum_eq_tz j₂ j₃ j₁ m₂ m₃]
    rw [show j₂ + j₃ + j₁ + 1 = j₁ + j₂ + j₃ + 1 by omega]
  have hε : (-1 : ℚ) ^ E * (-1 : ℚ) ^ E = 1 := by
    rw [← pow_add, show E + E = 2 * E by omega, pow_mul,
      show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow]
  have hshift : ∀ k : ℕ, racahTZ j₁ j₂ j₃ m₁ m₂ ((E + k : ℕ) : ℤ) =
      (-1 : ℚ) ^ E * racahTZ j₂ j₃ j₁ m₂ m₃ (k : ℤ) := by
    intro k
    have hcast : ((E + k : ℕ) : ℤ) = (k : ℤ) - ((j₃ : ℤ) + m₃ - j₁ + m₁) := by omega
    have hsh := racahTZ_shift j₁ j₂ j₃ m₁ m₂ m₃ h ((k : ℤ) - ((j₃ : ℤ) + m₃ - j₁ + m₁))
    rw [show ((k : ℤ) - ((j₃ : ℤ) + m₃ - j₁ + m₁)) + ((j₃ : ℤ) + m₃ - j₁ + m₁) = (k : ℤ)
        by omega] at hsh
    rw [← hE'] at hsh
    rw [← hcast] at hsh
    rw [hsh, ← mul_assoc, hε, one_mul]
  have hsmall : ∀ k : ℕ, k < E → racahTZ j₁ j₂ j₃ m₁ m₂ (k : ℤ) = 0 := by
    intro k hk
    have hslot : (j₃ : ℤ) - j₁ + k - m₂ < 0 := by omega
    exact racahTZ_zero_of_slot3 j₁ j₂ j₃ m₁ m₂ (k : ℤ) hslot
  have hfz : ∀ k : ℕ, j₁ + j₂ + j₃ + 1 ≤ k → racahTZ j₁ j₂ j₃ m₁ m₂ (k : ℤ) = 0 := by
    intro k hk
    have hslot : (j₁ : ℤ) + j₂ - j₃ - k < 0 := by omega
    exact racahTZ_zero_of_slot4 j₁ j₂ j₃ m₁ m₂ (k : ℤ) hslot
  have hkey := sum_shift_nat (f := fun k => racahTZ j₂ j₃ j₁ m₂ m₃ (k : ℤ))
    (g := fun k => racahTZ j₁ j₂ j₃ m₁ m₂ (k : ℤ)) (D := E) (N := j₁ + j₂ + j₃ + 1)
    (ε := (-1 : ℚ) ^ E) hshift hsmall hfz
  have hmain : SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ =
      (-1 : ℚ) ^ E * SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ := by
    rw [hsumF, hsumG]
    exact hkey
  calc
    SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃
        = 1 * SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ := by rw [one_mul]
    _ = ((-1 : ℚ) ^ E * (-1 : ℚ) ^ E) * SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ := by rw [hε]
    _ = (-1 : ℚ) ^ E * ((-1 : ℚ) ^ E * SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃) := by ac_rfl
    _ = (-1 : ℚ) ^ E * SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ := by rw [← hmain]

private theorem racahSum_cyclic (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ) (h : m₁ + m₂ + m₃ = 0) :
    SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ =
      (-1 : ℚ) ^ (((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs) *
        SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ := by
  by_cases hdn : 0 ≤ ((j₃ : ℤ) + m₃ - j₁ + m₁)
  · have h1 := racahSum_cyclic_of_shift j₁ j₂ j₃ m₁ m₂ m₃ h
      (((j₃ : ℤ) + m₃ - j₁ + m₁).toNat) (Int.toNat_of_nonneg hdn)
    have hD : ((j₃ : ℤ) + m₃ - j₁ + m₁).toNat = ((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs := by
      have h1 : (((j₃ : ℤ) + m₃ - j₁ + m₁).toNat : ℤ) = (((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs : ℤ) := by
        rw [Int.toNat_of_nonneg hdn, Int.natAbs_of_nonneg hdn]
      exact_mod_cast h1
    rw [hD] at h1
    exact h1
  · have hdn' : (j₃ : ℤ) + m₃ - j₁ + m₁ < 0 := by omega
    have h1 := racahSum_cyclic_of_shift_rev j₁ j₂ j₃ m₁ m₂ m₃ h
      ((-((j₃ : ℤ) + m₃ - j₁ + m₁)).toNat)
      (Int.toNat_of_nonneg (by omega : 0 ≤ -((j₃ : ℤ) + m₃ - j₁ + m₁)))
    have hE : ((-((j₃ : ℤ) + m₃ - j₁ + m₁)).toNat) = ((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs := by
      have h1 : ((-((j₃ : ℤ) + m₃ - j₁ + m₁)).toNat : ℤ)
          = (((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ -((j₃ : ℤ) + m₃ - j₁ + m₁)),
          Int.ofNat_natAbs_of_nonpos (le_of_lt hdn')]
      exact_mod_cast h1
    rw [hE] at h1
    exact h1

private theorem triangleCoeff_cyclic (a b c : ℤ) :
    SphereLib.Wigner.triangleCoeff b c a = SphereLib.Wigner.triangleCoeff a b c := by
  unfold SphereLib.Wigner.triangleCoeff
  ring_nf

private theorem mFactor_cyclic (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    SphereLib.Wigner.mFactor j₂ j₃ j₁ m₂ m₃ m₁ =
      SphereLib.Wigner.mFactor j₁ j₂ j₃ m₁ m₂ m₃ := by
  unfold SphereLib.Wigner.mFactor
  ring

theorem threeJ_cyclic_of_racah_identity
    (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ)
    (hsum : m₁ + m₂ + m₃ = 0)
    (hracah :
      (-1 : ℝ) ^ (((j₂ : ℤ) - j₃ - m₁).natAbs) *
          (SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ : ℝ) =
        (-1 : ℝ) ^ (((j₁ : ℤ) - j₂ - m₃).natAbs) *
          (SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ : ℝ)) :
    SphereLib.Wigner.threeJ j₂ j₃ j₁ m₂ m₃ m₁ =
      SphereLib.Wigner.threeJ j₁ j₂ j₃ m₁ m₂ m₃ := by
  have hsumL : m₂ + m₃ + m₁ = 0 := by omega
  unfold SphereLib.Wigner.threeJ
  simp [hsumL, hsum]
  rw [triangleCoeff_cyclic, mFactor_cyclic]
  let r : ℝ := Real.sqrt
    (((SphereLib.Wigner.triangleCoeff j₁ j₂ j₃ : ℚ) : ℝ) *
      ((SphereLib.Wigner.mFactor j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) : ℝ))
  calc
    (-1 : ℝ) ^ (((j₂ : ℤ) - j₃ - m₁).natAbs) *
          Real.sqrt (((SphereLib.Wigner.triangleCoeff j₁ j₂ j₃ : ℚ) : ℝ) *
            ((SphereLib.Wigner.mFactor j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) : ℝ)) *
          (SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ : ℝ) =
        r * ((-1 : ℝ) ^ (((j₂ : ℤ) - j₃ - m₁).natAbs) *
          (SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ : ℝ)) := by
            dsimp [r]
            ring
    _ = r * ((-1 : ℝ) ^ (((j₁ : ℤ) - j₂ - m₃).natAbs) *
          (SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ : ℝ)) :=
      congrArg (fun x : ℝ => r * x) hracah
    _ = (-1 : ℝ) ^ (((j₁ : ℤ) - j₂ - m₃).natAbs) *
          Real.sqrt (((SphereLib.Wigner.triangleCoeff j₁ j₂ j₃ : ℚ) : ℝ) *
            ((SphereLib.Wigner.mFactor j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) : ℝ)) *
          (SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ : ℝ) := by
            dsimp [r]
            ring

theorem threeJ_cyclic :
    ∀ (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ),
      SphereLib.Wigner.threeJ j₂ j₃ j₁ m₂ m₃ m₁ =
        SphereLib.Wigner.threeJ j₁ j₂ j₃ m₁ m₂ m₃ := by
  intro j₁ j₂ j₃ m₁ m₂ m₃
  by_cases hsum : m₁ + m₂ + m₃ = 0
  · apply threeJ_cyclic_of_racah_identity j₁ j₂ j₃ m₁ m₂ m₃ hsum
    have hq := racahSum_cyclic j₁ j₂ j₃ m₁ m₂ m₃ hsum
    have hqR : (SphereLib.Wigner.racahSum j₂ j₃ j₁ m₂ m₃ : ℝ)
        = (-1 : ℝ) ^ (((j₃ : ℤ) + m₃ - j₁ + m₁).natAbs) *
          (SphereLib.Wigner.racahSum j₁ j₂ j₃ m₁ m₂ : ℝ) := by
      exact_mod_cast hq
    rw [hqR]
    have hexp : (j₂ : ℤ) - j₃ - m₁ + ((j₃ : ℤ) + m₃ - j₁ + m₁)
        = -((j₁ : ℤ) - j₂ - m₃) := by omega
    conv_lhs => rw [← mul_assoc]
    rw [← neg_one_pow_natAbs_add, hexp, Int.natAbs_neg]
  · have hsumL : m₂ + m₃ + m₁ ≠ 0 := by omega
    unfold SphereLib.Wigner.threeJ
    simp [hsumL, hsum]

end SphereLib.Wigner
