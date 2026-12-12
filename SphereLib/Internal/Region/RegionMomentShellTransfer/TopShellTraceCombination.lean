import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_assemble of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_top -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceCombination

-- SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_assemble
-- Assembly leaf: six facts (COUPLE, sign, absolute, top-two, beyond, radial) imply
-- the shell-decoupling bound |kap| ≤ C * P * (L+1) * 2^j / 2^k for j+2 ≤ k.
-- Constant: C = max (max C1 (2*C2)) (4*C3), with C1 the COUPLE constant,
-- C2 the radial constant, C3 the absolute constant.

theorem st_asm_scale {a b : ℝ} (h : a ≤ b) (P : ℝ) (L j k : ℕ) (hP : 0 ≤ P) :
    a * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j / (2 : ℝ) ^ k
      ≤ b * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j / (2 : ℝ) ^ k := by
  have hpos : 0 ≤ P * ((L : ℝ) + 1) * (2 : ℝ) ^ j := by positivity
  have hk : 0 ≤ (2 : ℝ) ^ k := by positivity
  have hbase : a * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j
      ≤ b * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j := by
    have h1 : a * (P * ((L : ℝ) + 1) * (2 : ℝ) ^ j)
        ≤ b * (P * ((L : ℝ) + 1) * (2 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_right h hpos
    convert h1 using 1 <;> ring
  exact div_le_div_of_nonneg_right hbase hk

theorem st_asm_scale2 {a b : ℝ} (h : 2 * a ≤ b) (P : ℝ) (L j k : ℕ) (hP : 0 ≤ P) :
    2 * (a * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j) / (2 : ℝ) ^ k
      ≤ b * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j / (2 : ℝ) ^ k := by
  have hpos : 0 ≤ P * ((L : ℝ) + 1) * (2 : ℝ) ^ j := by positivity
  have hk : 0 ≤ (2 : ℝ) ^ k := by positivity
  have hbase : 2 * (a * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j)
      ≤ b * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j := by
    have h1 : (2 * a) * (P * ((L : ℝ) + 1) * (2 : ℝ) ^ j)
        ≤ b * (P * ((L : ℝ) + 1) * (2 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_right h hpos
    convert h1 using 1 <;> ring
  exact div_le_div_of_nonneg_right hbase hk

theorem st_asm_add_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : |a| ≤ |a + b| := by
  have hab : a + b ≤ 0 := by linarith
  rw [abs_of_nonpos ha, abs_of_nonpos hab]
  linarith

theorem st_asm_add_nonpos_r {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : |b| ≤ |a + b| := by
  rw [add_comm]
  exact st_asm_add_nonpos hb ha

/-- One power of two saved in the denominator costs a factor 2 in the numerator. -/
theorem st_asm_pred_le (a : ℝ) (_ha : 0 ≤ a) (P : ℝ) (L j k : ℕ) (_hP : 0 ≤ P) (hk : 1 ≤ k) :
    a * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j / (2 : ℝ) ^ (k - 1)
      ≤ 2 * (a * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j) / (2 : ℝ) ^ k := by
  have hpk : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
    have h := pow_succ (2 : ℝ) (k - 1)
    have e : (k - 1) + 1 = k := by omega
    rw [e] at h
    exact h
  have key : a * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j / (2 : ℝ) ^ (k - 1)
      = 2 * (a * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j) / (2 : ℝ) ^ k := by
    have hj : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hkn : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have hk2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hj, hkn, hk2]
    try rw [hpk]
    ring
  rw [key]

/-- The small-gap case j + 2 = k: 2^j / 2^k = 1/4, so a factor 4 is affordable. -/
theorem st_asm_small_step {a b : ℝ} (h : 4 * a ≤ b) (P : ℝ) (L j : ℕ) (hP : 0 ≤ P) :
    a * P * ((L : ℝ) + 1) ≤ b * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j / (2 : ℝ) ^ (j + 2) := by
  have hpos : 0 ≤ P * ((L : ℝ) + 1) := by positivity
  have hj : 0 < (2 : ℝ) ^ j := by positivity
  have h34 : a ≤ b / 4 := by linarith
  have hpow : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by
    rw [pow_succ, pow_succ]; ring
  calc a * P * ((L : ℝ) + 1) = a * (P * ((L : ℝ) + 1)) := by ring
    _ ≤ (b / 4) * (P * ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_right h34 hpos
    _ = b * (P * ((L : ℝ) + 1)) / 4 := by ring
    _ = b * (P * ((L : ℝ) + 1)) * (2 : ℝ) ^ j / (4 * (2 : ℝ) ^ j) := by
        have h4 : (4:ℝ) ≠ 0 := by norm_num
        have hjn : (2:ℝ) ^ j ≠ 0 := by positivity
        field_simp [h4, hjn]
    _ = b * P * ((L : ℝ) + 1) * (2 : ℝ) ^ j / (2 : ℝ) ^ (j + 2) := by
        rw [hpow]
        try ring

theorem main :
    (∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
  (2 : ℝ) ^ k ≤ ((L : ℝ) + 1) / 4 → |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
(∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), MeasurableSet Ω → j + 2 ≤ k → kap Ω L j k ≤ 0) →
(∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
  |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1)) →
(∀ (L k : ℕ), k < SphereLib.Slepian.shellCount L → ((L : ℝ) + 1) / 4 < (2 : ℝ) ^ k → k + 2 = SphereLib.Slepian.shellCount L ∨ k + 1 = SphereLib.Slepian.shellCount L) →
(∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), SphereLib.Slepian.shellCount L ≤ k → kap Ω L j k = 0) →
(∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
  j + 4 ≤ SphereLib.Slepian.shellCount L →
  |kap Ω L j (SphereLib.Slepian.shellCount L - 2) + kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ (SphereLib.Slepian.shellCount L - 2)) →
∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
|kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k := by
  intro hcouple hsign habs htop2 hbeyond hradial
  obtain ⟨C1, hC1⟩ := hcouple
  obtain ⟨C3, hC3, hC3'⟩ := habs
  obtain ⟨C2, hC2, hC2'⟩ := hradial
  refine ⟨max (max C1 (2 * C2)) (4 * C3), ?_, ?_⟩
  · -- the constant is nonnegative
    have h4 : (0:ℝ) ≤ 4 * C3 := by positivity
    exact le_trans h4 (le_max_right (max C1 (2 * C2)) (4 * C3))
  · intro Ω P L j k hΩ hP hcb hjk
    have hC1le : C1 ≤ max (max C1 (2 * C2)) (4 * C3) :=
      le_trans (le_max_left C1 (2 * C2)) (le_max_left (max C1 (2 * C2)) (4 * C3))
    have hC2le : 2 * C2 ≤ max (max C1 (2 * C2)) (4 * C3) :=
      le_trans (le_max_right C1 (2 * C2)) (le_max_left (max C1 (2 * C2)) (4 * C3))
    have hC2le' : C2 ≤ max (max C1 (2 * C2)) (4 * C3) := by
      have : C2 ≤ 2 * C2 := by
        have : (0:ℝ) ≤ C2 := by positivity
        linarith
      exact le_trans this hC2le
    have hC3le : 4 * C3 ≤ max (max C1 (2 * C2)) (4 * C3) :=
      le_max_right (max C1 (2 * C2)) (4 * C3)
    by_cases hJk : SphereLib.Slepian.shellCount L ≤ k
    · -- shells at or beyond shellCount carry no mass
      rw [hbeyond Ω L j k hJk, abs_zero]
      positivity
    · have hJk' : k < SphereLib.Slepian.shellCount L := lt_of_not_ge hJk
      by_cases hk4 : (2 : ℝ) ^ k ≤ ((L : ℝ) + 1) / 4
      · -- low-pass regime: COUPLE applies verbatim
        exact le_trans (hC1 Ω P L j k hΩ hP hcb hjk hk4)
          (st_asm_scale hC1le P L j k hP)
      · have hkt : ((L : ℝ) + 1) / 4 < (2 : ℝ) ^ k := lt_of_not_ge hk4
        by_cases hj4 : j + 4 ≤ SphereLib.Slepian.shellCount L
        · -- radial regime: k is one of the two top shells
          obtain hkk | hkk := htop2 L k hJk' hkt
          · -- k + 2 = shellCount L
            have hJ2 : SphereLib.Slepian.shellCount L - 2 = k := by omega
            have hJ1 : SphereLib.Slepian.shellCount L - 1 = k + 1 := by omega
            have hsum := hC2' Ω P L j hΩ hP hcb hj4
            rw [hJ2, hJ1] at hsum
            have ha : kap Ω L j k ≤ 0 := hsign Ω L j k hΩ hjk
            have hb : kap Ω L j (k + 1) ≤ 0 := hsign Ω L j (k + 1) hΩ (by omega)
            have hkap : |kap Ω L j k| ≤ |kap Ω L j k + kap Ω L j (k + 1)| :=
              st_asm_add_nonpos ha hb
            refine le_trans (le_trans hkap hsum) (st_asm_scale hC2le' P L j k hP)
          · -- k + 1 = shellCount L
            have hJ2 : SphereLib.Slepian.shellCount L - 2 = k - 1 := by omega
            have hJ1 : SphereLib.Slepian.shellCount L - 1 = k := by omega
            have hsum := hC2' Ω P L j hΩ hP hcb hj4
            rw [hJ2, hJ1] at hsum
            have hk1 : 1 ≤ k := by omega
            have ha : kap Ω L j (k - 1) ≤ 0 := hsign Ω L j (k - 1) hΩ (by omega)
            have hb : kap Ω L j k ≤ 0 := hsign Ω L j k hΩ hjk
            have hkap : |kap Ω L j k| ≤ |kap Ω L j (k - 1) + kap Ω L j k| :=
              st_asm_add_nonpos_r ha hb
            refine le_trans (le_trans hkap hsum) ?_
            refine le_trans (st_asm_pred_le C2 hC2 P L j k hP hk1)
              (st_asm_scale2 hC2le P L j k hP)
        · -- small-gap regime: j + 2 = k, use the absolute bound
          push_neg at hj4
          have hjk2 : k = j + 2 := by omega
          rw [hjk2]
          have hka : |kap Ω L j (j + 2)| ≤ C3 * P * ((L : ℝ) + 1) := by
            rw [← hjk2]
            exact hC3' Ω P L j k hΩ hP hcb
          exact le_trans hka (st_asm_small_step hC3le P L j hP)


end SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceCombination
