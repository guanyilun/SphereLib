import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_assemble of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.TracePairingIdentity

lemma term_pos (L a j : ℕ) : 0 ≤ tOf L a j ∧ tOf L a j ≤ 1 :=
  ⟨SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_nonneg L a j,
   SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_le_one L a j⟩

lemma stB_one (L : ℕ) : (1 : ℕ) ≤ stB L :=
  SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stB_ge_one L

lemma swap_trace (L : ℕ) (a b : ℕ) (Ω : Set (ℝ × ℝ)) :
    (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L *
      SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re
    = (SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L *
      SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L).trace.re := by
  set X := SphereLib.Slepian.degreeMultiplier L (stTrim L a) with hX
  set Y := SphereLib.Slepian.degreeMultiplier L (stTrim L b) with hY
  set G := SphereLib.Slepian.regionGram Ω L with hG
  have hL : X * G * Y * G = (X * G) * (Y * G) := Matrix.mul_assoc (X * G) Y G
  have hR : Y * G * X * G = (Y * G) * (X * G) := Matrix.mul_assoc (Y * G) X G
  rw [hL, hR]
  exact congrArg Complex.re (Matrix.trace_mul_comm (X * G) (Y * G))

theorem main :
    (∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), MeasurableSet Ω → j + 2 ≤ k →
      (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re = - kap Ω L j k) →
    (∀ (Ω : Set (ℝ × ℝ)) (L a b : ℕ),
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re =
        ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j) * ((if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L b k) *
            (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re) →
    (∀ (L a b j k : ℕ), a < b → a * stM L + stB L ≤ j → j ≤ (a + 1) * stM L - stB L →
      b * stM L + stB L ≤ k → j + 2 * stB L ≤ k) →
    (∀ (L a b : ℕ), a < b →
      ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k)
        ≤ 4 * (((2 : ℝ) ^ stB L)⁻¹) ^ 2) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a b : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → a ≠ b →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 := by
  intro hpair hexpan hgap hgeom hkap
  obtain ⟨C, hC0, hC⟩ := hkap
  have hcore : ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a b : ℕ),
      MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → a < b →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L *
        SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ 4 * C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 := by
    intro Ω P L a b hΩ hP hcb hab
    rw [hexpan Ω L a b]
    have hterm : ∀ j k : ℕ,
        ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j) *
          ((if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L b k) *
            (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) *
          ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) *
            (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k)) := by
      intro j k
      have htofA := term_pos L a j
      have htofB := term_pos L b k
      by_cases hA : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
      · by_cases hB : b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L
        · have hgapk : j + 2 * stB L ≤ k := hgap L a b j k hab hA.1 hA.2 hB.1
          have hj2 : j + 2 ≤ k := by
            have h2 : (2 : ℕ) ≤ 2 * stB L := by
              have := Nat.mul_le_mul_left 2 (stB_one L)
              simpa using this
            omega
          have hT : (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re
              = - kap Ω L j k := hpair Ω L j k hΩ hj2
          rw [if_pos hA, if_pos hB, hT]
          simp only [one_mul]
          have hkap' : |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * ((2 : ℝ) ^ j / 2 ^ k) := by
            have h := hC Ω P L j k hΩ hP hcb hj2
            rw [mul_div_assoc] at h
            exact h
          have hneg : - kap Ω L j k ≤ |kap Ω L j k| := neg_le_abs (kap Ω L j k)
          have hwnn : 0 ≤ tOf L a j * tOf L b k := mul_nonneg htofA.1 htofB.1
          have hwle : tOf L a j * tOf L b k ≤ 1 := by nlinarith
          have step1 : tOf L a j * tOf L b k * - kap Ω L j k ≤ tOf L a j * tOf L b k * |kap Ω L j k| :=
            mul_le_mul_of_nonneg_left hneg hwnn
          have step2 : tOf L a j * tOf L b k * |kap Ω L j k| ≤ 1 * |kap Ω L j k| :=
            mul_le_mul_of_nonneg_right hwle (abs_nonneg (kap Ω L j k))
          have step3 : 1 * |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * ((2 : ℝ) ^ j / 2 ^ k) := by
            simp only [one_mul]
            exact hkap'
          linarith
        · rw [if_pos hA, if_neg hB]
          simp only [zero_mul, mul_zero]
          exact le_rfl
      · rw [if_neg hA]
        simp only [zero_mul, mul_zero]
        exact le_rfl
    have hsum : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j) *
            ((if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L b k) *
              (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re)
        ≤ (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          C * P * ((L : ℝ) + 1) *
            ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) *
              (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k))) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      exact hterm j k
    have hinner : ∀ j : ℕ,
        (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          C * P * ((L : ℝ) + 1) *
            ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) *
              (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k)))
        = C * P * ((L : ℝ) + 1) *
          (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) *
              (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k))) := by
      intro j
      exact (Finset.mul_sum _ _ _).symm
    have hfactor : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          C * P * ((L : ℝ) + 1) *
            ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) *
              (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k)))
        = C * P * ((L : ℝ) + 1) *
          (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) *
              (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k))) := by
      conv_lhs => simp only [hinner]
      exact (Finset.mul_sum _ _ _).symm
    have hnn : 0 ≤ C * P * ((L : ℝ) + 1) :=
      mul_nonneg (mul_nonneg hC0 hP) (add_nonneg (Nat.cast_nonneg L) zero_le_one)
    have hle : C * P * ((L : ℝ) + 1) *
          (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) *
              (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k)))
        ≤ C * P * ((L : ℝ) + 1) * (4 * (((2 : ℝ) ^ stB L)⁻¹) ^ 2) :=
      mul_le_mul_of_nonneg_left (hgeom L a b hab) hnn
    have hring : C * P * ((L : ℝ) + 1) * (4 * (((2 : ℝ) ^ stB L)⁻¹) ^ 2)
        = 4 * C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 := by ring
    linarith
  refine ⟨4 * C, ?_, ?_⟩
  · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC0
  · intro Ω P L a b hΩ hP hcb hab
    cases lt_or_gt_of_ne hab with
    | inl hab' => exact hcore Ω P L a b hΩ hP hcb hab'
    | inr hba =>
      rw [swap_trace L a b Ω]
      exact hcore Ω P L b a hΩ hP hcb hba


end SphereLib.Internal.Region.RegionMomentShellTransfer.TracePairingIdentity
