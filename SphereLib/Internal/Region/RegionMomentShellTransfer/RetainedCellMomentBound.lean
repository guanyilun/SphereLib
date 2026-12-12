import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Crossing.ShellMomentMassBound
import SphereLib.Internal.Region.CapSliverCrossingBound
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
import SphereLib.Internal.Region.MaskedTraceMomentBound
import SphereLib.Internal.Region.CutoffPinchMomentBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-! leaf SHELLTRANS3_tk_cell of blueprint SHELLTRANS3 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound

-- SHELLTRANS3_tk_cell: the reference half-cell pair has small weighted moment.
-- Bound: |tkMu (tkDelta L a) L a n| <= n * (L+1)/M for every retained block a.
-- Strategy: MASKTN_whole against the empty pair (whose moment is 0), the exact cell
-- area formula of CAPSLIVER_whole, the shell support of shellWeight, and a numeric
-- bound on M^3 2^(3b) vs 2^(4M) with M = b^2.

theorem stB_ge_one (L : ℕ) :
    1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L :=
  le_max_left 1 _

theorem stM_val (L : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) ^ 2 :=
  rfl

theorem stM_ge_one (L : ℕ) :
    1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  rw [stM_val]
  exact Nat.one_le_pow 2 (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)
    (lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) (stB_ge_one L))

theorem b_le_stM (L : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
      ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  have h1 : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := stB_ge_one L
  rw [stM_val, pow_two]
  exact le_mul_of_one_le_left (le_trans (by norm_num : (0:ℕ) ≤ 1) h1) h1

theorem keypow (b : ℕ) (hb : 1 ≤ b) : b ^ 6 * 2 ^ (3 * b) ≤ 2 ^ (4 * b ^ 2) := by
  rcases Nat.eq_or_lt_of_le hb with rfl | hb2
  · norm_num
  · by_cases h2 : b = 2
    · subst h2; norm_num
    · have hb3 : 3 ≤ b := by omega
      have hblt : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
      have hb6 : b ^ 6 ≤ 2 ^ (6 * b) := by
        calc b ^ 6 ≤ (2 ^ b) ^ 6 := Nat.pow_le_pow_left hblt 6
          _ = 2 ^ (b * 6) := (Nat.pow_mul 2 b 6).symm
          _ = 2 ^ (6 * b) := by rw [mul_comm]
      have h3 : 9 * b ≤ 4 * b ^ 2 := by
        have h31 : 9 ≤ 4 * b := by omega
        have h32 : 4 * b * b = 4 * b ^ 2 := by rw [Nat.mul_assoc, pow_two]
        exact (Nat.mul_le_mul_right b h31).trans (le_of_eq h32)
      have h4 : b ^ 6 * 2 ^ (3 * b) ≤ 2 ^ (6 * b) * 2 ^ (3 * b) :=
        Nat.mul_le_mul_right (2 ^ (3 * b)) hb6
      have h5 : 2 ^ (6 * b) * 2 ^ (3 * b) = 2 ^ (9 * b) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h6 : 2 ^ (9 * b) ≤ 2 ^ (4 * b ^ 2) :=
        Nat.pow_le_pow_right (by norm_num : (0:ℕ) < 2) h3
      calc b ^ 6 * 2 ^ (3 * b) ≤ 2 ^ (6 * b) * 2 ^ (3 * b) := h4
        _ = 2 ^ (9 * b) := h5
        _ ≤ 2 ^ (4 * b ^ 2) := h6

theorem ret_exp (L a : ℕ)
    (h : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a) :
    (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 3
      ≤ SphereLib.Slepian.shellCount L := by
  have hbig := h.2
  have h4 : (0:ℝ) < 4 := by norm_num
  have hmul : (2:ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) * 4 ≤ (L:ℝ) + 1 :=
    (le_div_iff₀ h4).mp hbig
  have hpow : (2:ℝ) ^ (((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) + 2)
      = (2:ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) * 4 := by
    rw [pow_add, pow_two]; norm_num
  have hmul2 : (2:ℝ) ^ (((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) + 2) ≤ (L:ℝ) + 1 := by
    rw [hpow]; exact hmul
  have hnat : (2:ℕ) ^ (((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) + 2) ≤ L + 1 := by
    exact_mod_cast hmul2
  have hlog : ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) + 2
      ≤ Nat.log 2 (L + 1) :=
    Nat.le_log_of_pow_le (by norm_num) hnat
  have hval : SphereLib.Slepian.shellCount L = 1 + Nat.log 2 (L + 1) := rfl
  omega

theorem ret_aM (L a : ℕ)
    (h : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
      ≤ a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  have h5 : 5 ≤ a := h.1
  calc SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
        ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := b_le_stM L
      _ = 1 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := (one_mul _).symm
      _ ≤ 5 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
        Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
        Nat.mul_le_mul_right _ h5

theorem ret_Q (L a : ℕ)
    (h : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a) :
    a + 2 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L := by
  have hsc := ret_exp L a h
  have hb : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := stB_ge_one L
  have hsc2 : (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L + 4
      ≤ SphereLib.Slepian.shellCount L := by omega
  have hval : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L
      = (SphereLib.Slepian.shellCount L
          + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1)
        / SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := rfl
  rw [hval]
  refine (Nat.le_div_iff_mul_le (by
      have := stM_ge_one L; omega :
      0 < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L)).mpr ?_
  have hQP : (a + 2) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      = (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
    conv_lhs => rw [show a + 2 = (a + 1) + 1 from by omega, Nat.add_mul, one_mul]
  rw [hQP]
  omega

theorem stH_zero (L j : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L 0 j = 1 := by
  simp [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH]

theorem stH_clamp (L a j : ℕ) (ha : a ≠ 0)
    (hq : ¬ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j
      = max 0 (min 1 (((j : ℝ) - ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ)
          - (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)))
        / (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L))) := by
  simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH]
  rw [if_neg ha, if_neg hq]

theorem stH_bounds (L a j : ℕ) :
    0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j
      ∧ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j ≤ 1 := by
  by_cases h1 : a = 0
  · subst h1; rw [stH_zero]; norm_num
  · by_cases h2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a
    · simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH]
      rw [if_neg h1, if_pos h2]; norm_num
    · rw [stH_clamp L a j h1 h2]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_mono {x y : ℝ} (h : x ≤ y) :
    max 0 (min 1 x) ≤ max 0 (min 1 y) :=
  max_le_max (le_refl 0) (min_le_min (le_refl 1) h)

theorem stH_eq_one (L a j : ℕ) (ha : a ≠ 0)
    (hq : ¬ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a)
    (hj : a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j = 1 := by
  rw [stH_clamp L a j ha hq]
  have hb : 0 < (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) (stB_ge_one L))
  have hnum : (1:ℝ)
      ≤ (((j : ℝ) - ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ)
          - (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)))
        / (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)]
    have h1 : ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) : ℝ)
        + (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) ≤ (j:ℝ) := by
      exact_mod_cast hj
    have h2 : (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)
        = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)
          + (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) := by ring
    rw [h2, one_mul]
    linarith
  have hmin : min 1 (((j : ℝ) - ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ)
        - (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)))
      / (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) = 1 :=
    min_eq_left hnum
  rw [hmin]
  exact max_eq_right (by norm_num)

theorem stH_mono (L a j : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j
      ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j := by
  have hA := stH_bounds L a j
  have hB := stH_bounds L (a + 1) j
  by_cases ha : a = 0
  · subst ha
    rw [stH_zero]
    exact hB.2
  · by_cases hq : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a
    · have hq1 : ¬ (a + 1 = 0) := by omega
      have hq2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a + 1 := by omega
      have e1 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j = 0 := by
        simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH]
        rw [if_neg ha, if_pos hq]
      have e2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j = 0 := by
        simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH]
        rw [if_neg hq1, if_pos hq2]
      rw [e1, e2]
    · by_cases hq1 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a + 1
      · have e2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j = 0 := by
          have hq2 : ¬ (a + 1 = 0) := by omega
          simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH]
          rw [if_neg hq2, if_pos hq1]
        rw [e2]
        exact hA.1
      · have ha1 : a + 1 ≠ 0 := by omega
        rw [stH_clamp L a j ha hq, stH_clamp L (a + 1) j ha1 hq1]
        apply clamp_mono
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply sub_le_sub_left
        apply sub_le_sub_right
        exact_mod_cast (Nat.mul_le_mul_right
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L) (by omega : a ≤ a + 1))

theorem stRamp_bounds (L a l : ℕ) :
    0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l
      ∧ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≤ 1 := by
  have hsum : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j)
          * SphereLib.Slepian.shellWeight L j l := rfl
  constructor
  · rw [hsum]
    exact Finset.sum_nonneg (fun j _ =>
      mul_nonneg (sub_nonneg.mpr (stH_mono L a j))
        (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_weight_bounds L j l).1)
  · rw [hsum]
    by_cases hl : l ≤ L
    · have hterm : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j
            - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j)
            * SphereLib.Slepian.shellWeight L j l
            ≤ SphereLib.Slepian.shellWeight L j l := by
        intro j hj
        have h1 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j
            - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j ≤ 1 := by
          have h1a := (stH_bounds L a j).2
          have h1b := (stH_bounds L (a + 1) j).1
          linarith
        rw [mul_comm]
        exact mul_le_of_le_one_right
          (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_weight_bounds L j l).1 h1
      have h2 := Finset.sum_le_sum hterm
      rw [SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.shellsum_sum L l hl] at h2
      exact h2
    · have hz : ∀ j, SphereLib.Slepian.shellWeight L j l = 0 := fun j =>
        SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L j l
          (by omega : L < l)
      simp [hz]

theorem stRamp_support (L a l : ℕ)
    (hret : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a) (hl : l ≤ L)
    (hne : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≠ 0) :
    L + 1 - l < 2 ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := by
  have hex : ∃ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j
        - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j)
        * SphereLib.Slepian.shellWeight L j l ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨j, hj, hterm⟩ := hex
  have hw : SphereLib.Slepian.shellWeight L j l ≠ 0 := by
    intro h; apply hterm; rw [h]; ring
  have hdiff : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j
      ≠ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j := by
    intro h; apply hterm; rw [h]; ring
  have hQ : a < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L := by
    have := ret_Q L a hret; omega
  have hjlt : j < (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := by
    by_contra hc
    push_neg at hc
    have hj2 : a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j := by
      have hmul : a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          ≤ (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
        Nat.mul_le_mul_right _
          (by omega : a ≤ a + 1)
      omega
    have h1 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j = 1 :=
      stH_eq_one L a j (by omega : a ≠ 0) (by have := ret_Q L a hret; omega) hj2
    have h2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j = 1 :=
      stH_eq_one L (a + 1) j (by omega : a + 1 ≠ 0)
        (by have := ret_Q L a hret; omega) hc
    exact hdiff (by rw [h1, h2])
  have hjsc : j + 1 ≠ SphereLib.Slepian.shellCount L := by
    have hsc := ret_exp L a hret
    omega
  have hsmall : L + 1 - l < 2 ^ (j + 1) :=
    SphereLib.Internal.Crossing.ShellMomentMassBound.sm_shellw_interior_lt L j l hl hjsc hw
  have hpow : 2 ^ (j + 1)
      ≤ 2 ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem D_bound (L a : ℕ)
    (hret : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a) :
    (∑ l ∈ (Finset.range (L + 1)).filter
        (fun l => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≠ 0),
      (2 * (l : ℝ) + 1))
      ≤ 2 * ((L : ℝ) + 1)
          * (2 : ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := by
  set S := (Finset.range (L + 1)).filter
    (fun l => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≠ 0) with hS
  have hmem : ∀ l ∈ S, (2 * (l : ℝ) + 1) ≤ 2 * ((L : ℝ) + 1) := by
    intro l hl
    have hlt : l < L + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    exact_mod_cast (by omega : 2 * l + 1 ≤ 2 * (L + 1))
  have hsum : (∑ l ∈ S, (2 * (l : ℝ) + 1))
      ≤ S.card • (2 * ((L : ℝ) + 1)) :=
    Finset.sum_le_card_nsmul S (fun l => (2 * (l : ℝ) + 1)) _ hmem
  rw [nsmul_eq_mul] at hsum
  have hcardN : S.card
      ≤ 2 ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := by
    have hsub : S ⊆ Finset.Ico
        (L + 2 - 2 ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) (L + 1) := by
      intro l hl
      simp only [Finset.mem_Ico]
      have hl1 : l < L + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hne : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≠ 0 :=
        (Finset.mem_filter.mp hl).2
      have hsup : L + 1 - l
          < 2 ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) :=
        stRamp_support L a l hret (by omega) hne
      exact ⟨by omega, by omega⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h1
    have hT : 1 ≤ 2 ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) :=
      Nat.one_le_pow _ 2 (by norm_num)
    omega
  have hcard : (S.card : ℝ)
      ≤ (2 : ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := by
    exact_mod_cast hcardN
  have h2 : ((S.card : ℝ) * (2 * ((L : ℝ) + 1)))
      ≤ 2 * ((L : ℝ) + 1)
          * (2 : ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := by
    have := mul_le_mul_of_nonneg_right hcard
      (by positivity : (0:ℝ) ≤ 2 * ((L : ℝ) + 1))
    convert this using 1
    ring
  exact le_trans hsum h2

theorem key_exp (L a : ℕ)
    (hret : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a) :
    (2 : ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)
      * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ 3
      ≤ (2 : ℝ) ^ (2 * (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) := by
  have hnat : 2 ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)
        * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L ^ 3
      ≤ 2 ^ (2 * (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) := by
    have hb : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := stB_ge_one L
    have hM : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := stM_ge_one L
    have hMval : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) ^ 2 := stM_val L
    set b := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
    set M := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
    have ha : 5 ≤ a := hret.1
    have ha1 : 1 ≤ a := by omega
    have hbb : b ≤ M := by
      rw [hMval, pow_two]; exact le_mul_of_one_le_left (by omega) hb
    have hM3 : M ^ 3 * 2 ^ (3 * b) ≤ 2 ^ (4 * M) := by
      have hk := keypow b hb
      have h1 : M ^ 3 = b ^ 6 := by
        rw [hMval, ← pow_mul]
      have h2 : 2 ^ (4 * b ^ 2) = 2 ^ (4 * M) := by rw [← hMval]
      rw [h1, ← h2]
      exact hk
    have h4M : 4 * M ≤ (a - 1) * M := by
      have h : 4 ≤ a - 1 := by omega
      exact Nat.mul_le_mul_right M h
    have h3b : 3 * b ≤ 4 * M := by
      have h1 : 3 * b ≤ 3 * M := Nat.mul_le_mul_left 3 hbb
      have h2 : 3 * M ≤ 4 * M := Nat.mul_le_mul_right M (by norm_num)
      omega
    have hkey : M ^ 3 * 2 ^ (3 * b) ≤ 2 ^ ((a - 1) * M) :=
      le_trans hM3 (Nat.pow_le_pow_right (by norm_num) h4M)
    have h2b : b ≤ a * M := by
      calc b ≤ M := hbb
        _ = 1 * M := (one_mul _).symm
        _ ≤ 5 * M := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ a * M := Nat.mul_le_mul_right _ ha
    have hmain : 2 ^ ((a + 1) * M + 3 * b) * M ^ 3 ≤ 2 ^ (2 * (a * M)) := by
      have hsplit : 2 ^ ((a + 1) * M + 3 * b) = 2 ^ ((a + 1) * M) * 2 ^ (3 * b) :=
        Nat.pow_add _ _ _
      rw [hsplit]
      have hcomm : 2 ^ ((a + 1) * M) * 2 ^ (3 * b) * M ^ 3
          = 2 ^ ((a + 1) * M) * (M ^ 3 * 2 ^ (3 * b)) := by ring
      rw [hcomm]
      have hmul := Nat.mul_le_mul_left (2 ^ ((a + 1) * M)) hkey
      have hadd : 2 ^ ((a + 1) * M) * 2 ^ ((a - 1) * M) = 2 ^ (2 * (a * M)) := by
        rw [← Nat.pow_add]
        have haa : (a + 1) * M + (a - 1) * M = 2 * (a * M) := by
          rw [← Nat.add_mul]
          rw [show (a + 1) + (a - 1) = 2 * a from by omega]
          exact Nat.mul_assoc 2 a M
        rw [haa]
      rw [← hadd]
      exact hmul
    have htarget : 2 ^ ((a + 1) * M + b) * M ^ 3
        ≤ 2 ^ (2 * (a * M - b)) := by
      have hpowb : 0 < 2 ^ (2 * b) := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hpowb
      have h3 : 2 ^ ((a + 1) * M + b) * M ^ 3 * 2 ^ (2 * b)
          = 2 ^ ((a + 1) * M + b) * 2 ^ (2 * b) * M ^ 3 := by ring
      have h1 : 2 ^ ((a + 1) * M + b) * 2 ^ (2 * b)
          = 2 ^ ((a + 1) * M + b + 2 * b) := by rw [← Nat.pow_add]
      have h2 : (a + 1) * M + b + 2 * b = (a + 1) * M + 3 * b := by omega
      have hleft : 2 ^ ((a + 1) * M + b) * M ^ 3 * 2 ^ (2 * b)
          = 2 ^ ((a + 1) * M + 3 * b) * M ^ 3 := by
        rw [h3, h1, h2]
      have hright : 2 ^ (2 * (a * M - b)) * 2 ^ (2 * b) = 2 ^ (2 * (a * M)) := by
        have h4 : 2 ^ (2 * (a * M - b)) * 2 ^ (2 * b)
            = 2 ^ (2 * (a * M - b) + 2 * b) := by rw [← Nat.pow_add]
        have h5 : 2 * (a * M - b) + 2 * b = 2 * (a * M) := by
          have := Nat.sub_add_cancel h2b
          omega
        rw [h4, h5]
      rw [hleft, hright]
      exact hmain
    exact htarget
  exact_mod_cast hnat

theorem one_mem_SO3 :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · refine (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_
    simp
  · simp

theorem area_cells (L a : ℕ)
    (hret : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a) :
    SphereLib.Slepian.regionArea
        (SphereLib.Slepian.rotCell
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) 1 1)
        = SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a
            * Real.sin (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a)
      ∧ SphereLib.Slepian.regionArea
        (SphereLib.Slepian.rotCell
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) (-1) 1)
        = SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a
            * Real.sin (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) := by
  set δ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a
  have hb : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := stB_ge_one L
  have hM : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := stM_ge_one L
  have hMle : 0 < (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hM)
  have hδ0 : 0 < δ := by
    have hMpos : (0:ℝ) < (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) := hMle
    have hden : (0:ℝ) < (2:ℝ)
        ^ (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := by positivity
    have hval : δ = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)
        / (2:ℝ) ^ (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := rfl
    rw [hval]
    exact div_pos hMpos hden
  have hδ1 : δ ≤ 1 := by
    have hval : δ = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)
        / (2:ℝ) ^ (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := rfl
    have hMnat : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ)
        ≤ 2 ^ (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := by
      have hMpow : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ)
          ≤ 2 ^ (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L) :=
        Nat.lt_two_pow_self.le
      have hexp : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ)
          ≤ 4 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
        have := stM_ge_one L; omega
      have hexp2 : 4 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          ≤ a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := by
        have hb' : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
            ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := b_le_stM L
        have ha : 5 ≤ a := hret.1
        have hmul : 5 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            ≤ a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
          Nat.mul_le_mul_right _ ha
        omega
      exact le_trans hMpow (Nat.pow_le_pow_right (by norm_num) (le_trans hexp hexp2))
    have hMreal : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)
        ≤ (2:ℝ) ^ (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := by
      exact_mod_cast hMnat
    rw [hval]
    exact (div_le_one (by positivity)).mpr hMreal
  have hδpi : δ < Real.pi / 2 := by
    have h1 : δ ≤ 1 := hδ1
    have h2 : (1:ℝ) < Real.pi / 2 := by
      have h3 : (2:ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
      linarith
    linarith
  have hU : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    one_mem_SO3
  constructor
  · exact SphereLib.Internal.Region.CapSliverCrossingBound.cs_ref_area δ 1 hδ0 hδpi
      (Or.inl rfl) 1 hU
  · exact SphereLib.Internal.Region.CapSliverCrossingBound.cs_ref_area δ (-1) hδ0 hδpi
      (Or.inr rfl) 1 hU

theorem mask_bound (n : ℕ) (hn : 1 ≤ n) (L a : ℕ) :
    |SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkMu
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) L a n|
      ≤ (n : ℝ)
          * (∑ l ∈ (Finset.range (L + 1)).filter
              (fun l => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≠ 0),
            (2 * (l : ℝ) + 1))
          * (SphereLib.Slepian.regionArea
                (SphereLib.Slepian.rotCell
                  (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) 1 1)
              + SphereLib.Slepian.regionArea
                (SphereLib.Slepian.rotCell
                  (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) (-1) 1))
          / (4 * Real.pi) := by
  set δ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a
  set Fm := SphereLib.Slepian.degreeMultiplier L
    (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)
  set Sm := SphereLib.Slepian.rotCell
    (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) 1 1
  set Tm := SphereLib.Slepian.rotCell
    (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) (-1) 1
  have hf : ∀ l, 0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l
      ∧ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≤ 1 := fun l =>
    stRamp_bounds L a l
  have hI : MeasurableSet Sm :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas
      (U := (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) 1
  have hT : MeasurableSet Tm :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas
      (U := (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) (-1)
  have hE : MeasurableSet (∅ : Set (ℝ × ℝ)) := MeasurableSet.empty
  have hmask := SphereLib.Internal.Region.MaskedTraceMomentBound.main
    (SphereLib.Slepian.rotCell
      (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) 1 1)
    (∅ : Set (ℝ × ℝ))
    (SphereLib.Slepian.rotCell
      (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) (-1) 1)
    (∅ : Set (ℝ × ℝ)) L n
    (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a) hI hE hT hE hf
  dsimp only at hmask
  have hdI : symmDiff Sm (∅ : Set (ℝ × ℝ)) = Sm := by
    simp [symmDiff]
  have hdT : symmDiff Tm (∅ : Set (ℝ × ℝ)) = Tm := by
    simp [symmDiff]
  have hg : SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L = 0 :=
    SphereLib.Internal.Region.CutoffPinchMomentBound.cpGramEmpty L
  have hmat0 : Fm * SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L * Fm
      * SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L = 0 := by
    rw [hg]; simp
  have htr0 : ((Fm * SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L * Fm
      * SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L) ^ n).trace = 0 := by
    rw [hmat0, zero_pow (by omega : n ≠ 0)]
    exact Matrix.trace_zero _ _
  rw [hdI, hdT, htr0, sub_zero] at hmask
  have hre : |SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkMu
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) L a n|
      ≤ ‖Matrix.trace (((SphereLib.Slepian.degreeMultiplier L
            (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)
          * SphereLib.Slepian.regionGram
            (SphereLib.Slepian.rotCell
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) (-1) 1) L
          * SphereLib.Slepian.degreeMultiplier L
            (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)
          * SphereLib.Slepian.regionGram
            (SphereLib.Slepian.rotCell
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) 1 1) L) ^ n))‖ :=
    Complex.abs_re_le_norm _
  exact le_trans hre hmask

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ L a : ℕ,
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a →
    a < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L →
    |SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkMu
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) L a n|
      ≤ K₂ * (((L : ℝ) + 1)
        / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) := by
  intro n hn
  refine ⟨(n : ℝ), by exact_mod_cast (Nat.zero_le n), ?_⟩
  intro L a hret hlt
  have hmask := mask_bound n hn L a
  have hD := D_bound L a hret
  have har := area_cells L a hret
  have hkey := key_exp L a hret
  have hMpos : 0 < (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) := by
    have := stM_ge_one L
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) this)
  have hδpos : 0 < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a := by
    have hMpos' : (0:ℝ) < (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) := hMpos
    have hden : (0:ℝ) < (2:ℝ)
        ^ (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := by positivity
    have hval : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a
        = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)
          / (2:ℝ) ^ (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) := rfl
    rw [hval]
    exact div_pos hMpos' hden
  have hsin : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a
        * Real.sin (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a)
      ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a
        * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a :=
    mul_le_mul_of_nonneg_left (Real.sin_le (le_of_lt hδpos)) (le_of_lt hδpos)
  have hareas : SphereLib.Slepian.regionArea
        (SphereLib.Slepian.rotCell
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) 1 1)
        + SphereLib.Slepian.regionArea
        (SphereLib.Slepian.rotCell
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) (-1) 1)
      ≤ 2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2 := by
    rw [har.1, har.2]
    have h2 : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2
        = SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a
          * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a := pow_two _
    have := add_le_add hsin hsin
    nlinarith
  have hDsum : 0 ≤ (∑ l ∈ (Finset.range (L + 1)).filter
        (fun l => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≠ 0),
      (2 * (l : ℝ) + 1)) :=
    Finset.sum_nonneg (fun l _ => by
      have := (stRamp_bounds L a l).1; nlinarith)
  have hstep1 : |SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkMu
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) L a n|
      ≤ (n : ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter
            (fun l => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≠ 0),
          (2 * (l : ℝ) + 1))
          * (2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2) / 4 := by
    set X := (n : ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter
        (fun l => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≠ 0),
      (2 * (l : ℝ) + 1))
    have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hX0 : 0 ≤ X := mul_nonneg hnn hDsum
    have hT0 : 0 ≤ X * (2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2) :=
      mul_nonneg hX0 (by positivity)
    have hA : X * (SphereLib.Slepian.regionArea
          (SphereLib.Slepian.rotCell
            (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) 1 1)
        + SphereLib.Slepian.regionArea
          (SphereLib.Slepian.rotCell
            (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) (-1) 1))
        / (4 * Real.pi)
        ≤ X * (2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2)
          / (4 * Real.pi) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hareas hX0) (by positivity)
    have hB : X * (2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2)
          / (4 * Real.pi)
        ≤ X * (2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2) / 4 :=
      div_le_div_of_nonneg_left hT0 (by norm_num) (by nlinarith [Real.pi_gt_three])
    exact le_trans hmask (le_trans hA hB)
  have hstep2 : |SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkMu
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) L a n|
      ≤ (n : ℝ) * ((L : ℝ) + 1)
          * ((2 : ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)
            * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2) := by
    set X := (n : ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter
        (fun l => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≠ 0),
      (2 * (l : ℝ) + 1))
    set Y := (2 : ℝ) * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2
    set P := (2 : ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)
    have hY0 : 0 ≤ Y := by
      show 0 ≤ (2:ℝ) * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2
      positivity
    have hmono : X * Y ≤ (n : ℝ) * (2 * ((L : ℝ) + 1) * P) * Y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg n)) hY0
    have h1 : X * Y / 4 ≤ (n : ℝ) * (2 * ((L : ℝ) + 1) * P) * Y / 4 :=
      div_le_div_of_nonneg_right hmono (by norm_num)
    have h2 : (n : ℝ) * (2 * ((L : ℝ) + 1) * P) * Y / 4
        = (n : ℝ) * ((L : ℝ) + 1) * (P * (Y / 2)) := by
      rw [div_eq_mul_inv]; ring
    have h3 : (n : ℝ) * ((L : ℝ) + 1) * (P * (Y / 2))
        = (n : ℝ) * ((L : ℝ) + 1)
          * (P * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2) := by
      have hy : Y / 2
          = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2 := by
        have hy2 : Y = 2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2 := rfl
        rw [hy2]; ring
      rw [hy]
    rw [h2, h3] at h1
    exact le_trans hstep1 h1
  have hdiv : (2 : ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)
      * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) ^ 2
      ≤ 1 / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) := by
    set P := (2 : ℝ) ^ ((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)
    set M := (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)
    set e : ℕ := a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
    have hval : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a = M / (2:ℝ) ^ e := rfl
    have hP0 : 0 < (2:ℝ) ^ (2 * e) := by positivity
    have hM0 : 0 < M := hMpos
    rw [hval]
    have hsq : (M / (2:ℝ) ^ e) ^ 2 = M ^ 2 / ((2:ℝ) ^ e) ^ 2 := div_pow _ _ 2
    rw [hsq]
    have hpow : ((2:ℝ) ^ e) ^ 2 = (2:ℝ) ^ (2 * e) := by
      rw [← pow_mul, mul_comm e 2]
    rw [hpow]
    have hq : P * (M ^ 2 / (2:ℝ) ^ (2 * e)) * M = (P * M ^ 3) / (2:ℝ) ^ (2 * e) := by
      field_simp [ne_of_gt hP0]
    rw [le_div_iff₀ hM0, hq, div_le_iff₀ hP0, one_mul]
    exact hkey
  have hfinal : |SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkMu
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.tkDelta L a) L a n|
      ≤ (n : ℝ) * (((L : ℝ) + 1)
        / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) := by
    have hnn : 0 ≤ (n : ℝ) * ((L : ℝ) + 1) :=
      mul_nonneg (Nat.cast_nonneg n) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hdiv hnn
    have hcalc : (n : ℝ) * ((L : ℝ) + 1)
          * (1 / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))
        = (n : ℝ) * (((L : ℝ) + 1)
          / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) := by
      ring
    rw [← hcalc]
    exact le_trans hstep2 hmul
  exact hfinal


end SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound
