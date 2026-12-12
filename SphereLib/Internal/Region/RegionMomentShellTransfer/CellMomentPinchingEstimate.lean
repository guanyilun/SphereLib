import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Region.ShellBlockWeightBound
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
import SphereLib.Internal.Region.MaskedTraceMomentBound
import SphereLib.Internal.Region.CapSliverCrossingBound
import SphereLib.Internal.Region.RegionRotationInvariance
import SphereLib.Internal.Region.SeparatedUnionCellCondition
import SphereLib.Internal.Region.CutoffPinchMomentBound
import SphereLib.Internal.Crossing.ShellMomentMassBound
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-! leaf SHELLTRANS3_tk_pinch of blueprint SHELLTRANS3 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.CellMomentPinchingEstimate

-- SHELLTRANS3_tk_pinch (dev file; submission body)
-- Phase 1: copied helpers (from work/SHELLTRANS3_tr_key/proof.lean, judge-PASSed there) + schedule facts.

theorem stH_nonneg (L a j : ℕ) : 0 ≤ stH L a j := by
  unfold stH
  split_ifs
  · exact zero_le_one
  · exact le_refl 0
  · exact le_max_left 0 (min 1 (((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L)))

theorem stH_le_one (L a j : ℕ) : stH L a j ≤ 1 := by
  unfold stH
  split_ifs
  · exact le_refl 1
  · exact zero_le_one
  · exact max_le zero_le_one (min_le_left 1 (((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L)))

theorem stB_pos (L : ℕ) : 0 < stB L := by
  unfold stB
  exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

theorem stH_succ_le (L a j : ℕ) : stH L (a + 1) j ≤ stH L a j := by
  by_cases ha : a = 0
  · subst ha
    have h0 : stH L 0 j = 1 := by
      unfold stH
      rw [if_pos rfl]
    rw [h0]
    exact stH_le_one L 1 j
  · by_cases hq : stQ L ≤ a
    · have hq' : stQ L ≤ a + 1 := Nat.le.step hq
      have hne : a + 1 ≠ 0 := Nat.succ_ne_zero a
      unfold stH
      rw [if_neg hne, if_pos hq', if_neg ha, if_pos hq]
    · by_cases hq1 : stQ L ≤ a + 1
      · have hne : a + 1 ≠ 0 := Nat.succ_ne_zero a
        unfold stH
        rw [if_neg hne, if_pos hq1, if_neg ha, if_neg hq]
        exact le_max_left 0 (min 1 (((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L)))
      · have hne : a + 1 ≠ 0 := Nat.succ_ne_zero a
        unfold stH
        rw [if_neg hne, if_neg hq1, if_neg ha, if_neg hq]
        apply max_le_max (le_refl 0)
        apply min_le_min (le_refl 1)
        have hb : (0 : ℝ) < 2 * stB L := by
          have := stB_pos L
          positivity
        have hM : (a * stM L : ℕ) ≤ (a + 1) * stM L := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.le_add_right _ _
        have hnum : ((j : ℝ) - (((a + 1) * stM L : ℕ) - (stB L : ℝ)))
            ≤ ((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) := by
          have h1 : ((a * stM L : ℕ) : ℝ) ≤ (((a + 1) * stM L : ℕ) : ℝ) := by
            exact_mod_cast hM
          have h2 : ((a * stM L : ℕ) - (stB L : ℝ)) ≤ (((a + 1) * stM L : ℕ) - (stB L : ℝ)) := by
            linarith
          linarith
        exact div_le_div_of_nonneg_right hnum (le_of_lt hb)

theorem shellWeight_nonneg (L j l : ℕ) : 0 ≤ SphereLib.Slepian.shellWeight L j l := by
  by_cases h : l ≤ L
  · exact ((SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.main L l h).2 j).1
  · have hlt : L < l := Nat.lt_of_not_le h
    unfold SphereLib.Slepian.shellWeight
    rw [if_pos hlt]

theorem stRamp_nonneg (L a l : ℕ) : 0 ≤ stRamp L a l := by
  unfold stRamp
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (sub_nonneg.mpr (stH_succ_le L a j)) (shellWeight_nonneg L j l)

theorem stRamp_le_one (L a l : ℕ) : stRamp L a l ≤ 1 := by
  unfold stRamp
  by_cases h : l ≤ L
  · have hsum := (SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.main L l h).1
    have hb := (SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.main L l h).2
    calc ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l
        ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (1 : ℝ) * SphereLib.Slepian.shellWeight L j l := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_right _ (hb j).1
          have h1 : stH L a j - stH L (a + 1) j ≤ stH L a j :=
            sub_le_self _ (stH_nonneg L (a + 1) j)
          exact le_trans h1 (stH_le_one L a j)
      _ = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          SphereLib.Slepian.shellWeight L j l := by
          simp only [one_mul]
      _ = 1 := hsum
  · have hlt : L < l := Nat.lt_of_not_le h
    have hz : ∀ j : ℕ, SphereLib.Slepian.shellWeight L j l = 0 := by
      intro j
      unfold SphereLib.Slepian.shellWeight
      rw [if_pos hlt]
    have hsum0 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hz j]
      ring
    rw [hsum0]
    norm_num

-- schedule arithmetic

theorem stB_ge_one (L : ℕ) : 1 ≤ stB L := le_max_left 1 _

theorem stM_eq (L : ℕ) : stM L = stB L ^ 2 := rfl

theorem stM_pos (L : ℕ) : 0 < stM L := by
  rw [stM_eq]
  exact Nat.pow_pos (stB_pos L)

theorem stB_le_stM (L : ℕ) : stB L ≤ stM L := by
  rw [stM_eq, pow_two]
  exact Nat.le_mul_self _

theorem stRet_five (L a : ℕ) (h : stRet L a) : 5 ≤ a := h.1

theorem stRet_pow (L a : ℕ) (h : stRet L a) :
    (2:ℝ) ^ ((a + 1) * stM L + stB L) ≤ ((L : ℝ) + 1) / 4 := h.2

theorem le_aM (L a : ℕ) (ha : 5 ≤ a) : stB L ≤ a * stM L := by
  have h1 : stB L ≤ stM L := stB_le_stM L
  have h2 : stM L ≤ a * stM L := by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right (stM L) (by omega : 0 < a)
  omega

theorem two_pow_mono {m k : ℕ} (h : m ≤ k) : (2:ℝ) ^ m ≤ (2:ℝ) ^ k :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

theorem two_pow_succ_le (k : ℕ) : (k : ℝ) + 1 ≤ (2:ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : ((k:ℝ) + 1) + 1 ≤ 2 * ((k:ℝ) + 1) := by
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h2 : (2:ℝ) ^ (k + 1) = 2 * (2:ℝ) ^ k := by ring
    rw [Nat.cast_succ, h2]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k]
-- localization of the ramp

theorem stH_eq_clamp (L a j : ℕ) (ha : 0 < a) (hq : a < stQ L) :
    stH L a j = max 0 (min 1 (((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L))) := by
  unfold stH
  rw [if_neg (by omega : ¬ a = 0), if_neg (by omega : ¬ stQ L ≤ a)]

theorem stH_zero_of_lt (L a j : ℕ) (ha : 0 < a) (hj : (j : ℝ) ≤ ((a * stM L : ℕ) - (stB L : ℝ))) :
    stH L a j = 0 := by
  unfold stH
  rw [if_neg (by omega : ¬ a = 0)]
  by_cases hq : stQ L ≤ a
  · rw [if_pos hq]
  · rw [if_neg hq]
    have hnum : ((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) ≤ 0 := by linarith
    have hb : (0:ℝ) < 2 * stB L := by have := stB_pos L; positivity
    have hdiv : ((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hb)
    have hmin : min 1 (((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L)) ≤ 0 :=
      le_trans (min_le_right _ _) hdiv
    exact max_eq_left hmin

theorem stH_one_of_ge (L a j : ℕ) (ha : 0 < a) (hq : a < stQ L)
    (hj : a * stM L + stB L ≤ j) : stH L a j = 1 := by
  rw [stH_eq_clamp L a j ha hq]
  have hcast : ((a * stM L + stB L : ℕ) : ℝ) = ((a * stM L : ℕ) : ℝ) + (stB L : ℝ) := by
    simp
  have hnum : (2 * stB L : ℝ) ≤ ((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) := by
    have h1 : ((a * stM L + stB L : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hb : (0:ℝ) < 2 * stB L := by have := stB_pos L; positivity
  have hdiv : (1:ℝ) ≤ (((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L)) := by
    rw [le_div_iff₀ hb]
    linarith
  rw [min_eq_left hdiv, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]

theorem two_pow_nat_le_of_real_le (N L : ℕ) (h : (2:ℝ) ^ N ≤ ((L : ℝ) + 1) / 4) : 2 ^ N ≤ L := by
  have h3 : ((2 ^ N : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by
    have e1 : ((2 ^ N : ℕ) : ℝ) = (2:ℝ) ^ N := by simp
    have e2 : ((L + 1 : ℕ) : ℝ) = (L:ℝ) + 1 := by simp
    have h2 : ((L : ℝ) + 1) / 4 < (L : ℝ) + 1 :=
      div_lt_self (by positivity : (0:ℝ) < (L : ℝ) + 1) (by norm_num : (1:ℝ) < 4)
    rw [e1, e2]
    linarith
  have h4 : 2 ^ N < L + 1 := Nat.cast_lt.mp h3
  omega

theorem stQ_add_two_le (L a : ℕ) (h : stRet L a) : a + 2 ≤ stQ L := by
  have hpow : (2:ℝ) ^ ((a + 1) * stM L + stB L) ≤ ((L : ℝ) + 1) / 4 := stRet_pow L a h
  have h2N : 2 ^ ((a + 1) * stM L + stB L) ≤ L :=
    two_pow_nat_le_of_real_le ((a + 1) * stM L + stB L) L hpow
  have hlog : (a + 1) * stM L + stB L ≤ Nat.log 2 L :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2N
  have hlog2 : Nat.log 2 L ≤ Nat.log 2 (L + 1) := Nat.log_mono_right (by omega)
  have hsc : (a + 1) * stM L + stB L + 1 ≤ SphereLib.Slepian.shellCount L := by
    rw [SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_val]
    omega
  have hq : stQ L = (SphereLib.Slepian.shellCount L + stM L - 1) / stM L :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_stQ_val L
  have step1 : (a + 2) * stM L ≤ (a + 1) * stM L + stB L + 1 + stM L - 1 := by
    have r1 : (a + 2) * stM L = a * stM L + 2 * stM L := by ring
    have r2 : (a + 1) * stM L = a * stM L + stM L := by ring
    have h3 : stB L ≤ stM L := stB_le_stM L
    rw [r1, r2]
    omega
  have step2 : (a + 1) * stM L + stB L + 1 + stM L - 1 ≤
      SphereLib.Slepian.shellCount L + stM L - 1 := by
    omega
  have step3 : (a + 2) * stM L ≤ SphereLib.Slepian.shellCount L + stM L - 1 :=
    le_trans step1 step2
  rw [hq]
  exact (Nat.le_div_iff_mul_le (stM_pos L)).mpr step3

theorem stQ_succ_lt (L a : ℕ) (h : stRet L a) : a + 1 < stQ L :=
  lt_of_lt_of_le (by omega : a + 1 < a + 2) (stQ_add_two_le L a h)

-- the ramp is a difference of two cumulative ramps
noncomputable def tOf (L a j : ℕ) : ℝ := stH L a j - stH L (a + 1) j

theorem tOf_nonneg (L a j : ℕ) : 0 ≤ tOf L a j := sub_nonneg.mpr (stH_succ_le L a j)

theorem tOf_le_one (L a j : ℕ) : tOf L a j ≤ 1 := by
  have h1 : tOf L a j ≤ stH L a j := sub_le_self _ (stH_nonneg L (a + 1) j)
  exact le_trans h1 (stH_le_one L a j)

theorem tOf_zero_below (L a j : ℕ) (ha : 5 ≤ a) (hj : j < a * stM L - stB L) :
    tOf L a j = 0 := by
  have ha' : 0 < a := by omega
  have hle : stB L ≤ a * stM L := le_aM L a ha
  have hc : (j : ℝ) < ((a * stM L : ℕ) : ℝ) - (stB L : ℝ) := by
    have h1 : (j : ℝ) < ((a * stM L - stB L : ℕ) : ℝ) := by exact_mod_cast hj
    have h2 : ((a * stM L - stB L : ℕ) : ℝ) = ((a * stM L : ℕ) : ℝ) - (stB L : ℝ) :=
      Nat.cast_sub hle
    linarith
  have h1 : stH L a j = 0 := stH_zero_of_lt L a j ha' (le_of_lt hc)
  have h2 : stH L (a + 1) j = 0 := by
    apply stH_zero_of_lt L (a + 1) j (by omega : 0 < a + 1)
    have hm : (a * stM L : ℕ) ≤ (a + 1) * stM L := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right _ _
    have hcast : ((a * stM L : ℕ) : ℝ) ≤ (((a + 1) * stM L : ℕ) : ℝ) := by exact_mod_cast hm
    linarith
  unfold tOf
  rw [h1, h2]
  norm_num

theorem tOf_zero_above (L a j : ℕ) (ha' : 0 < a) (hq : a + 1 < stQ L) (hj : (a + 1) * stM L + stB L < j) :
    tOf L a j = 0 := by
  have hlt : a < stQ L := by omega
  have hm : a * stM L + stB L ≤ (a + 1) * stM L + stB L := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h1 : stH L a j = 1 := by
    apply stH_one_of_ge L a j ha' hlt
    omega
  have h2 : stH L (a + 1) j = 1 := by
    apply stH_one_of_ge L (a + 1) j (by omega : 0 < a + 1) hq
    omega
  unfold tOf
  rw [h1, h2]
  norm_num

theorem sum_union_eq {α : Type} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (h1 : ∀ x ∈ s, x ∉ t → f x = 0) (h2 : ∀ x ∈ t, x ∉ s → f x = 0) :
    (∑ x ∈ s, f x) = (∑ x ∈ t, f x) := by
  have e1 : (∑ x ∈ s, f x) = ∑ x ∈ s ∪ t, f x := by
    apply Finset.sum_subset (Finset.subset_union_left : s ⊆ s ∪ t)
    intro x hx hx'
    simp only [Finset.mem_union] at hx
    rcases hx with hs | ht
    · exact absurd hs hx'
    · exact h2 x ht (fun hh => hx' hh)
  have e2 : (∑ x ∈ t, f x) = ∑ x ∈ s ∪ t, f x := by
    apply Finset.sum_subset (Finset.subset_union_right : t ⊆ s ∪ t)
    intro x hx hx'
    simp only [Finset.mem_union] at hx
    rcases hx with hs | ht
    · exact h1 x hs (fun hh => hx' hh)
    · exact absurd ht hx'
  exact e1.trans e2.symm

theorem stRamp_as_sum (L a l : ℕ) (ha : 5 ≤ a) (hq : a + 1 < stQ L) :
    stRamp L a l =
      ∑ j ∈ Finset.Ico (a * stM L - stB L) ((a + 1) * stM L + stB L + 1),
        tOf L a j * SphereLib.Slepian.shellWeight L j l := by
  unfold stRamp
  set s := Finset.range (SphereLib.Slepian.shellCount L) with hs
  set t := Finset.Ico (a * stM L - stB L) ((a + 1) * stM L + stB L + 1) with ht
  apply sum_union_eq s t (fun j => tOf L a j * SphereLib.Slepian.shellWeight L j l)
  · intro x hx hxt
    have ha' : 0 < a := by omega
    by_cases hxb : x < a * stM L - stB L
    · rw [tOf_zero_below L a x ha hxb, zero_mul]
    · have hnot : ¬ (x < (a + 1) * stM L + stB L + 1) := by
        simp only [ht, Finset.mem_Ico] at hxt
        exact fun hh => hxt ⟨by omega, hh⟩
      have hxl : (a + 1) * stM L + stB L < x := by omega
      rw [tOf_zero_above L a x ha' hq hxl, zero_mul]
  · intro x hx hxs
    simp only [hs, Finset.mem_range] at hxs
    by_cases hlx : l ≤ L
    · have hz := SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_shellCount_le
        L x l hlx (by omega : SphereLib.Slepian.shellCount L ≤ x)
      rw [hz, mul_zero]
    · have hz : SphereLib.Slepian.shellWeight L x l = 0 := by
        unfold SphereLib.Slepian.shellWeight
        rw [if_pos (by omega : L < l)]
      rw [hz, mul_zero]
-- Phase 2: the discarded-pair kernel bound via BLOCKWEIGHT

noncomputable def kOf (L : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval x

noncomputable def bwC : ℝ := Classical.choose SphereLib.Internal.Region.ShellBlockWeightBound.main

theorem bwC_spec (L j₀ : ℕ) (S : Finset ℕ) (t : ℕ → ℝ)
    (hyp : ∀ j ∈ S, j₀ ≤ j ∧ (2:ℝ) ^ j ≤ ((L : ℝ) + 1) / 4 ∧ |t j| ≤ 1) :
    (∫ u in (0:ℝ)..Real.pi,
      kOf L (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) (Real.cos u) ^ 2 * u ^ 2 * Real.sin u)
      ≤ bwC * ((L : ℝ) + 1) / (2:ℝ) ^ j₀ := by
  have h := Classical.choose_spec SphereLib.Internal.Region.ShellBlockWeightBound.main
  exact h L j₀ S t hyp

theorem bwC_nonneg : 0 ≤ bwC := by
  have h := bwC_spec 0 0 ∅ (fun _ => 0) (by
    intro j hj
    exact absurd hj (by simp))
  have hz : kOf 0 (fun l => ∑ j ∈ (∅ : Finset ℕ), (0:ℝ) * SphereLib.Slepian.shellWeight 0 j l)
      = fun _ => 0 := by
    funext x
    simp [kOf]
  have hi : (∫ u in (0:ℝ)..Real.pi, kOf 0 (fun l => ∑ j ∈ (∅ : Finset ℕ),
      (0:ℝ) * SphereLib.Slepian.shellWeight 0 j l) (Real.cos u) ^ 2 * u ^ 2 * Real.sin u) = 0 := by
    rw [hz]
    simp
  rw [hi] at h
  have hpow : (2:ℝ) ^ (0:ℕ) = 1 := by norm_num
  simp only [hpow, Nat.cast_zero, zero_add, div_one] at h
  nlinarith

theorem kernel_bound (L a : ℕ) (hret : stRet L a) (ha : 5 ≤ a) :
    (∫ u in (0:ℝ)..Real.pi, kOf L (stRamp L a) (Real.cos u) ^ 2 * u ^ 2 * Real.sin u)
      ≤ bwC * ((L : ℝ) + 1) / (2:ℝ) ^ (a * stM L - stB L) := by
  have hq : a + 1 < stQ L := stQ_succ_lt L a hret
  set S := Finset.Ico (a * stM L - stB L) ((a + 1) * stM L + stB L + 1) with hS
  have hyp : ∀ j ∈ S, (a * stM L - stB L) ≤ j ∧ (2:ℝ) ^ j ≤ ((L : ℝ) + 1) / 4 ∧ |tOf L a j| ≤ 1 := by
    intro j hj
    simp only [hS, Finset.mem_Ico] at hj
    refine ⟨hj.1, ?_, ?_⟩
    · have hmono : (2:ℝ) ^ j ≤ (2:ℝ) ^ ((a + 1) * stM L + stB L) := two_pow_mono (by omega)
      exact le_trans hmono (stRet_pow L a hret)
    · rw [abs_le]
      constructor
      · linarith [tOf_nonneg L a j]
      · exact tOf_le_one L a j
  have hbase : (∫ u in (0:ℝ)..Real.pi,
      kOf L (fun l => ∑ j ∈ S, tOf L a j * SphereLib.Slepian.shellWeight L j l) (Real.cos u) ^ 2 * u ^ 2 * Real.sin u)
      ≤ bwC * ((L : ℝ) + 1) / (2:ℝ) ^ (a * stM L - stB L) := by
    have h := bwC_spec L (a * stM L - stB L) S (tOf L a) hyp
    exact h
  have hkey : (fun l : ℕ => ∑ j ∈ S, tOf L a j * SphereLib.Slepian.shellWeight L j l) = stRamp L a := by
    funext l
    rw [hS]
    exact (stRamp_as_sum L a l ha hq).symm
  rw [hkey] at hbase
  exact hbase
-- Phase 3: indicator algebra, integral congruence, combined cell family

theorem ind_compl (X : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    Xᶜ.indicator (fun _ => (1:ℝ)) p = 1 - X.indicator (fun _ => (1:ℝ)) p := by
  by_cases h : p ∈ X <;> simp [Set.indicator, Set.mem_compl, h]

theorem ind_union_prod_pos {k : ℕ} (fam : Fin k → Set (ℝ × ℝ)) (p q : ℝ × ℝ)
    (h : ∃ i, p ∈ fam i ∧ q ∈ fam i) :
    (1 - (⋃ i, fam i ×ˢ fam i).indicator (fun _ => (1:ℝ)) (p, q)) = 0 := by
  obtain ⟨i, hp, hq⟩ := h
  have hin : (p, q) ∈ (⋃ i, fam i ×ˢ fam i) := by
    simp only [Set.mem_iUnion, Set.mem_prod]
    exact ⟨i, hp, hq⟩
  simp [Set.indicator, hin]

theorem ind_union_prod_neg {k : ℕ} (fam : Fin k → Set (ℝ × ℝ)) (p q : ℝ × ℝ)
    (h : ¬ ∃ i, p ∈ fam i ∧ q ∈ fam i) :
    (1 - (⋃ i, fam i ×ˢ fam i).indicator (fun _ => (1:ℝ)) (p, q)) = 1 := by
  have hout : (p, q) ∉ (⋃ i, fam i ×ˢ fam i) := by
    simp only [Set.mem_iUnion, Set.mem_prod, not_exists, not_and]
    intro i hp hq
    exact h ⟨i, hp, hq⟩
  simp [Set.indicator, hout]

theorem integral4_congr (F G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ θ φ θ' φ', F θ φ θ' φ' = G θ φ θ' φ') :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2*Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2*Real.pi), F θ φ θ' φ')
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2*Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2*Real.pi), G θ φ θ' φ') := by
  apply intervalIntegral.integral_congr
  intro θ _
  apply intervalIntegral.integral_congr
  intro φ _
  apply intervalIntegral.integral_congr
  intro θ' _
  apply intervalIntegral.integral_congr
  intro φ' _
  exact h θ φ θ' φ'

-- combined family: regular cells then exceptional cells
def famOf {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ)) (i : Fin (m + e)) :
    Set (ℝ × ℝ) :=
  if h : i.val < m then cell ⟨i.val, h⟩ else exc ⟨i.val - m, by omega⟩

theorem famOf_castAdd {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (i : Fin m) : famOf cell exc (Fin.castAdd e i) = cell i := by
  unfold famOf
  have hv : (Fin.castAdd e i).val = i.val := by simp
  rw [dif_pos (by omega : (Fin.castAdd e i).val < m)]
  simp [hv]

theorem famOf_natAdd {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (j : Fin e) : famOf cell exc (Fin.natAdd m j) = exc j := by
  unfold famOf
  have hv : (Fin.natAdd m j).val = m + j.val := by simp
  rw [dif_neg (by omega : ¬ (Fin.natAdd m j).val < m)]
  simp [hv]

theorem famOf_meas {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (hc : ∀ i, MeasurableSet (cell i)) (he : ∀ i, MeasurableSet (exc i)) :
    ∀ i, MeasurableSet (famOf cell exc i) := by
  intro i
  unfold famOf
  split_ifs
  · exact hc _
  · exact he _

theorem famOf_disj {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (hd1 : Pairwise fun i j => Disjoint (cell i) (cell j))
    (hd2 : Pairwise fun i j => Disjoint (exc i) (exc j))
    (hd3 : ∀ i j, Disjoint (cell i) (exc j)) :
    Pairwise fun i j => Disjoint (famOf cell exc i) (famOf cell exc j) := by
  intro i j hij
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · have e1 : famOf cell exc i = cell ⟨i.val, hi⟩ := by unfold famOf; rw [dif_pos hi]
      have e2 : famOf cell exc j = cell ⟨j.val, hj⟩ := by unfold famOf; rw [dif_pos hj]
      rw [e1, e2]
      apply hd1
      intro hh
      apply hij
      ext
      have hv : (⟨i.val, hi⟩ : Fin m) = ⟨j.val, hj⟩ := hh
      have hv2 : (⟨i.val, hi⟩ : Fin m).val = (⟨j.val, hj⟩ : Fin m).val := congrArg Fin.val hv
      exact hv2
    · have e1 : famOf cell exc i = cell ⟨i.val, hi⟩ := by unfold famOf; rw [dif_pos hi]
      have e2 : famOf cell exc j = exc ⟨j.val - m, by omega⟩ := by unfold famOf; rw [dif_neg hj]
      rw [e1, e2]
      exact hd3 ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
  · by_cases hj : j.val < m
    · have e1 : famOf cell exc i = exc ⟨i.val - m, by omega⟩ := by unfold famOf; rw [dif_neg hi]
      have e2 : famOf cell exc j = cell ⟨j.val, hj⟩ := by unfold famOf; rw [dif_pos hj]
      rw [e1, e2]
      exact (hd3 ⟨j.val, hj⟩ ⟨i.val - m, by omega⟩).symm
    · have e1 : famOf cell exc i = exc ⟨i.val - m, by omega⟩ := by unfold famOf; rw [dif_neg hi]
      have e2 : famOf cell exc j = exc ⟨j.val - m, by omega⟩ := by unfold famOf; rw [dif_neg hj]
      rw [e1, e2]
      apply hd2
      intro hh
      apply hij
      ext
      have hv : (⟨i.val - m, _⟩ : Fin e).val = (⟨j.val - m, _⟩ : Fin e).val := congrArg Fin.val hh
      have hv2 : i.val - m = j.val - m := hv
      omega

theorem famOf_sum {m e : ℕ} {β : Type} [AddCommMonoid β]
    (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ)) (G : Set (ℝ × ℝ) → β) :
    (∑ i : Fin (m + e), G (famOf cell exc i)) = (∑ i : Fin m, G (cell i)) + (∑ j : Fin e, G (exc j)) := by
  have h0 : (∑ i : Fin (m + e), G (famOf cell exc i))
      = ∑ s : Fin m ⊕ Fin e, G (famOf cell exc (finSumFinEquiv s)) := by
    exact (Equiv.sum_comp finSumFinEquiv (fun i => G (famOf cell exc i))).symm
  have h1 : (∑ s : Fin m ⊕ Fin e, G (famOf cell exc (finSumFinEquiv s)))
      = (∑ i : Fin m, G (famOf cell exc (finSumFinEquiv (Sum.inl i))))
        + (∑ j : Fin e, G (famOf cell exc (finSumFinEquiv (Sum.inr j)))) :=
    Fintype.sum_sum_type _
  have h2 : (∑ i : Fin m, G (famOf cell exc (finSumFinEquiv (Sum.inl i)))) = ∑ i : Fin m, G (cell i) := by
    congr 1
    funext i
    congr 1
    rw [finSumFinEquiv_apply_left]
    exact famOf_castAdd cell exc i
  have h3 : (∑ j : Fin e, G (famOf cell exc (finSumFinEquiv (Sum.inr j)))) = ∑ j : Fin e, G (exc j) := by
    congr 1
    funext j
    congr 1
    rw [finSumFinEquiv_apply_right]
    exact famOf_natAdd cell exc j
  rw [h0, h1, h2, h3]
-- Phase 4-5 helpers: rotCell vs ROTINV form, family pairing, budget powers

theorem rotCell_eq_pre (δ s : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    SphereLib.Slepian.rotCell δ s U
      = {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
          {x : Fin 3 → ℝ | U.transpose *ᵥ x ∈ SphereLib.Slepian.refCell δ s}} := rfl

theorem rotCell_one (δ s : ℝ) :
    SphereLib.Slepian.rotCell δ s (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ SphereLib.Slepian.refCell δ s} := by
  ext p
  simp [SphereLib.Slepian.rotCell, Matrix.transpose_one, Matrix.one_mulVec]

theorem famOf_pair_iff {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (p q : ℝ × ℝ) :
    (∃ i, p ∈ famOf cell exc i ∧ q ∈ famOf cell exc i)
      ↔ (∃ i, p ∈ cell i ∧ q ∈ cell i) ∨ (∃ i, p ∈ exc i ∧ q ∈ exc i) := by
  constructor
  · intro h
    obtain ⟨i, hp, hq⟩ := h
    by_cases hi : i.val < m
    · left
      exact ⟨⟨i.val, hi⟩, by simpa [famOf, hi] using hp, by simpa [famOf, hi] using hq⟩
    · right
      exact ⟨⟨i.val - m, by omega⟩, by simpa [famOf, hi] using hp, by simpa [famOf, hi] using hq⟩
  · intro h
    rcases h with ⟨i, hp, hq⟩ | ⟨j, hp, hq⟩
    · exact ⟨Fin.castAdd e i, by rw [famOf_castAdd]; exact hp, by rw [famOf_castAdd]; exact hq⟩
    · exact ⟨Fin.natAdd m j, by rw [famOf_natAdd]; exact hp, by rw [famOf_natAdd]; exact hq⟩

-- key exponent budget in ℕ: (a+1)b^2 + b + 3 + 4b^2 <= 4 + 3b + 2(a b^2 - b) for a >= 5, b >= 1
theorem nat_budget (b a : ℕ) (hb : 1 ≤ b) (ha : 5 ≤ a) :
    (a + 1) * (b ^ 2) + b + 3 + 4 * b ^ 2 ≤ 4 + 3 * b + 2 * (a * (b ^ 2) - b) := by
  have h3 : 5 * b ^ 2 ≤ a * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) ha
  have h4 : b ≤ b ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
  have h5 : b ≤ a * b ^ 2 := by
    have := Nat.le_mul_of_pos_left (b ^ 2) (by omega : 0 < a)
    omega
  have h6 : (a + 1) * (b ^ 2) = a * b ^ 2 + b ^ 2 := by ring
  rw [h6]
  omega

-- 2^(E1) <= 2 * 2^(E2) when E1 <= 1 + E2
theorem two_pow_le_two_mul {e1 e2 : ℕ} (h : e1 ≤ 1 + e2) :
    (2:ℝ) ^ e1 ≤ 2 * (2:ℝ) ^ e2 := by
  have h1 : (2:ℝ) ^ e1 ≤ (2:ℝ) ^ (1 + e2) := two_pow_mono h
  have h2 : (2:ℝ) ^ (1 + e2) = 2 * (2:ℝ) ^ e2 := by
    have : (1 + e2 : ℕ) = e2 + 1 := by omega
    rw [this, pow_succ]
    ring
  linarith

theorem b8_budget (b : ℕ) (hb : 1 ≤ b) :
    ((b:ℝ) ^ 8) * (2:ℝ) ^ (3 * b + 3) ≤ 4 * (2:ℝ) ^ (4 * b ^ 2) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with hb0 | hbp
    · subst hb0
      norm_num
    · have hb1 : 1 ≤ b := Nat.succ_le_of_lt hbp
      have ih' : ((b:ℝ) ^ 8) * (2:ℝ) ^ (3 * b + 3) ≤ 4 * (2:ℝ) ^ (4 * b ^ 2) := ih hb1
      have hbl : (b:ℝ) + 1 ≤ 2 * b := by
        have hk : (1:ℝ) ≤ b := by exact_mod_cast hb1
        linarith
      have hbpow : ((b + 1 : ℕ) : ℝ) ^ 8 ≤ (2 * b) ^ 8 := by
        gcongr
        exact_mod_cast hbl
      have hexp2 : (3 * (b + 1) + 3 : ℕ) = (3 * b + 3) + 3 := by omega
      have hexp3 : (4 * (b + 1) ^ 2 : ℕ) = (4 * b ^ 2) + (8 * b + 4) := by ring_nf
      have h8 : ((b + 1 : ℕ) : ℝ) ^ 8 * (2:ℝ) ^ (3 * (b + 1) + 3)
          ≤ 256 * ((b:ℝ) ^ 8) * (8 * (2:ℝ) ^ (3 * b + 3)) := by
        rw [hexp2, pow_add]
        have e1 : ((b + 1 : ℕ) : ℝ) ^ 8 ≤ 256 * (b:ℝ) ^ 8 := by
          have h : (2 * b) ^ 8 = 256 * (b:ℝ) ^ 8 := by
            rw [mul_pow]
            norm_num
          rw [← h]
          exact hbpow
        have e2 : (2:ℝ) ^ ((3 * b + 3) + 3) = (2:ℝ) ^ (3 * b + 3) * (2:ℝ) ^ 3 := by rw [pow_add]
        nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (3 * b + 3),
          pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 3,
          mul_nonneg (by norm_num : (0:ℝ) ≤ 256) (pow_nonneg (by norm_num : (0:ℝ) ≤ (b:ℝ)) 8)]
      have h9 : (2:ℝ) ^ (4 * (b + 1) ^ 2) = (2:ℝ) ^ (4 * b ^ 2) * (2:ℝ) ^ (8 * b + 4) := by
        rw [hexp3, pow_add]
      have h10 : (4:ℝ) * (2:ℝ) ^ (4 * (b + 1) ^ 2)
          = 4 * (2:ℝ) ^ (4 * b ^ 2) * (2:ℝ) ^ (8 * b + 4) := by
        rw [h9]; ring
      have h11 : (8 * b + 4 : ℕ) ≥ 11 := by omega
      have h12 : (2048:ℝ) ≤ (2:ℝ) ^ (8 * b + 4) := by
        have hmono := two_pow_mono h11
        have h : (2:ℝ) ^ 11 = 2048 := by norm_num
        rw [h] at hmono
        exact hmono
      have h13 : 256 * ((b:ℝ) ^ 8) * (8 * (2:ℝ) ^ (3 * b + 3))
          = 2048 * (((b:ℝ) ^ 8) * (2:ℝ) ^ (3 * b + 3)) := by ring
      have h14 : (2048:ℝ) * (4 * (2:ℝ) ^ (4 * b ^ 2)) = 8192 * (2:ℝ) ^ (4 * b ^ 2) := by ring
      have h15 : (8192:ℝ) * (2:ℝ) ^ (4 * b ^ 2) = 4 * (2:ℝ) ^ (4 * b ^ 2) * 2048 := by ring
      have h16 : 4 * (2:ℝ) ^ (4 * b ^ 2) * (2:ℝ) ^ (8 * b + 4) = 4 * (2:ℝ) ^ (4 * (b + 1) ^ 2) := by
        rw [h9]
        ring
      calc ((b + 1 : ℕ) : ℝ) ^ 8 * (2:ℝ) ^ (3 * (b + 1) + 3)
          ≤ 256 * ((b:ℝ) ^ 8) * (8 * (2:ℝ) ^ (3 * b + 3)) := h8
        _ = 2048 * (((b:ℝ) ^ 8) * (2:ℝ) ^ (3 * b + 3)) := h13
        _ ≤ 2048 * (4 * (2:ℝ) ^ (4 * b ^ 2)) := mul_le_mul_of_nonneg_left ih' (by norm_num)
        _ = 8192 * (2:ℝ) ^ (4 * b ^ 2) := h14
        _ = 4 * (2:ℝ) ^ (4 * b ^ 2) * 2048 := h15
        _ ≤ 4 * (2:ℝ) ^ (4 * b ^ 2) * (2:ℝ) ^ (8 * b + 4) :=
            mul_le_mul_of_nonneg_left h12 (by
              exact mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
                (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (4 * b ^ 2)))
        _ = 4 * (2:ℝ) ^ (4 * (b + 1) ^ 2) := h16
-- Phase 5: per-cell replacement (MASKTN + ROTINV)

theorem regular_cell_err (L n a : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (hn : 1 ≤ n)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (Z : ℝ)
    (hd : SphereLib.Slepian.regionArea (symmDiff A (SphereLib.Slepian.rotCell δ 1 U))
        + SphereLib.Slepian.regionArea (symmDiff B (SphereLib.Slepian.rotCell δ (-1) U)) ≤ Z) :
    |(((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram B L *
        SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram A L) ^ n).trace.re
       - tkMu δ L a n)|
      ≤ ((n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0), (2 * (l:ℝ) + 1)) * Z)
        / (4 * Real.pi) := by
  classical
  have hro : MeasurableSet (SphereLib.Slepian.rotCell δ 1 U) :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas δ 1
  have hro' : MeasurableSet (SphereLib.Slepian.rotCell δ (-1) U) :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas δ (-1)
  have hf : ∀ l, 0 ≤ stRamp L a l ∧ stRamp L a l ≤ 1 := fun l =>
    ⟨stRamp_nonneg L a l, stRamp_le_one L a l⟩
  have hmask := SphereLib.Internal.Region.MaskedTraceMomentBound.main
    A (SphereLib.Slepian.rotCell δ 1 U) B (SphereLib.Slepian.rotCell δ (-1) U) L n (stRamp L a)
    hA hro hB hro' hf
  have hE1 : MeasurableSet (SphereLib.Slepian.refCell δ (-1)) :=
    SphereLib.Internal.Region.CapSliverCrossingBound.cs_ref_meas δ (-1) hδ hδπ (by norm_num)
  have hE2 : MeasurableSet (SphereLib.Slepian.refCell δ 1) :=
    SphereLib.Internal.Region.CapSliverCrossingBound.cs_ref_meas δ 1 hδ hδπ (by norm_num)
  have hrot := SphereLib.Internal.Region.RegionRotationInvariance.main
    (SphereLib.Slepian.refCell δ (-1)) (SphereLib.Slepian.refCell δ 1) U L n (stRamp L a)
    hE1 hE2 hU
  set T1 : ℂ := ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram B L *
        SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram A L) ^ n).trace
  set T2 : ℂ := ((SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (SphereLib.Slepian.rotCell δ (-1) U) L
        * SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (SphereLib.Slepian.rotCell δ 1 U) L) ^ n).trace
  have hrot' : T2 = ((SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (SphereLib.Slepian.rotCell δ (-1)
            (1 : Matrix (Fin 3) (Fin 3) ℝ)) L
        * SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (SphereLib.Slepian.rotCell δ 1
            (1 : Matrix (Fin 3) (Fin 3) ℝ)) L) ^ n).trace := by
    change ((SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (SphereLib.Slepian.rotCell δ (-1) U) L
        * SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (SphereLib.Slepian.rotCell δ 1 U) L) ^ n).trace = _
    rw [rotCell_eq_pre δ (-1) U, rotCell_eq_pre δ 1 U]
    rw [rotCell_one δ (-1), rotCell_one δ 1]
    exact hrot
  have hle : ‖T1 - T2‖
      ≤ ((n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0), (2 * (l:ℝ) + 1)) * Z)
        / (4 * Real.pi) := by
    refine le_trans hmask ?_
    have hnn : (0:ℝ) ≤ (n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0),
        (2 * (l:ℝ) + 1)) :=
      mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ => by positivity)
    have h1 : (n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0),
        (2 * (l:ℝ) + 1)) * (SphereLib.Slepian.regionArea (symmDiff A (SphereLib.Slepian.rotCell δ 1 U))
        + SphereLib.Slepian.regionArea (symmDiff B (SphereLib.Slepian.rotCell δ (-1) U)))
        ≤ (n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0),
        (2 * (l:ℝ) + 1)) * Z := mul_le_mul_of_nonneg_left hd hnn
    exact div_le_div_of_nonneg_right h1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) Real.pi_nonneg)
  have hkey : |T1.re - tkMu δ L a n| = |(T1 - T2).re| := by
    rw [Complex.sub_re, hrot']
    rfl
  rw [hkey]
  exact le_trans (RCLike.abs_re_le_norm (T1 - T2)) hle

theorem exc_cell_err (L n a : ℕ) (hn : 1 ≤ n) (X E : Set (ℝ × ℝ)) (hX : MeasurableSet X)
    (hE : MeasurableSet E) (Z : ℝ) (hd : SphereLib.Slepian.regionArea E ≤ Z) :
    |(((SphereLib.Slepian.degreeMultiplier L (stRamp L a) *
        SphereLib.Slepian.regionGram (Xᶜ ∩ E) L *
        SphereLib.Slepian.degreeMultiplier L (stRamp L a) *
        SphereLib.Slepian.regionGram (X ∩ E) L) ^ n).trace.re)|
      ≤ ((n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0), (2 * (l:ℝ) + 1))
        * (2 * Z)) / (4 * Real.pi) := by
  classical
  have hXc : MeasurableSet Xᶜ := hX.compl
  have hI : MeasurableSet (X ∩ E) := hX.inter hE
  have hO : MeasurableSet (Xᶜ ∩ E) := hXc.inter hE
  have hE1 : MeasurableSet (∅ : Set (ℝ × ℝ)) := MeasurableSet.empty
  have hf : ∀ l, 0 ≤ stRamp L a l ∧ stRamp L a l ≤ 1 := fun l =>
    ⟨stRamp_nonneg L a l, stRamp_le_one L a l⟩
  have hmask := SphereLib.Internal.Region.MaskedTraceMomentBound.main
    (X ∩ E) (∅ : Set (ℝ × ℝ)) (Xᶜ ∩ E) (∅ : Set (ℝ × ℝ)) L n (stRamp L a)
    hI hE1 hO hE1 hf
  have hsd1 : symmDiff (X ∩ E) (∅ : Set (ℝ × ℝ)) = X ∩ E := by
    ext p
    simp [symmDiff]
  have hsd2 : symmDiff (Xᶜ ∩ E) (∅ : Set (ℝ × ℝ)) = Xᶜ ∩ E := by
    ext p
    simp [symmDiff]
  have hsub1 : X ∩ E ⊆ E := by intro p hp; exact hp.2
  have hsub2 : Xᶜ ∩ E ⊆ E := by intro p hp; exact hp.2
  have hz1 : SphereLib.Slepian.regionArea (X ∩ E) ≤ Z :=
    le_trans (SphereLib.Internal.Region.SeparatedUnionCellCondition.uc_area_mono hI hE hsub1) hd
  have hz2 : SphereLib.Slepian.regionArea (Xᶜ ∩ E) ≤ Z :=
    le_trans (SphereLib.Internal.Region.SeparatedUnionCellCondition.uc_area_mono hO hE hsub2) hd
  have hzero : ((SphereLib.Slepian.degreeMultiplier L (stRamp L a)
      * SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L
      * SphereLib.Slepian.degreeMultiplier L (stRamp L a)
      * SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L) ^ n).trace = 0 := by
    rw [SphereLib.Internal.Region.CutoffPinchMomentBound.cpGramEmpty L]
    have h : (SphereLib.Slepian.degreeMultiplier L (stRamp L a) * 0
        * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * 0) = 0 := by
      simp [mul_zero, zero_mul]
    rw [h, zero_pow (by omega : n ≠ 0)]
    simp
  set T : ℂ := ((SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (Xᶜ ∩ E) L
        * SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (X ∩ E) L) ^ n).trace
  set T0 : ℂ := ((SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L
        * SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        * SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L) ^ n).trace
  have hle : ‖T - T0‖
      ≤ ((n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0), (2 * (l:ℝ) + 1))
        * (2 * Z)) / (4 * Real.pi) := by
    refine le_trans hmask ?_
    rw [hsd1, hsd2]
    have hnn : (0:ℝ) ≤ (n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0),
        (2 * (l:ℝ) + 1)) :=
      mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ => by positivity)
    have h1 : (n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0),
        (2 * (l:ℝ) + 1)) * (SphereLib.Slepian.regionArea (X ∩ E) + SphereLib.Slepian.regionArea (Xᶜ ∩ E))
        ≤ (n:ℝ) * (∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0),
        (2 * (l:ℝ) + 1)) * (2 * Z) := by
      apply mul_le_mul_of_nonneg_left _ hnn
      linarith
    exact div_le_div_of_nonneg_right h1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) Real.pi_nonneg)
  have hkey : |T.re| = |(T - T0).re| := by
    have hT0 : T0 = 0 := hzero
    rw [Complex.sub_re, hT0]
    simp
  rw [hkey]
  exact le_trans (RCLike.abs_re_le_norm (T - T0)) hle
-- main assembly

theorem sq_le_two_pow (b : ℕ) (hb : 1 ≤ b) : ((b:ℝ) ^ 2) ≤ (2:ℝ) ^ (3 * b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with hb0 | hbp
    · subst hb0
      norm_num
    · have hb1 : 1 ≤ b := Nat.succ_le_of_lt hbp
      have ih' : ((b:ℝ) ^ 2) ≤ (2:ℝ) ^ (3 * b) := ih hb1
      have h1 : ((b + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * b) ^ 2 := by
        gcongr
        have : (1:ℝ) ≤ b := by exact_mod_cast hb1
        push_cast at *
        linarith
      have h2 : (2 * (b:ℝ)) ^ 2 = 4 * (b:ℝ) ^ 2 := by ring
      have h3 : (2:ℝ) ^ (3 * (b + 1)) = 8 * (2:ℝ) ^ (3 * b) := by
        have : (3 * (b + 1) : ℕ) = 3 * b + 3 := by omega
        rw [this, pow_add]
        ring
      rw [h3]
      nlinarith [ih', pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (3 * b)]

theorem stB_ge_of_le (B : ℕ) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → B ≤ stB L := by
  refine ⟨⌈Real.exp ((2:ℝ) ^ B)⌉₊, ?_⟩
  intro L hL
  by_cases hb : B = 0
  · subst hb
    exact Nat.zero_le _
  · have hB1 : 1 ≤ B := by omega
    have hL1 : (Real.exp ((2:ℝ) ^ B)) ≤ (L : ℝ) := by
      have h1 : Real.exp ((2:ℝ) ^ B) ≤ (⌈Real.exp ((2:ℝ) ^ B)⌉₊ : ℝ) := by
        exact_mod_cast (Nat.le_ceil _)
      have h2 : (⌈Real.exp ((2:ℝ) ^ B)⌉₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      exact le_trans h1 h2
    have hlogL : ((2:ℝ) ^ B) ≤ Real.log (L : ℝ) := by
      have h1 : Real.log (Real.exp ((2:ℝ) ^ B)) = (2:ℝ) ^ B := Real.log_exp _
      have h2 : Real.log (Real.exp ((2:ℝ) ^ B)) ≤ Real.log (L : ℝ) :=
        Real.log_le_log (Real.exp_pos _) hL1
      linarith
    have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hinner : ((B:ℝ) * Real.log 2) ≤ Real.log (Real.log (L : ℝ)) := by
      have h1 : Real.log ((2:ℝ) ^ B) = ((B:ℝ)) * Real.log 2 := by
        exact Real.log_pow _ _
      have h2 : 0 < Real.log (L : ℝ) := lt_of_lt_of_le (by positivity : (0:ℝ) < (2:ℝ) ^ B) hlogL
      have h3 : Real.log ((2:ℝ) ^ B) ≤ Real.log (Real.log (L : ℝ)) :=
        Real.log_le_log (by positivity : 0 < (2:ℝ) ^ B) hlogL
      linarith
    have hlogb : ((B:ℝ)) ≤ Real.logb 2 (Real.log (L : ℝ)) := by
      have h1 : Real.logb 2 (Real.log (L : ℝ)) = Real.log (Real.log (L : ℝ)) / Real.log 2 :=
        (Real.log_div_log).symm
      rw [h1]
      have h2 : ((B:ℝ)) = ((B:ℝ) * Real.log 2) / Real.log 2 :=
        (mul_div_cancel_right₀ (B:ℝ) (ne_of_gt hlog2)).symm
      rw [h2]
      exact div_le_div_of_nonneg_right hinner (le_of_lt hlog2)
    have hsq : ((B:ℝ)) ≤ (Real.logb 2 (Real.log (L : ℝ))) ^ 2 := by
      have h1 : (Real.logb 2 (Real.log (L : ℝ))) ^ 2 ≥ ((B:ℝ)) ^ 2 := by nlinarith [hlogb]
      have h2 : ((B:ℝ)) ≤ ((B:ℝ)) ^ 2 := by
        have : (1:ℝ) ≤ B := by exact_mod_cast hB1
        nlinarith
      linarith
    have hceil : (B:ℝ) ≤ (⌈(Real.logb 2 (Real.log L)) ^ 2⌉₊ : ℝ) := by
      have h1 : (Real.logb 2 (Real.log (L : ℝ))) ^ 2 ≤ (⌈(Real.logb 2 (Real.log L)) ^ 2⌉₊ : ℝ) := by
        exact_mod_cast (Nat.le_ceil _)
      exact le_trans hsq h1
    have hnat : B ≤ ⌈(Real.logb 2 (Real.log L)) ^ 2⌉₊ := Nat.cast_le.mp hceil
    show B ≤ max 1 ⌈(Real.logb 2 (Real.log L)) ^ 2⌉₊
    exact le_trans hnat (le_max_right _ _)

theorem delta_le (L a : ℕ) (ha : 5 ≤ a) : tkDelta L a ≤ 1 / (2:ℝ) ^ (stB L) := by
  have hb1 : 1 ≤ stB L := stB_ge_one L
  have hM : (stM L : ℕ) = (stB L) ^ 2 := stM_eq L
  have hex : (4 * (stB L) ^ 2 : ℕ) ≤ a * stM L - stB L := by
    rw [hM]
    have h1 : 5 * (stB L) ^ 2 ≤ a * (stB L) ^ 2 := Nat.mul_le_mul_right ((stB L) ^ 2) ha
    have h2 : (stB L) ≤ (stB L) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    omega
  have hA : (0:ℝ) < (2:ℝ) ^ (4 * (stB L) ^ 2) := by positivity
  have hB : (2:ℝ) ^ (4 * (stB L) ^ 2) ≤ (2:ℝ) ^ (a * stM L - stB L) := two_pow_mono hex
  have hC : (0:ℝ) ≤ (stM L : ℝ) := Nat.cast_nonneg _
  have step1 : tkDelta L a ≤ (stM L : ℝ) / (2:ℝ) ^ (4 * (stB L) ^ 2) := by
    unfold tkDelta
    exact div_le_div_of_nonneg_left hC hA hB
  have step2 : (stM L : ℝ) ≤ (2:ℝ) ^ (3 * stB L) := by
    have e1 : (stM L : ℝ) = ((stB L : ℕ) : ℝ) ^ 2 := by exact_mod_cast hM
    rw [e1]
    exact sq_le_two_pow (stB L) hb1
  have step3 : (stM L : ℝ) / (2:ℝ) ^ (4 * (stB L) ^ 2) ≤ 1 / (2:ℝ) ^ (stB L) := by
    have hz1 : (0:ℝ) < (2:ℝ) ^ (4 * (stB L) ^ 2) := by positivity
    have hz2 : (0:ℝ) < (2:ℝ) ^ (stB L) := by positivity
    rw [div_le_div_iff₀ hz1 hz2, one_mul]
    have h3b : (3 * stB L + stB L : ℕ) ≤ 4 * (stB L) ^ 2 := by
      have h : (stB L) ≤ (stB L) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
      omega
    have a1 : (stM L : ℝ) * (2:ℝ) ^ (stB L) ≤ (2:ℝ) ^ (3 * stB L) * (2:ℝ) ^ (stB L) :=
      mul_le_mul_of_nonneg_right step2 (by positivity)
    have a2 : (2:ℝ) ^ (3 * stB L) * (2:ℝ) ^ (stB L) = (2:ℝ) ^ (3 * stB L + stB L) := by rw [← pow_add]
    have a3 : (2:ℝ) ^ (3 * stB L + stB L) ≤ (2:ℝ) ^ (4 * (stB L) ^ 2) := two_pow_mono h3b
    calc (stM L : ℝ) * (2:ℝ) ^ (stB L) ≤ (2:ℝ) ^ (3 * stB L) * (2:ℝ) ^ (stB L) := a1
      _ = (2:ℝ) ^ (3 * stB L + stB L) := a2
      _ ≤ (2:ℝ) ^ (4 * (stB L) ^ 2) := a3
  exact le_trans step1 step3
/-- LEAF (open): the analytic core — pinch at delta = tkDelta L a (CUTPINCH + BLOCKWEIGHT
discarded-pair budget), per-cell replacement (MASKTN + ROTINV via regular_cell_err /
exc_cell_err), the family sum split, and the numeric budget (nat_budget / b8_budget /
pow_two_budget / delta_le).  NOT proved here. -/
-- helpers for the pinch chain: kernel continuity/boundedness, support count, complex re-sums

theorem kOf_continuous (L : ℕ) (f : ℕ → ℝ) : Continuous (fun x => kOf L f x) := by
  unfold kOf
  have key : ∀ s : Finset ℕ,
      Continuous (fun x : ℝ => ∑ l ∈ s, (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l *
        (SphereLib.Slepian.legendrePoly l).eval x) := by
    intro s
    induction s using Finset.induction with
    | empty => exact continuous_const
    | insert l s hl ih =>
      have h1 : Continuous (fun x : ℝ => (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l *
          (SphereLib.Slepian.legendrePoly l).eval x) :=
        (continuous_const.mul continuous_const).mul (Polynomial.continuous _)
      have h2 := h1.add ih
      have heq : (fun x : ℝ => ∑ l ∈ insert l s, (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l *
          (SphereLib.Slepian.legendrePoly l).eval x)
          = (fun x : ℝ => (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l *
            (SphereLib.Slepian.legendrePoly l).eval x
            + ∑ l ∈ s, (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l *
          (SphereLib.Slepian.legendrePoly l).eval x) := by
        funext x
        exact Finset.sum_insert hl
      rw [heq]
      have heq2 : (fun x : ℝ => (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l *
          (SphereLib.Slepian.legendrePoly l).eval x
          + ∑ l ∈ s, (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l *
          (SphereLib.Slepian.legendrePoly l).eval x)
          = (fun x : ℝ => (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l *
            (SphereLib.Slepian.legendrePoly l).eval x)
            + (fun x : ℝ => ∑ l ∈ s, (2 * (l:ℝ) + 1) / (4 * Real.pi) * f l *
          (SphereLib.Slepian.legendrePoly l).eval x) := rfl
      rw [heq2]
      exact h2
  exact key _

theorem kOf_measurable (L : ℕ) (f : ℕ → ℝ) : Measurable (fun u : ℝ => kOf L f (Real.cos u) ^ 2) := by
  have h1 : Measurable (fun u : ℝ => kOf L f (Real.cos u)) :=
    (kOf_continuous L f).comp Real.continuous_cos |>.measurable
  have h2 : Measurable (fun u : ℝ => kOf L f (Real.cos u) * kOf L f (Real.cos u)) := h1.mul h1
  have h3 : (fun u : ℝ => kOf L f (Real.cos u) ^ 2)
      = fun u : ℝ => kOf L f (Real.cos u) * kOf L f (Real.cos u) := by
    funext u
    ring
  rw [h3]
  exact h2

theorem kOf_bounded (L : ℕ) (f : ℕ → ℝ) : ∃ B : ℝ, ∀ u : ℝ, (kOf L f (Real.cos u)) ^ 2 ≤ B := by
  have hterm : ∀ l : ℕ, ∃ Bb : ℝ, 0 ≤ Bb ∧ ∀ x ∈ Set.Icc (-1:ℝ) 1,
      |(SphereLib.Slepian.legendrePoly l).eval x| ≤ Bb := by
    intro l
    have hc : ContinuousOn (fun x : ℝ => |(SphereLib.Slepian.legendrePoly l).eval x|)
        (Set.Icc (-1:ℝ) 1) := (Polynomial.continuous (SphereLib.Slepian.legendrePoly l)).continuousOn.abs
    obtain ⟨x₀, hx₀, hmax⟩ := IsCompact.exists_isMaxOn isCompact_Icc
      (Set.nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) hc
    exact ⟨|(SphereLib.Slepian.legendrePoly l).eval x₀|, abs_nonneg _, fun x hx => hmax hx⟩
  choose B hB0 hB using hterm
  have hS : (0:ℝ) ≤ ∑ l ∈ Finset.range (L + 1),
      |(2 * (l:ℝ) + 1) / (4 * Real.pi) * f l| * B l := by
    apply Finset.sum_nonneg
    intro l _
    exact mul_nonneg (abs_nonneg _) (hB0 l)
  refine ⟨(∑ l ∈ Finset.range (L + 1), |(2 * (l:ℝ) + 1) / (4 * Real.pi) * f l| * B l) ^ 2, ?_⟩
  intro u
  have hcos : Real.cos u ∈ Set.Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos u, Real.cos_le_one u⟩
  have hle : |kOf L f (Real.cos u)|
      ≤ ∑ l ∈ Finset.range (L + 1), |(2 * (l:ℝ) + 1) / (4 * Real.pi) * f l| * B l := by
    unfold kOf
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun l _ => ?_)
    have h1 : |(2 * (l:ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval (Real.cos u)|
        = |(2 * (l:ℝ) + 1) / (4 * Real.pi) * f l| * |(SphereLib.Slepian.legendrePoly l).eval (Real.cos u)| := by
      rw [abs_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hB l (Real.cos u) hcos) (abs_nonneg _)
  have habs : |∑ l ∈ Finset.range (L + 1), |(2 * (l:ℝ) + 1) / (4 * Real.pi) * f l| * B l|
      = ∑ l ∈ Finset.range (L + 1), |(2 * (l:ℝ) + 1) / (4 * Real.pi) * f l| * B l :=
    abs_of_nonneg hS
  exact sq_le_sq.mpr (le_trans hle (le_of_eq habs.symm))

theorem geom_two (N : ℕ) : (∑ j ∈ Finset.range N, (2:ℕ) ^ j) = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
    omega

theorem geom_two_shift (N : ℕ) : (∑ j ∈ Finset.range N, (2:ℕ) ^ (j + 1)) = 2 ^ (N + 1) - 2 := by
  have h : (∑ j ∈ Finset.range N, (2:ℕ) ^ (j + 1)) = 2 * ∑ j ∈ Finset.range N, (2:ℕ) ^ j := by
    have : ∀ j ∈ Finset.range N, (2:ℕ) ^ (j + 1) = 2 * (2:ℕ) ^ j := by
      intro j _
      rw [pow_succ]
      ring
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl this
  rw [h, geom_two, pow_succ]
  have h1 : 0 < 2 ^ N := Nat.pow_pos (by norm_num : 0 < 2)
  omega

theorem re_finsum {ι : Type} [Fintype ι] (g : ι → ℂ) :
    (∑ i : ι, g i).re = ∑ i : ι, (g i).re := by
  have hadd : ∀ a b : ℂ, Complex.re (a + b) = Complex.re a + Complex.re b := fun a b =>
    Complex.add_re a b
  exact map_sum (AddMonoidHom.mk' Complex.re hadd) g Finset.univ

theorem stRamp_support_bound (L a : ℕ) (ha : 5 ≤ a) (hq : a + 1 < stQ L) :
    ((Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0)).card
      ≤ 2 ^ ((a + 1) * stM L + stB L + 3) := by
  set j₁ := (a + 1) * stM L + stB L with hj₁
  have hsub : ((Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0)) ⊆
      (Finset.range (j₁ + 1)).biUnion
        (fun j => (Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl
    have hsum := stRamp_as_sum L a l ha hq
    have hne : (∑ j ∈ Finset.Ico (a * stM L - stB L) ((a + 1) * stM L + stB L + 1),
        tOf L a j * SphereLib.Slepian.shellWeight L j l) ≠ 0 := by
      rw [← hsum]
      exact hl.2
    obtain ⟨j, hj, hjn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hj₁ : j ≤ j₁ := by simp only [Finset.mem_Ico] at hj; omega
    refine Finset.mem_biUnion.mpr ⟨j, by simp [Finset.mem_range]; omega, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl.1, ?_⟩
    rcases Classical.em (SphereLib.Slepian.shellWeight L j l = 0) with hz | hnz
    · rw [hz, mul_zero] at hjn
      exact absurd rfl hjn
    · exact hnz
  have hcard : ((Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0)).card
      ≤ ((Finset.range (j₁ + 1)).biUnion
        (fun j => (Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0))).card :=
    Finset.card_le_card hsub
  have hbi : ((Finset.range (j₁ + 1)).biUnion
        (fun j => (Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0))).card
      ≤ ∑ j ∈ Finset.range (j₁ + 1),
        ((Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)).card :=
    Finset.card_biUnion_le
  have heach : ∀ j ∈ Finset.range (j₁ + 1),
      ((Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)).card ≤ 2 ^ (j + 1) :=
    fun j _ => SphereLib.Internal.Crossing.ShellMomentMassBound.sm_shellw_card L j
  have hsum : (∑ j ∈ Finset.range (j₁ + 1),
      ((Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)).card)
      ≤ ∑ j ∈ Finset.range (j₁ + 1), (2:ℕ) ^ (j + 1) :=
    Finset.sum_le_sum heach
  have hgeo : (∑ j ∈ Finset.range (j₁ + 1), (2:ℕ) ^ (j + 1)) = 2 ^ (j₁ + 2) - 2 :=
    geom_two_shift (j₁ + 1)
  have hfin : (2:ℕ) ^ (j₁ + 2) - 2 ≤ 2 ^ (j₁ + 3) :=
    le_trans (Nat.sub_le (2 ^ (j₁ + 2)) 2)
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ (j₁ + 2)))
  calc ((Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0)).card
      ≤ ((Finset.range (j₁ + 1)).biUnion
        (fun j => (Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0))).card := hcard
    _ ≤ ∑ j ∈ Finset.range (j₁ + 1),
        ((Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)).card := hbi
    _ ≤ ∑ j ∈ Finset.range (j₁ + 1), (2:ℕ) ^ (j + 1) := hsum
    _ = 2 ^ (j₁ + 2) - 2 := hgeo
    _ ≤ 2 ^ (j₁ + 3) := hfin

-- tk_gap: the full pinch chain (CUTPINCH + discarded clause + per-cell + budget)

theorem re_mul_sum {m : ℕ} (t : Fin m → ℂ) : ((∑ i, t i) : ℂ).re = ∑ i, (t i).re :=
  re_finsum t

theorem tk_gap (X : Set (ℝ × ℝ)) (PX κ τ C : ℝ) (n : ℕ)
    (hX : MeasurableSet X) (hPX : 0 < PX) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hcc : SphereLib.Slepian.cellCondition X PX κ τ C) (hn : 1 ≤ n) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ L₀ : ℕ, ∀ L a : ℕ, L₀ ≤ L → stRet L a → a < stQ L →
      ∃ m : ℕ, |(m : ℝ) - PX / tkDelta L a| ≤ C ∧
        |stMom X L n (stRamp L a) - (m : ℝ) * tkMu (tkDelta L a) L a n|
          ≤ K₁ * (((L : ℝ) + 1) / (stM L : ℝ)) := by
  classical
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / τ)
  have h2B : (1:ℝ) / (2:ℝ) ^ (max N0 1) < τ := by
    have h1 : (1 / τ : ℝ) < (N0:ℝ) := hN0
    have h2 : (N0:ℝ) ≤ ((max N0 1 : ℕ) : ℝ) := by exact_mod_cast (le_max_left _ _)
    have h4 : ((max N0 1 : ℕ) : ℝ) ≤ (2:ℝ) ^ (max N0 1) := by
      have := two_pow_succ_le (max N0 1)
      have h : (0:ℝ) ≤ ((max N0 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h5 : (1:ℝ) < τ * (2:ℝ) ^ (max N0 1) := by
      have h6 : (1:ℝ) < τ * (N0:ℝ) := by
        have := (div_lt_iff₀ hτ).mp h1
        nlinarith
      nlinarith [h2, h4, le_of_lt hτ]
    have h6 : (1:ℝ) / (2:ℝ) ^ (max N0 1) < τ ↔ (1:ℝ) < τ * (2:ℝ) ^ (max N0 1) :=
      div_lt_iff₀ (by positivity : (0:ℝ) < (2:ℝ) ^ (max N0 1))
    exact h6.mpr h5
  obtain ⟨L1, hL1⟩ := stB_ge_of_le (max N0 1)
  refine ⟨(n:ℝ) * (2 * n - 1) * C * PX * bwC
      + (n:ℝ) * C * |κ| * (PX + C) / (2 * Real.pi) + (n:ℝ) * C * C / Real.pi, ?_, L1, ?_⟩
  · have hn1 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have hn2 : (0:ℝ) ≤ 2 * (n:ℝ) - 1 := by
      have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      nlinarith
    have hpos : (0:ℝ) ≤ PX := le_of_lt hPX
    have hbw : (0:ℝ) ≤ bwC := bwC_nonneg
    have h1 : (0:ℝ) ≤ (n:ℝ) * (2 * n - 1) * C * PX * bwC :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn1 hn2) hC) hpos) hbw
    have h3 : (0:ℝ) ≤ (n:ℝ) * C * |κ| * (PX + C) / (2 * Real.pi) := by
      have h4 : (0:ℝ) ≤ PX + C := by nlinarith
      have h5 : (0:ℝ) ≤ (n:ℝ) * C * |κ| := mul_nonneg (mul_nonneg hn1 hC) (abs_nonneg κ)
      have h6 : (0:ℝ) < 2 * Real.pi := by nlinarith [Real.pi_pos]
      exact div_nonneg (mul_nonneg h5 h4) (le_of_lt h6)
    have h4 : (0:ℝ) ≤ (n:ℝ) * C * C / Real.pi := by
      have h5 : (0:ℝ) ≤ (n:ℝ) * C * C := mul_nonneg (mul_nonneg hn1 hC) hC
      exact div_nonneg h5 (le_of_lt Real.pi_pos)
    nlinarith
  intro L a hL hret hlt
  have ha : 5 ≤ a := hret.1
  have hq1 : a + 1 < stQ L := stQ_succ_lt L a hret
  have hδ0 : 0 < tkDelta L a := by
    have hM : (0:ℝ) < (stM L : ℝ) := by exact_mod_cast stM_pos L
    unfold tkDelta
    exact div_pos hM (by positivity)
  have hδτ : tkDelta L a < τ := by
    have h1 : tkDelta L a ≤ 1 / (2:ℝ) ^ (stB L) := delta_le L a ha
    have h2 : (1:ℝ) / (2:ℝ) ^ (stB L) ≤ 1 / (2:ℝ) ^ (max N0 1) := by
      have hp : (0:ℝ) < (2:ℝ) ^ (max N0 1) := by positivity
      have hq : (0:ℝ) < (2:ℝ) ^ (stB L) := by positivity
      have hle : (2:ℝ) ^ (max N0 1) ≤ (2:ℝ) ^ (stB L) := two_pow_mono (hL1 L hL)
      rw [div_le_div_iff₀ hq hp, one_mul, one_mul]
      exact hle
    exact lt_of_le_of_lt (le_trans h1 h2) h2B
  have hδ1 : tkDelta L a ≤ 1 := by
    have h1 : tkDelta L a ≤ 1 / (2:ℝ) ^ (stB L) := delta_le L a ha
    have h2 : (1:ℝ) / (2:ℝ) ^ (stB L) ≤ 1 := by
      have h3 : (1:ℝ) ≤ (2:ℝ) ^ (stB L) := by
        have := two_pow_succ_le (stB L)
        have h4 : (0:ℝ) ≤ ((stB L : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      rw [div_le_one (by positivity : (0:ℝ) < (2:ℝ) ^ (stB L))]
      exact h3
    exact le_trans h1 h2
  have hδπ : tkDelta L a < Real.pi / 2 := by
    have := Real.pi_gt_three
    linarith
  have hg_meas : Measurable (fun u : ℝ => kOf L (stRamp L a) (Real.cos u) ^ 2) :=
    kOf_measurable L (stRamp L a)
  have hg_nonneg : ∀ u : ℝ, 0 ≤ kOf L (stRamp L a) (Real.cos u) ^ 2 := fun u => sq_nonneg _
  have hg_bdd : ∃ Bb : ℝ, ∀ u : ℝ, kOf L (stRamp L a) (Real.cos u) ^ 2 ≤ Bb :=
    kOf_bounded L (stRamp L a)
  obtain ⟨m, e, cell, U, exc, hcm, hce, hcd1, hcd2, hcd3, hU, hmcount, hecount, hexcA, hreg, hdisc⟩ :=
    hcc (tkDelta L a) hδ0 hδτ (fun u : ℝ => kOf L (stRamp L a) (Real.cos u) ^ 2)
      hg_meas hg_nonneg hg_bdd
  refine ⟨m, hmcount, ?_⟩
  set D : ℝ := ∑ l ∈ (Finset.range (L + 1)).filter (fun l => stRamp L a l ≠ 0), (2 * (l:ℝ) + 1) with hD
  -- kernel integral bound (BLOCKWEIGHT at j0)
  have hker := kernel_bound L a hret ha
  -- CUTPINCH to the combined family
  have hf : ∀ l, 0 ≤ stRamp L a l ∧ stRamp L a l ≤ 1 := fun l =>
    ⟨stRamp_nonneg L a l, stRamp_le_one L a l⟩
  have hXc : MeasurableSet Xᶜ := hX.compl
  have hcut := SphereLib.Internal.Region.CutoffPinchMomentBound.main X Xᶜ L n (m + e)
    (stRamp L a) (famOf cell exc) hX hXc (famOf_meas cell exc hcm hce)
    (famOf_disj cell exc hcd1 hcd2 hcd3) hf hn
  -- pointwise identification of the two error integrals
  have hpoint : ∀ θ φ θ' φ',
      X.indicator (fun _ => (1:ℝ)) (θ, φ) * Xᶜ.indicator (fun _ => (1:ℝ)) (θ', φ') *
        (1 - (⋃ i, famOf cell exc i ×ˢ famOf cell exc i).indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
        kOf L (stRamp L a) (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
        Real.sin θ * Real.sin θ'
      = X.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - X.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        (if (∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)
          then 0 else 1) *
        kOf L (stRamp L a) (Real.cos (SphereLib.Slepian.sphereDist θ φ θ' φ')) ^ 2 *
        Real.sin θ * Real.sin θ' := by
    intro θ φ θ' φ'
    rw [ind_compl X (θ', φ')]
    have hcos : Real.cos (SphereLib.Slepian.sphereDist θ φ θ' φ')
        = Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') :=
      SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_cos_sphereDist θ φ θ' φ'
    rw [hcos]
    rcases Classical.em (∃ i, (θ, φ) ∈ famOf cell exc i ∧ (θ', φ') ∈ famOf cell exc i) with hp | hp
    · rw [ind_union_prod_pos (famOf cell exc) (θ, φ) (θ', φ') hp]
      rw [if_pos ((famOf_pair_iff cell exc (θ, φ) (θ', φ')).mp hp)]
    · rw [ind_union_prod_neg (famOf cell exc) (θ, φ) (θ', φ') hp]
      rw [if_neg (fun hh => hp ((famOf_pair_iff cell exc (θ, φ) (θ', φ')).mpr hh))]
  have hEid := integral4_congr _ _ hpoint
  -- combine: pinch error
  have hEcut : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          X.indicator (fun _ => (1:ℝ)) (θ, φ) * Xᶜ.indicator (fun _ => (1:ℝ)) (θ', φ') *
            (1 - (⋃ i, famOf cell exc i ×ˢ famOf cell exc i).indicator (fun _ => (1:ℝ))
              ((θ, φ), (θ', φ'))) *
            kOf L (stRamp L a)
              (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
            Real.sin θ * Real.sin θ')
      ≤ C * PX / (tkDelta L a) * (bwC * ((L:ℝ) + 1) / (2:ℝ) ^ (a * stM L - stB L)) := by
    rw [hEid]
    have h3 : (0:ℝ) ≤ C * PX / (tkDelta L a) := by positivity
    exact le_trans hdisc (mul_le_mul_of_nonneg_left hker h3)
  have hpinch : ‖((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L *
        SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace
      - (∑ i : Fin (m + e),
          ((SphereLib.Slepian.degreeMultiplier L (stRamp L a)
            * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L
            * SphereLib.Slepian.degreeMultiplier L (stRamp L a)
            * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)‖
      ≤ (n:ℝ) * (2 * n - 1) * (C * PX / (tkDelta L a) * (bwC * ((L:ℝ) + 1) / (2:ℝ) ^ (a * stM L - stB L))) := by
    refine le_trans hcut ?_
    have hnn : (0:ℝ) ≤ (n:ℝ) * (2 * n - 1) := by
      have hn1 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      have hn2 : (0:ℝ) ≤ 2 * (n:ℝ) - 1 := by
        have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
        nlinarith
      exact mul_nonneg hn1 hn2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hEcut hnn)
    simp only [kOf]
    rfl
  -- per-cell bounds
  have hreg' : ∀ i : Fin m,
      |(((SphereLib.Slepian.degreeMultiplier L (stRamp L a)
          * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L
          * SphereLib.Slepian.degreeMultiplier L (stRamp L a)
          * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace.re
        - tkMu (tkDelta L a) L a n)|
      ≤ (n:ℝ) * D * (C * |κ| * (tkDelta L a) ^ 3) / (4 * Real.pi) := by
    intro i
    have hz : SphereLib.Slepian.regionArea
          (symmDiff (X ∩ cell i) (SphereLib.Slepian.rotCell (tkDelta L a) 1 (U i)))
        + SphereLib.Slepian.regionArea
          (symmDiff (Xᶜ ∩ cell i) (SphereLib.Slepian.rotCell (tkDelta L a) (-1) (U i)))
        ≤ C * |κ| * (tkDelta L a) ^ 3 := by
      have h1 := hreg i
      have h2 : (C:ℝ) * κ * (tkDelta L a) ^ 3 ≤ C * |κ| * (tkDelta L a) ^ 3 := by
        have h3 : (0:ℝ) ≤ (tkDelta L a) ^ 3 := by positivity
        have h4 : κ ≤ |κ| := le_abs_self κ
        have h5 : κ * (tkDelta L a) ^ 3 ≤ |κ| * (tkDelta L a) ^ 3 :=
          mul_le_mul_of_nonneg_right h4 h3
        have h6 : (C:ℝ) * (κ * (tkDelta L a) ^ 3) ≤ C * (|κ| * (tkDelta L a) ^ 3) :=
          mul_le_mul_of_nonneg_left h5 hC
        have e1 : (C:ℝ) * κ * (tkDelta L a) ^ 3 = C * (κ * (tkDelta L a) ^ 3) := by ring
        have e2 : (C:ℝ) * |κ| * (tkDelta L a) ^ 3 = C * (|κ| * (tkDelta L a) ^ 3) := by ring
        rw [e1, e2]
        exact h6
      exact le_trans h1 h2
    have h2 := regular_cell_err L n a (tkDelta L a) hδ0 hδπ hn (U i) (hU i)
      (X ∩ cell i) (Xᶜ ∩ cell i) (hX.inter (hcm i)) (hXc.inter (hcm i))
      (C * |κ| * (tkDelta L a) ^ 3) hz
    rw [hD]
    exact h2
  have hexc' : ∀ j : Fin e,
      |(((SphereLib.Slepian.degreeMultiplier L (stRamp L a)
          * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L
          * SphereLib.Slepian.degreeMultiplier L (stRamp L a)
          * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace.re)|
      ≤ (n:ℝ) * D * (2 * (C * (tkDelta L a) ^ 2)) / (4 * Real.pi) := by
    intro j
    have h2 := exc_cell_err L n a hn X (exc j) hX (hce j) (C * (tkDelta L a) ^ 2) (hexcA j)
    rw [hD]
    exact h2
  -- budget: D * delta^2 <= 2 (L+1) / M
  have hDδ : D * (tkDelta L a) ^ 2 ≤ 2 * ((L:ℝ) + 1) / (stM L : ℝ) := by
    have hdb := SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound.D_bound L a hret
    have hkexp := SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound.key_exp L a hret
    have hMpos : (0:ℝ) < (stM L : ℝ) := by exact_mod_cast stM_pos L
    have hpow : (tkDelta L a) ^ 2 = ((stM L : ℝ) ^ 2) / (2:ℝ) ^ (2 * (a * stM L - stB L)) := by
      have e1 : ((2:ℝ) ^ (a * stM L - stB L)) ^ 2 = (2:ℝ) ^ (2 * (a * stM L - stB L)) := by
        have e2 : (2 * (a * stM L - stB L) : ℕ) = (a * stM L - stB L) * 2 := Nat.mul_comm _ _
        rw [e2, pow_mul]
      unfold tkDelta
      rw [div_pow, e1]
    rw [hpow]
    have hB : (2:ℝ) ^ ((a + 1) * stM L + stB L) * ((stM L : ℝ) ^ 2 * (stM L : ℝ))
        ≤ (2:ℝ) ^ (2 * (a * stM L - stB L)) := by
      have h1 : (2:ℝ) ^ ((a + 1) * stM L + stB L) * (stM L : ℝ) ^ 3
          ≤ (2:ℝ) ^ (2 * (a * stM L - stB L)) := by exact_mod_cast hkexp
      have h2 : ((stM L : ℝ)) ^ 3 = ((stM L : ℝ) ^ 2) * (stM L : ℝ) := by ring
      rw [h2] at h1
      exact h1
    have hA : D * ((stM L : ℝ) ^ 2)
        ≤ 2 * ((L:ℝ) + 1) * (2:ℝ) ^ ((a + 1) * stM L + stB L) * ((stM L : ℝ) ^ 2) := by
      rw [hD]
      exact mul_le_mul_of_nonneg_right hdb (by positivity)
    have hC1 : D * ((stM L : ℝ) ^ 2) / (2:ℝ) ^ (2 * (a * stM L - stB L))
        ≤ 2 * ((L:ℝ) + 1) * (2:ℝ) ^ ((a + 1) * stM L + stB L) * ((stM L : ℝ) ^ 2)
          / (2:ℝ) ^ (2 * (a * stM L - stB L)) :=
      div_le_div_of_nonneg_right hA (by positivity)
    have hre : D * ((stM L : ℝ) ^ 2 / (2:ℝ) ^ (2 * (a * stM L - stB L)))
        = D * ((stM L : ℝ) ^ 2) / (2:ℝ) ^ (2 * (a * stM L - stB L)) := by ring
    rw [hre]
    refine le_trans hC1 ?_
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ) ^ (2 * (a * stM L - stB L)))
      (by positivity : (0:ℝ) < (stM L : ℝ))]
    have h1 : 2 * ((L:ℝ) + 1) * (2:ℝ) ^ ((a + 1) * stM L + stB L) * ((stM L : ℝ) ^ 2) * (stM L : ℝ)
        = 2 * ((L:ℝ) + 1) * ((2:ℝ) ^ ((a + 1) * stM L + stB L) * ((stM L : ℝ) ^ 2 * (stM L : ℝ))) := by
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  -- per-block assembly (term-level chain on syntactically shared terms)
  have hT0 : stMom X L n (stRamp L a) = (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace).re := rfl
  have hreg2 : ∀ i : Fin m, |(((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n| ≤ (n:ℝ) * D * (C * |κ| * (tkDelta L a) ^ 3) / (4 * Real.pi) := hreg'
  have hexc2 : ∀ j : Fin e, |(((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re| ≤ (n:ℝ) * D * (2 * (C * (tkDelta L a) ^ 2)) / (4 * Real.pi) := hexc'
  have hsumC : ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace) - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)).re
      = ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace)).re - ((∑ i : Fin m, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re) + ∑ j : Fin e, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re) := by
    have e1 : ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace) - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)).re = ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace)).re - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace).re :=
      Complex.sub_re _ _
    have e2 : (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace).re = ∑ i : Fin (m + e), (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace).re := re_finsum _
    have e3 : (∑ i : Fin (m + e), (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace).re)
        = (∑ i : Fin m, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re) + ∑ j : Fin e, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re :=
      famOf_sum cell exc (fun S => (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ S) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ S) L) ^ n).trace.re))
    rw [e1, e2, e3]
  have htr : ((∑ i : Fin m, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re) : ℝ) - (m:ℝ) * tkMu (tkDelta L a) L a n
      = ∑ i : Fin m, ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul]
  have hsplit : stMom X L n (stRamp L a) - (m : ℝ) * tkMu (tkDelta L a) L a n
      = ((((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace) - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)).re)
        + ((∑ i : Fin m, ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n)) + (∑ j : Fin e, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re))) := by
    rw [hT0]
    have hconv : ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace) - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)).re
        = (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace).re - ((∑ i : Fin m, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re) + ∑ j : Fin e, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re) := by
      rw [Complex.sub_re]
      have t1 : (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace).re = ∑ i : Fin (m + e), (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace).re := re_finsum _
      rw [t1]
      have t2 := famOf_sum cell exc (fun S => (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ S) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ S) L) ^ n).trace.re))
      rw [t2]
    rw [hconv]
    rw [← htr]
    abel
  have hpinch2 : ‖(((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace) - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)‖ ≤ (n:ℝ) * (2 * n - 1) * (C * PX / (tkDelta L a) * (bwC * ((L:ℝ) + 1) / (2:ℝ) ^ (a * stM L - stB L))) := by
    exact hpinch
  have hA : |((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace) - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)).re| ≤ ‖(((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace) - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)‖ :=
    RCLike.abs_re_le_norm (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace))
  have hB : |((∑ i : Fin m, ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n)) + (∑ j : Fin e, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re))|
      ≤ (∑ i : Fin m, |((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n)|) + (∑ j : Fin e, |(((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re|) :=
    le_trans (abs_add_le _ _) (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  have hCs : (∑ i : Fin m, |((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n)|) ≤ (m:ℝ) * ((n:ℝ) * D * (C * |κ| * (tkDelta L a) ^ 3) / (4 * Real.pi)) := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun i => |((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n)|) ((n:ℝ) * D * (C * |κ| * (tkDelta L a) ^ 3) / (4 * Real.pi)) (fun i _ => hreg2 i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    simpa [nsmul_eq_mul] using h
  have hE : (∑ j : Fin e, |(((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re|) ≤ (e:ℝ) * ((n:ℝ) * D * (2 * (C * (tkDelta L a) ^ 2)) / (4 * Real.pi)) := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun j => |(((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re|) ((n:ℝ) * D * (2 * (C * (tkDelta L a) ^ 2)) / (4 * Real.pi)) (fun j _ => hexc2 j)
    rw [Finset.card_univ, Fintype.card_fin] at h
    simpa [nsmul_eq_mul] using h
  have hass : |stMom X L n (stRamp L a) - (m : ℝ) * tkMu (tkDelta L a) L a n|
      ≤ (n:ℝ) * (2 * n - 1) * (C * PX / (tkDelta L a) * (bwC * ((L:ℝ) + 1) / (2:ℝ) ^ (a * stM L - stB L))) + ((m:ℝ) * ((n:ℝ) * D * (C * |κ| * (tkDelta L a) ^ 3) / (4 * Real.pi)) + (e:ℝ) * ((n:ℝ) * D * (2 * (C * (tkDelta L a) ^ 2)) / (4 * Real.pi))) := by
    rw [hsplit]
    have s1 : |((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace) - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)).re
          + ((∑ i : Fin m, ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n)) + (∑ j : Fin e, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re))|
        ≤ |((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram Xᶜ L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram X L) ^ n).trace) - (∑ i : Fin (m + e), ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ famOf cell exc i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ famOf cell exc i) L) ^ n).trace)).re|
          + |(∑ i : Fin m, ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n)) + (∑ j : Fin e, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re)| := abs_add_le _ _
    refine le_trans s1 ?_
    have s2 : |(∑ i : Fin m, ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n)) + (∑ j : Fin e, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re)|
        ≤ |(∑ i : Fin m, ((((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ cell i) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ cell i) L) ^ n).trace).re - tkMu (tkDelta L a) L a n))| + |(∑ j : Fin e, (((SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (Xᶜ ∩ exc j) L * SphereLib.Slepian.degreeMultiplier L (stRamp L a) * SphereLib.Slepian.regionGram (X ∩ exc j) L) ^ n).trace).re)| := abs_add_le _ _
    refine le_trans (add_le_add_right s2 _) ?_
    exact add_le_add (le_trans hA hpinch2) (add_le_add (le_trans (Finset.abs_sum_le_sum_abs _ _) hCs)
      (le_trans (Finset.abs_sum_le_sum_abs _ _) hE))
  -- numeric budget
  have hmle : (m:ℝ) ≤ PX / (tkDelta L a) + C := by
    have := hmcount
    rw [abs_le] at this
    linarith
  have hkey1 : C * PX / (tkDelta L a) * (bwC * ((L:ℝ) + 1) / (2:ℝ) ^ (a * stM L - stB L))
      = C * PX * bwC * (((L:ℝ) + 1) / (stM L : ℝ)) := by
    have hδq : (tkDelta L a) * (2:ℝ) ^ (a * stM L - stB L) = (stM L : ℝ) := by
      unfold tkDelta
      rw [div_mul_cancel₀ _ (by positivity : (2:ℝ) ^ (a * stM L - stB L) ≠ 0)]
    have h1 : C * PX / (tkDelta L a) * (bwC * ((L:ℝ) + 1) / (2:ℝ) ^ (a * stM L - stB L))
        = C * PX * bwC * ((L:ℝ) + 1) / ((tkDelta L a) * (2:ℝ) ^ (a * stM L - stB L)) := by
      rw [div_mul_div_comm] <;> ring_nf
    rw [h1, hδq]
    ring
  have hA1 : (n:ℝ) * (2 * n - 1) * (C * PX / (tkDelta L a) * (bwC * ((L:ℝ) + 1) / (2:ℝ) ^ (a * stM L - stB L)))
      = (n:ℝ) * (2 * n - 1) * C * PX * bwC * (((L:ℝ) + 1) / (stM L : ℝ)) := by
    rw [hkey1]
    ring
  have hmd : (m:ℝ) * (tkDelta L a) ≤ PX + C := by
    have h1 : (m:ℝ) ≤ PX / (tkDelta L a) + C := hmle
    have h2 : (m:ℝ) * (tkDelta L a) ≤ (PX / (tkDelta L a) + C) * (tkDelta L a) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hδ0)
    have h3 : (PX / (tkDelta L a) + C) * (tkDelta L a) = PX + C * (tkDelta L a) := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hδ0)] <;> ring
    rw [h3] at h2
    have h4 : C * (tkDelta L a) ≤ C := by
      have h4a : C * (tkDelta L a) ≤ C * 1 := mul_le_mul_of_nonneg_left hδ1 hC
      rw [mul_one] at h4a
      exact h4a
    linarith
  have hA2 : (m:ℝ) * ((n:ℝ) * D * (C * |κ| * (tkDelta L a) ^ 3) / (4 * Real.pi)) ≤ (n:ℝ) * C * |κ| * (PX + C) / (2 * Real.pi) * (((L:ℝ) + 1) / (stM L : ℝ)) := by
    have hposD : (0:ℝ) ≤ D := by
      unfold D
      exact Finset.sum_nonneg fun _ _ => by positivity
    have hcalc : (m:ℝ) * ((n:ℝ) * D * (C * |κ| * (tkDelta L a) ^ 3) / (4 * Real.pi))
        = ((n:ℝ) * C * |κ| / (4 * Real.pi)) * ((m:ℝ) * (tkDelta L a) * (D * (tkDelta L a) ^ 2)) := by
      ring
    rw [hcalc]
    have hprod : (m:ℝ) * (tkDelta L a) * (D * (tkDelta L a) ^ 2)
        ≤ (PX + C) * (2 * ((L:ℝ) + 1) / (stM L : ℝ)) :=
      mul_le_mul hmd hDδ
        (mul_nonneg hposD (sq_nonneg _))
        (by nlinarith : (0:ℝ) ≤ PX + C)
    refine le_trans (mul_le_mul_of_nonneg_left hprod ?_) ?_
    · have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      have hc0 : (0:ℝ) ≤ C * |κ| := mul_nonneg hC (abs_nonneg κ)
      positivity
    · have hz : ((n:ℝ) * C * |κ| / (4 * Real.pi)) * ((PX + C) * (2 * ((L:ℝ) + 1) / (stM L : ℝ)))
          = (n:ℝ) * C * |κ| * (PX + C) / (2 * Real.pi) * (((L:ℝ) + 1) / (stM L : ℝ)) := by
        ring
      rw [hz]
  have hA3 : (e:ℝ) * ((n:ℝ) * D * (2 * (C * (tkDelta L a) ^ 2)) / (4 * Real.pi)) ≤ (n:ℝ) * C * C / Real.pi * (((L:ℝ) + 1) / (stM L : ℝ)) := by
    have h1 : (e:ℝ) ≤ C := hecount
    have hposD : (0:ℝ) ≤ D := by
      unfold D
      exact Finset.sum_nonneg fun _ _ => by positivity
    have hcalc : (e:ℝ) * ((n:ℝ) * D * (2 * (C * (tkDelta L a) ^ 2)) / (4 * Real.pi))
        = ((n:ℝ) * (2 * C) / (4 * Real.pi)) * ((e:ℝ) * (D * (tkDelta L a) ^ 2)) := by
      ring
    rw [hcalc]
    have h2 : (e:ℝ) * (D * (tkDelta L a) ^ 2) ≤ C * (2 * ((L:ℝ) + 1) / (stM L : ℝ)) :=
      mul_le_mul h1 hDδ (mul_nonneg hposD (sq_nonneg _)) hC
    refine le_trans (mul_le_mul_of_nonneg_left h2 ?_) ?_
    · have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      have hc2 : (0:ℝ) ≤ 2 * C := by positivity
      positivity
    · have hz : ((n:ℝ) * (2 * C) / (4 * Real.pi)) * (C * (2 * ((L:ℝ) + 1) / (stM L : ℝ)))
          = (n:ℝ) * C * C / Real.pi * (((L:ℝ) + 1) / (stM L : ℝ)) := by
        ring
      rw [hz]
  have hK1 : ((n:ℝ) * (2 * n - 1) * C * PX * bwC + (n:ℝ) * C * |κ| * (PX + C) / (2 * Real.pi)
      + (n:ℝ) * C * C / Real.pi) * (((L:ℝ) + 1) / (stM L : ℝ))
      = (n:ℝ) * (2 * n - 1) * C * PX * bwC * (((L:ℝ) + 1) / (stM L : ℝ))
      + ((n:ℝ) * C * |κ| * (PX + C) / (2 * Real.pi) * (((L:ℝ) + 1) / (stM L : ℝ))
      + (n:ℝ) * C * C / Real.pi * (((L:ℝ) + 1) / (stM L : ℝ))) := by
    ring
  refine le_trans hass ?_
  rw [hA1, hK1]
  refine add_le_add ?_ ?_
  · exact le_of_eq rfl
  · exact add_le_add hA2 hA3

theorem main (X : Set (ℝ × ℝ)) (PX κ τ C : ℝ) (n : ℕ)
    (hX : MeasurableSet X) (hPX : 0 < PX) (hτ : 0 < τ)
    (hcc : SphereLib.Slepian.cellCondition X PX κ τ C) (hn : 1 ≤ n) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ L₀ : ℕ, ∀ L a : ℕ, L₀ ≤ L → stRet L a → a < stQ L →
      ∃ m : ℕ, |(m : ℝ) - PX / tkDelta L a| ≤ C ∧
        |stMom X L n (stRamp L a) - (m : ℝ) * tkMu (tkDelta L a) L a n|
          ≤ K₁ * (((L : ℝ) + 1) / (stM L : ℝ)) := by
  classical
  by_cases hCneg : C < 0
  · exfalso
    have hhalf : (0:ℝ) < τ / 2 ∧ τ / 2 < τ := by constructor <;> linarith [hτ]
    have hex := hcc (τ / 2) hhalf.1 hhalf.2
      (fun _ => (0:ℝ)) (measurable_const) (fun u => le_refl 0) ⟨(0:ℝ), fun u => le_refl 0⟩
    obtain ⟨m, _e, _cell, _U, _exc, hcl⟩ := hex
    obtain ⟨_, _, _, _, _, _, hmcount, _⟩ := hcl
    have hnn : (0:ℝ) ≤ |(m:ℝ) - PX / (τ / 2)| := abs_nonneg _
    linarith
  · exact tk_gap X PX κ τ C n hX hPX hτ (not_lt.mp hCneg) hcc hn


end SphereLib.Internal.Region.RegionMomentShellTransfer.CellMomentPinchingEstimate
