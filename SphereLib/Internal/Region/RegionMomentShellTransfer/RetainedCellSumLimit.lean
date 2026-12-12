import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.UnionMomentErrorEstimate
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-! leaf SHELLTRANS3_tr_sum of blueprint SHELLTRANS3 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit

-- SHELLTRANS3_tr_sum: asymptotic vanishing of the retained-block sum.
-- No imports (added by the judge); fully qualified names; `theorem main` at the end.

theorem sh3_stB_ge_one (L : ℕ) :
    1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L :=
  le_max_left 1 _

theorem sh3_stM_val (L : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) ^ 2 :=
  rfl

theorem sh3_stM_ge_one (L : ℕ) :
    1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  rw [sh3_stM_val]
  refine Nat.one_le_pow 2 (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) ?_
  exact lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) (sh3_stB_ge_one L)

theorem sh3_stQ_val (L : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L
      = (SphereLib.Slepian.shellCount L
          + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1)
        / SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
  rfl

theorem sh3_natlog_le (n : ℕ) (hn : 0 < n) :
    ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have h2n : (2:ℕ) ^ Nat.log 2 n ≤ n :=
    Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hle : (2:ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast h2n
  have hpos : 0 < (2:ℝ) ^ (Nat.log 2 n) := pow_pos (by norm_num) _
  have hlog : Real.log ((2:ℝ) ^ (Nat.log 2 n)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpos hle
  have hpow : Real.log ((2:ℝ) ^ (Nat.log 2 n)) = ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 :=
    Real.log_pow 2 (Nat.log 2 n)
  have hmul : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← hpow]
    exact hlog
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_div_iff₀ h3).mpr hmul

theorem sh3_shellCount_val (L : ℕ) :
    SphereLib.Slepian.shellCount L = 1 + Nat.log 2 (L + 1) :=
  rfl

theorem sh3_shellCount_bound (L : ℕ) (hL : 2 ≤ L) :
    (SphereLib.Slepian.shellCount L : ℝ) + 1
      ≤ 3 + Real.log (L : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hshell : (SphereLib.Slepian.shellCount L : ℝ)
      = 1 + ((Nat.log 2 (L + 1) : ℕ) : ℝ) := by
    rw [sh3_shellCount_val, Nat.cast_add, Nat.cast_one]
  have hlogn : ((Nat.log 2 (L + 1) : ℕ) : ℝ)
      ≤ Real.log ((L : ℝ) + 1) / Real.log 2 := by
    have := sh3_natlog_le (L + 1) (by omega)
    push_cast at this
    exact this
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLone : (1:ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 2) hL)
  have hsum : Real.log ((L : ℝ) + 1) ≤ Real.log 2 + Real.log (L : ℝ) := by
    have h : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by nlinarith
    have h2 : Real.log ((L : ℝ) + 1) ≤ Real.log (2 * (L : ℝ)) :=
      Real.log_le_log (by positivity) h
    rwa [Real.log_mul (by norm_num) (ne_of_gt hLpos)] at h2
  have hdiv : Real.log ((L : ℝ) + 1) / Real.log 2
      ≤ 1 + Real.log (L : ℝ) / Real.log 2 := by
    calc Real.log ((L : ℝ) + 1) / Real.log 2
        ≤ (Real.log 2 + Real.log (L : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hsum (le_of_lt hlog2)
      _ = 1 + Real.log (L : ℝ) / Real.log 2 := by
          rw [add_div, div_self (ne_of_gt hlog2)]
  rw [hshell]
  have := le_trans hlogn hdiv
  linarith

theorem sh3_stQ_bound (L : ℕ) :
    (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L : ℝ)
      ≤ (SphereLib.Slepian.shellCount L : ℝ) + 1 := by
  have hm : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
    sh3_stM_ge_one L
  have h1 : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L : ℝ)
      * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))
      ≤ (SphereLib.Slepian.shellCount L : ℝ)
          + (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) := by
    have h : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L
        * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        ≤ SphereLib.Slepian.shellCount L
            + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
      have hdiv := Nat.div_mul_le_self
        (SphereLib.Slepian.shellCount L
          + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1)
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L)
      rw [sh3_stQ_val]
      exact hdiv.trans (Nat.sub_le _ _)
    exact_mod_cast h
  have hmpos : 0 < (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (by exact_mod_cast hm)
  calc (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L : ℝ)
      = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L : ℝ)
          * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))
          / ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) := by
        rw [mul_div_cancel_right₀ _ (ne_of_gt hmpos)]
    _ ≤ ((SphereLib.Slepian.shellCount L : ℝ)
          + (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))
          / ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hmpos)
    _ = (SphereLib.Slepian.shellCount L : ℝ)
          / ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) + 1 := by
        rw [add_div, div_self (ne_of_gt hmpos)]
    _ ≤ (SphereLib.Slepian.shellCount L : ℝ) + 1 := by
        have h : (SphereLib.Slepian.shellCount L : ℝ)
            / ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))
            ≤ (SphereLib.Slepian.shellCount L : ℝ) :=
          div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hm)
        linarith

theorem sh3_abs_sum (K : ℝ) (x : ℕ → ℕ → ℝ) (hK : 0 ≤ K)
    (hx : ∀ (L a : ℕ),
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a →
      a < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L →
      |x L a| ≤ K * (((L : ℝ) + 1)
        / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)))
    (L : ℕ) :
    |∑ a ∈ (Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).filter
        (fun a => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a), x L a|
      ≤ ((SphereLib.Slepian.shellCount L : ℝ) + 1)
          * (K * (((L : ℝ) + 1)
            / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))) := by
  set s := (Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).filter
    (fun a => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a)
  have h1 : |∑ a ∈ s, x L a| ≤ ∑ a ∈ s, |x L a| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ a ∈ s, |x L a|
      ≤ s.card * (K * (((L : ℝ) + 1)
        / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))) := by
    have hle : ∀ a ∈ s,
        |x L a| ≤ K * (((L : ℝ) + 1)
          / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      exact hx L a ha'.2 (Finset.mem_range.mp ha'.1)
    refine (Finset.sum_le_sum hle).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (s.card : ℝ)
      ≤ (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L : ℝ) := by
    have h4 : s.card ≤ (Finset.range
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h5 : (Finset.range
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).card
        = SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L :=
      Finset.card_range _
    rw [h5] at h4
    exact Nat.cast_le.mpr h4
  have h6 : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L : ℝ)
      ≤ (SphereLib.Slepian.shellCount L : ℝ) + 1 :=
    sh3_stQ_bound L
  have hM : 0 ≤ K * (((L : ℝ) + 1)
      / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) := by
    have hM1 : 0 ≤ ((L : ℝ) + 1)
        / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) :=
      div_nonneg (by positivity) (Nat.cast_nonneg _)
    exact mul_nonneg hK hM1
  have h7 : s.card * (K * (((L : ℝ) + 1)
      / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)))
      ≤ ((SphereLib.Slepian.shellCount L : ℝ) + 1)
          * (K * (((L : ℝ) + 1)
            / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))) :=
    mul_le_mul_of_nonneg_right (le_trans h3 h6) hM
  exact le_trans h1 (le_trans h2 h7)

theorem sh3_stM_tendsto :
    Filter.Tendsto
      (fun L : ℕ => (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨⌈Real.exp (((2 ^ ⌈b⌉₊ : ℕ) : ℝ))⌉₊, ?_⟩
  intro L hL
  by_cases hM : ⌈b⌉₊ = 0
  · have hb : b ≤ 0 := by
      have := Nat.le_ceil b
      rw [hM, Nat.cast_zero] at this
      exact this
    have hm : (1:ℝ) ≤ (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) := by
      exact_mod_cast sh3_stM_ge_one L
    linarith
  · have hMpos : 0 < ⌈b⌉₊ := Nat.pos_of_ne_zero hM
    have hb : b ≤ ((⌈b⌉₊ : ℕ) : ℝ) := Nat.le_ceil b
    have hLexp : Real.exp (((2 ^ ⌈b⌉₊ : ℕ) : ℝ)) ≤ (L : ℝ) := by
      have h1 : Real.exp (((2 ^ ⌈b⌉₊ : ℕ) : ℝ))
          ≤ ((⌈Real.exp (((2 ^ ⌈b⌉₊ : ℕ) : ℝ))⌉₊ : ℕ) : ℝ) :=
        Nat.le_ceil _
      exact le_trans h1 (by exact_mod_cast hL)
    have hlogL : (((2 ^ ⌈b⌉₊ : ℕ) : ℝ)) ≤ Real.log (L : ℝ) := by
      have h1 : Real.log (Real.exp (((2 ^ ⌈b⌉₊ : ℕ) : ℝ))) ≤ Real.log (L : ℝ) :=
        Real.log_le_log (Real.exp_pos _) hLexp
      rwa [Real.log_exp] at h1
    have hcast : (((2 ^ ⌈b⌉₊ : ℕ) : ℝ)) = (2:ℝ) ^ (⌈b⌉₊ : ℕ) := by
      rw [Nat.cast_pow]
      norm_num
    have hlogpow : Real.log ((2:ℝ) ^ (⌈b⌉₊ : ℕ))
        = (((⌈b⌉₊ : ℕ) : ℝ)) * Real.log 2 :=
      Real.log_pow 2 (⌈b⌉₊ : ℕ)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hloglog : (((⌈b⌉₊ : ℕ) : ℝ)) * Real.log 2
        ≤ Real.log (Real.log (L : ℝ)) := by
      have h1 : Real.log ((2:ℝ) ^ (⌈b⌉₊ : ℕ)) ≤ Real.log (Real.log (L : ℝ)) := by
        rw [← hcast]
        exact Real.log_le_log (by positivity) hlogL
      rw [hlogpow] at h1
      exact h1
    have hb2 : (((⌈b⌉₊ : ℕ) : ℝ)) ≤ Real.logb 2 (Real.log (L : ℝ)) := by
      show (((⌈b⌉₊ : ℕ) : ℝ)) ≤ Real.log (Real.log (L : ℝ)) / Real.log 2
      exact (le_div_iff₀ hlog2).mpr hloglog
    have h1 : 0 ≤ Real.logb 2 (Real.log (L : ℝ)) :=
      le_trans (Nat.cast_nonneg _) hb2
    have hM2 : (((⌈b⌉₊ : ℕ) : ℝ)) ≤ (((⌈b⌉₊ : ℕ) : ℝ)) ^ 2 := by
      have hM1 : (1:ℝ) ≤ (((⌈b⌉₊ : ℕ) : ℝ)) := by
        exact_mod_cast (Nat.succ_le_of_lt hMpos)
      have e : (((⌈b⌉₊ : ℕ) : ℝ)) ^ 2
          = (((⌈b⌉₊ : ℕ) : ℝ)) * (((⌈b⌉₊ : ℕ) : ℝ)) := pow_two _
      rw [e]
      exact le_mul_of_one_le_left (le_trans (by norm_num : (0:ℝ) ≤ 1) hM1) hM1
    have hm2 : (((⌈b⌉₊ : ℕ) : ℝ)) * (((⌈b⌉₊ : ℕ) : ℝ))
        ≤ Real.logb 2 (Real.log (L : ℝ)) * Real.logb 2 (Real.log (L : ℝ)) :=
      mul_le_mul hb2 hb2 (Nat.cast_nonneg _) h1
    have hy : (((⌈b⌉₊ : ℕ) : ℝ))
        ≤ (Real.logb 2 (Real.log (L : ℝ))) ^ 2 :=
      le_trans hM2 (by rw [pow_two, pow_two]; exact hm2)
    have hceil : (Real.logb 2 (Real.log (L : ℝ))) ^ 2
        ≤ ((⌈(Real.logb 2 (Real.log (L : ℝ))) ^ 2⌉₊ : ℕ) : ℝ) :=
      Nat.le_ceil _
    have hstB : (Real.logb 2 (Real.log (L : ℝ))) ^ 2
        ≤ ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ) : ℝ) := by
      have hval : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
          = max 1 ⌈(Real.logb 2 (Real.log L)) ^ 2⌉₊ := rfl
      rw [hval]
      have hmax : (⌈(Real.logb 2 (Real.log (L : ℝ))) ^ 2⌉₊ : ℕ)
          ≤ max 1 ⌈(Real.logb 2 (Real.log (L : ℝ))) ^ 2⌉₊ := le_max_right _ _
      exact le_trans hceil (by exact_mod_cast hmax)
    have hstM : ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ) : ℝ)
        ≤ (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) := by
      rw [sh3_stM_val]
      have h1 : (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ) : ℝ))
          * (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ) : ℝ))
          = (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ^ 2 : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, pow_two]
      rw [← h1]
      have hB : (1:ℝ)
          ≤ ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ) : ℝ) := by
        exact_mod_cast sh3_stB_ge_one L
      exact le_mul_of_one_le_left
        (le_trans (by norm_num : (0:ℝ) ≤ 1) hB) hB
    exact le_trans (le_trans (le_trans hb hy) hstB) hstM

theorem sh3_inv_tendsto :
    Filter.Tendsto
      (fun L : ℕ => ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp sh3_stM_tendsto

theorem sh3_main_bound (K : ℝ) (x : ℕ → ℕ → ℝ) (hK : 0 ≤ K)
    (hx : ∀ (L a : ℕ),
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a →
      a < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L →
      |x L a| ≤ K * (((L : ℝ) + 1)
        / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)))
    (L : ℕ) (hL : 2 ≤ L) :
    |(∑ a ∈ (Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).filter
        (fun a => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a), x L a)
        / ((L : ℝ) * Real.log (L : ℝ))|
      ≤ 16 * K * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))⁻¹ := by
  set S := (∑ a ∈ (Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).filter
    (fun a => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a), x L a)
  set m := (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) with hmd
  set n := (SphereLib.Slepian.shellCount L : ℝ) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL : Real.log 2 ≤ Real.log (L : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hL)
  have hlogLpos : 0 < Real.log (L : ℝ) := lt_of_lt_of_le hlog2 hlogL
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLone : (1:ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 2) hL)
  have hden : 0 < (L : ℝ) * Real.log (L : ℝ) := mul_pos hLpos hlogLpos
  have hMpos : 0 < m := by
    have h1 : (1:ℝ) ≤ m := by
      rw [hmd]
      exact_mod_cast sh3_stM_ge_one L
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) h1
  have hsum : |S| ≤ n * (K * (((L : ℝ) + 1) / m)) :=
    sh3_abs_sum K x hK hx L
  have hsh : n ≤ 3 + Real.log (L : ℝ) / Real.log 2 :=
    sh3_shellCount_bound L hL
  have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by nlinarith
  have hinv2 : (Real.log 2)⁻¹ ≤ 2 := by
    refine (inv_le_iff_one_le_mul₀ hlog2).mpr ?_
    nlinarith [Real.log_two_gt_d9]
  have hlogdiv : Real.log (L : ℝ) / Real.log 2 ≤ Real.log (L : ℝ) * 2 := by
    have e : Real.log (L : ℝ) / Real.log 2
        = Real.log (L : ℝ) * (Real.log 2)⁻¹ := div_eq_mul_inv _ _
    rw [e]
    exact mul_le_mul_of_nonneg_left hinv2 (le_of_lt hlogLpos)
  have hsh2 : n ≤ 3 + 2 * Real.log (L : ℝ) := le_trans hsh (by linarith)
  have hstep1 : n * K ≤ (3 + 2 * Real.log (L : ℝ)) * K :=
    mul_le_mul_of_nonneg_right hsh2 hK
  have hstep2 : (3 + 2 * Real.log (L : ℝ)) * K * ((L : ℝ) + 1)
      ≤ (3 + 2 * Real.log (L : ℝ)) * K * (2 * (L : ℝ)) :=
    mul_le_mul_of_nonneg_left hL1
      (mul_nonneg (by linarith [hlogLpos]) hK)
  have hstep : n * (K * ((L : ℝ) + 1))
      ≤ (3 + 2 * Real.log (L : ℝ)) * K * (2 * (L : ℝ)) := by
    have e : n * (K * ((L : ℝ) + 1)) = n * K * ((L : ℝ) + 1) := by ring
    rw [e]
    exact le_trans
      (mul_le_mul_of_nonneg_right hstep1 (by positivity)) hstep2
  have h6 : (6:ℝ) + 4 * Real.log (L : ℝ) ≤ 16 * Real.log (L : ℝ) := by
    nlinarith [Real.log_two_gt_d9, hlogL]
  have hmid : (3 + 2 * Real.log (L : ℝ)) * K * (2 * (L : ℝ))
      = K * (L : ℝ) * (6 + 4 * Real.log (L : ℝ)) := by ring
  have hgoal : K * (L : ℝ) * (6 + 4 * Real.log (L : ℝ))
      ≤ 16 * K * ((L : ℝ) * Real.log (L : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left h6 (mul_nonneg hK (le_of_lt hLpos))
    convert h using 1; ring
  have hstar : n * (K * ((L : ℝ) + 1))
      ≤ 16 * K * ((L : ℝ) * Real.log (L : ℝ)) :=
    le_trans (le_trans hstep (Eq.le hmid)) hgoal
  have hconv : n * (K * (((L : ℝ) + 1) / m)) = n * (K * ((L : ℝ) + 1)) / m := by
    rw [(mul_div_assoc K ((L : ℝ) + 1) m).symm,
      (mul_div_assoc n (K * ((L : ℝ) + 1)) m).symm]
  have hsum' : |S| ≤ n * (K * ((L : ℝ) + 1)) / m := by
    rw [← hconv]
    exact hsum
  have hbound : n * (K * ((L : ℝ) + 1)) / m
      ≤ 16 * K * ((L : ℝ) * Real.log (L : ℝ)) / m :=
    div_le_div_of_nonneg_right hstar (le_of_lt hMpos)
  have hfinal : |S| ≤ 16 * K * ((L : ℝ) * Real.log (L : ℝ)) / m :=
    le_trans hsum' hbound
  have hrearr : 16 * K * m⁻¹ * ((L : ℝ) * Real.log (L : ℝ))
      = 16 * K * ((L : ℝ) * Real.log (L : ℝ)) / m := by
    rw [div_eq_mul_inv]
    ring
  have habs : |S / ((L : ℝ) * Real.log (L : ℝ))|
      = |S| / ((L : ℝ) * Real.log (L : ℝ)) := by
    rw [abs_div, abs_of_pos hden]
  rw [habs, div_le_iff₀ hden, hrearr]
  exact hfinal

theorem main :
    ∀ (K : ℝ) (x : ℕ → ℕ → ℝ), 0 ≤ K →
    (∀ L a : ℕ,
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a →
      a < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L →
      |x L a| ≤ K * (((L : ℝ) + 1)
        / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))) →
    Filter.Tendsto
      (fun L : ℕ =>
        (∑ a ∈ (Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).filter
          (fun a => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a), x L a) /
        (L * Real.log L))
      Filter.atTop (nhds 0) := by
  intro K x hK hx
  refine SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.UnionMomentErrorEstimate.fl_squeeze
    (fun L : ℕ =>
      (∑ a ∈ (Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).filter
        (fun a => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a), x L a) /
        (L * Real.log L))
    (fun L : ℕ => 16 * K
      * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))⁻¹) ?_ ?_
  · intro L
    by_cases hL : 2 ≤ L
    · exact sh3_main_bound K x hK hx L hL
    · have hL1 : L ≤ 1 := by omega
      have hden : ((L : ℝ) * Real.log (L : ℝ)) = 0 := by
        interval_cases L <;> simp
      rw [hden, div_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hK)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  · have h := sh3_inv_tendsto
    have h2 : Filter.Tendsto
        (fun L : ℕ => (16 * K)
          * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))⁻¹)
        Filter.atTop (nhds ((16 * K) * 0)) :=
      (tendsto_const_nhds).mul h
    rw [mul_zero] at h2
    exact h2


end SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
