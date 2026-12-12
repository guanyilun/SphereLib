import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_budget3 of blueprint SHELLTRANS3_st_decouple_sd_ge2 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.HighMomentBudgetVanishing

/-! Budget for the `n >= 2` shell-decoupling leaf `SHELLTRANS3_st_decouple_sd_ge2_sg_budget3`.

This is the `sg_budget` leaf of node `SHELLTRANS3_st_decouple_sd_ge2` with `stM L` (i.e.
`b ^ 2`, since `stM L = (stB L) ^ 2`) in place of `sqrt (stM L)` (i.e. `b`), where
`b = stB L`, `q = stQ L`.  Both error terms are still `o(L * log L)`:

  (i)  `q ^ (2 * n) * P * (L + 1) * stM L * 2 ^ (-b)` — bounded with
       `stQ L <= 5 * log L`, `stM L = (stB L) ^ 2`, `L + 1 <= 2 L`, and the budget lemma
       `budget_tendsto (2 * n) 2` from the n = 1 file, which states
       `log(L)^(2n) * b^2 * 2^(-b) / log L -> 0`;
  (ii) `2 * n * P * (L + 1) * b * q` — bounded with `budget_tendsto_trim`:
       `b * q / log L -> 0`.

No imports here: the judge supplies Mathlib, SphereLib and the opened definitions; all
library names below are written fully qualified. -/

theorem q_le_log (L : ℕ) (h3L : 3 ≤ L) : (stQ L : ℝ) ≤ 5 * Real.log (L:ℝ) := by
  have h2L : 2 ≤ L := by omega
  have h1 := SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_stQ_bound L
  have h2 := SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_bound L h2L
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle1 : (1:ℝ) ≤ 2 * Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have h1L : (1:ℕ) ≤ L := by omega
  have h1Lr : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast h1L
  have hlog0 : 0 ≤ Real.log (L:ℝ) := Real.log_nonneg h1Lr
  have hdiv : Real.log (L:ℝ) / Real.log 2 ≤ 2 * Real.log (L:ℝ) := by
    rw [div_le_iff₀ hlog2]
    have hm : (1:ℝ) * Real.log (L:ℝ) ≤ (2 * Real.log 2) * Real.log (L:ℝ) :=
      mul_le_mul_of_nonneg_right hle1 hlog0
    rw [one_mul] at hm
    nlinarith [hm]
  have h1l : (1:ℝ) ≤ Real.log (L:ℝ) :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.one_le_log_of_three_le L
      h3L
  calc (stQ L : ℝ) ≤ (SphereLib.Slepian.shellCount L : ℝ) + 1 := h1
    _ ≤ 3 + Real.log (L:ℝ) / Real.log 2 := h2
    _ ≤ 3 + 2 * Real.log (L:ℝ) := by linarith [hdiv]
    _ ≤ 5 * Real.log (L:ℝ) := by linarith

/-- `stM L = (stB L) ^ 2` as reals. -/
theorem stM_sq (L : ℕ) : (stM L : ℝ) = (stB L : ℝ) ^ 2 :=
  SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stM_eq L

/-- The `stQ ^ (2n) * stM * 2 ^ (-stB)` term is `o(L * log L)`. -/
theorem piece_one (C P : ℝ) (n : ℕ) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    Filter.Tendsto
      (fun L : ℕ => (C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹)) / ((L : ℝ) * Real.log (L : ℝ)))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ (L : ℕ) in Filter.atTop,
      |(C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹)) / ((L : ℝ) * Real.log (L : ℝ))|
        ≤ (2 * C * (5:ℝ) ^ (2 * n) * P) *
          ((Real.log (L:ℝ)) ^ (2 * n) * (stB L : ℝ) ^ 2 * ((2 : ℝ) ^ stB L)⁻¹
            / Real.log (L:ℝ)) := by
    refine Filter.eventually_atTop.2 ⟨3, ?_⟩
    intro L hL
    have h3L : (3:ℕ) ≤ L := hL
    have h0L : (0:ℕ) < L := by omega
    have hℓpos : 0 < (L:ℝ) := by exact_mod_cast h0L
    have hx : 0 < Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast (by omega : (1:ℕ) < L))
    have h1Lr : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast (by omega : (1:ℕ) ≤ L)
    have hL1 : (L:ℝ) + 1 ≤ 2 * (L:ℝ) := by linarith
    have hX : 0 ≤ ((2:ℝ) ^ stB L)⁻¹ := by positivity
    have hnn : 0 ≤ C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹) := by positivity
    have hden : 0 ≤ (L:ℝ) * Real.log (L:ℝ) := by positivity
    have habs : |(C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹)) / ((L : ℝ) * Real.log (L : ℝ))|
        = (C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹)) / ((L : ℝ) * Real.log (L : ℝ)) :=
      abs_of_nonneg (div_nonneg hnn hden)
    rw [habs]
    have hnum : C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹)
        = C * P * (stQ L : ℝ) ^ (2 * n) * ((L : ℝ) + 1) * (stB L : ℝ) ^ 2
          * ((2 : ℝ) ^ stB L)⁻¹ := by
      rw [stM_sq L]
      ring
    have hqpow : (stQ L : ℝ) ^ (2 * n) ≤ (5:ℝ) ^ (2 * n) * (Real.log (L:ℝ)) ^ (2 * n) := by
      have hq := q_le_log L h3L
      calc (stQ L : ℝ) ^ (2 * n) ≤ (5 * Real.log (L:ℝ)) ^ (2 * n) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hq (2 * n)
        _ = (5:ℝ) ^ (2 * n) * (Real.log (L:ℝ)) ^ (2 * n) := mul_pow 5 _ _
    have hnumB : C * P * (stQ L : ℝ) ^ (2 * n) * ((L : ℝ) + 1) * (stB L : ℝ) ^ 2
          * ((2 : ℝ) ^ stB L)⁻¹
        ≤ C * P * ((5:ℝ) ^ (2 * n) * (Real.log (L:ℝ)) ^ (2 * n)) * (2 * (L:ℝ))
          * (stB L : ℝ) ^ 2 * ((2 : ℝ) ^ stB L)⁻¹ := by
      have h1 : C * P * (stQ L : ℝ) ^ (2 * n)
          ≤ C * P * ((5:ℝ) ^ (2 * n) * (Real.log (L:ℝ)) ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left hqpow (mul_nonneg hC hP)
      have h2 : C * P * (stQ L : ℝ) ^ (2 * n) * ((L : ℝ) + 1)
          ≤ C * P * ((5:ℝ) ^ (2 * n) * (Real.log (L:ℝ)) ^ (2 * n)) * (2 * (L:ℝ)) :=
        mul_le_mul h1 hL1 (by positivity) (by positivity)
      have h3 : C * P * (stQ L : ℝ) ^ (2 * n) * ((L : ℝ) + 1) * (stB L : ℝ) ^ 2
          ≤ C * P * ((5:ℝ) ^ (2 * n) * (Real.log (L:ℝ)) ^ (2 * n)) * (2 * (L:ℝ))
            * (stB L : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right h3 hX
    have hℓne : (L:ℝ) ≠ 0 := ne_of_gt hℓpos
    have hfin : (C * P * ((5:ℝ) ^ (2 * n) * (Real.log (L:ℝ)) ^ (2 * n)) * (2 * (L:ℝ))
          * (stB L : ℝ) ^ 2 * ((2 : ℝ) ^ stB L)⁻¹) / ((L : ℝ) * Real.log (L : ℝ))
        = (2 * C * (5:ℝ) ^ (2 * n) * P) *
          ((Real.log (L:ℝ)) ^ (2 * n) * (stB L : ℝ) ^ 2 * ((2 : ℝ) ^ stB L)⁻¹
            / Real.log (L:ℝ)) := by
      have h1 : C * P * ((5:ℝ) ^ (2 * n) * (Real.log (L:ℝ)) ^ (2 * n)) * (2 * (L:ℝ))
            * (stB L : ℝ) ^ 2 * ((2 : ℝ) ^ stB L)⁻¹
          = (L:ℝ) * ((2 * C * (5:ℝ) ^ (2 * n) * P) *
            ((Real.log (L:ℝ)) ^ (2 * n) * (stB L : ℝ) ^ 2 * ((2 : ℝ) ^ stB L)⁻¹)) := by ring
      rw [h1, mul_div_mul_left _ _ hℓne]
      exact mul_div_assoc _ _ _
    have h2 : (C * P * (stQ L : ℝ) ^ (2 * n) * ((L : ℝ) + 1) * (stB L : ℝ) ^ 2
        * ((2 : ℝ) ^ stB L)⁻¹) / ((L : ℝ) * Real.log (L : ℝ))
        ≤ (C * P * ((5:ℝ) ^ (2 * n) * (Real.log (L:ℝ)) ^ (2 * n)) * (2 * (L:ℝ))
          * (stB L : ℝ) ^ 2 * ((2 : ℝ) ^ stB L)⁻¹) / ((L : ℝ) * Real.log (L : ℝ)) :=
      div_le_div_of_nonneg_right hnumB hden
    have h3 : (C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹)) / ((L : ℝ) * Real.log (L : ℝ))
        = (C * P * (stQ L : ℝ) ^ (2 * n) * ((L : ℝ) + 1) * (stB L : ℝ) ^ 2
          * ((2 : ℝ) ^ stB L)⁻¹) / ((L : ℝ) * Real.log (L : ℝ)) :=
      congrArg (fun t : ℝ => t / ((L : ℝ) * Real.log (L : ℝ))) hnum
    rw [h3]
    exact le_trans h2 (le_of_eq hfin)
  refine
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.squeeze_ev hbound ?_
  have h1 := SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.budget_tendsto
    (2 * n) 2
  have h2 : Filter.Tendsto
      (fun L : ℕ => (2 * C * (5:ℝ) ^ (2 * n) * P) *
        ((Real.log (L:ℝ)) ^ (2 * n) * (stB L : ℝ) ^ 2 * ((2 : ℝ) ^ stB L)⁻¹
          / Real.log (L:ℝ))) Filter.atTop (nhds 0) := by
    have h3 := h1.const_mul (2 * C * (5:ℝ) ^ (2 * n) * P)
    rwa [mul_zero] at h3
  exact h2

/-- The `stB L * stQ L` term is `o(L * log L)`. -/
theorem piece_two (C P : ℝ) (n : ℕ) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    Filter.Tendsto
      (fun L : ℕ => (C * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)))
        / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ (L : ℕ) in Filter.atTop,
      |(C * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)))
        / ((L : ℝ) * Real.log (L : ℝ))|
        ≤ (4 * C * (n:ℝ) * P) * (((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ)) := by
    refine Filter.eventually_atTop.2 ⟨3, ?_⟩
    intro L hL
    have h0L : (0:ℕ) < L := by omega
    have hℓpos : 0 < (L:ℝ) := by exact_mod_cast h0L
    have hx : 0 < Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast (by omega : (1:ℕ) < L))
    have h1Lr : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast (by omega : (1:ℕ) ≤ L)
    have hL1 : (L:ℝ) + 1 ≤ 2 * (L:ℝ) := by linarith
    have hnn : 0 ≤ C * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)) := by
      positivity
    have hden : 0 ≤ (L:ℝ) * Real.log (L:ℝ) := by positivity
    have habs : |(C * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)))
        / ((L : ℝ) * Real.log (L : ℝ))|
        = (C * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)))
        / ((L : ℝ) * Real.log (L : ℝ)) := abs_of_nonneg (div_nonneg hnn hden)
    rw [habs]
    have hnumB : C * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
        ≤ C * (2 * (n : ℝ) * P * (2 * (L:ℝ)) * (stB L : ℝ) * (stQ L : ℝ)) := by
      have h1 : (2 * (n : ℝ) * P) * ((L : ℝ) + 1)
          ≤ (2 * (n : ℝ) * P) * (2 * (L:ℝ)) :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      have h2 : (2 * (n : ℝ) * P) * ((L : ℝ) + 1) * (stB L : ℝ)
          ≤ (2 * (n : ℝ) * P) * (2 * (L:ℝ)) * (stB L : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      have h3 : (2 * (n : ℝ) * P) * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)
          ≤ (2 * (n : ℝ) * P) * (2 * (L:ℝ)) * (stB L : ℝ) * (stQ L : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left h3 hC
    have hfin : (C * (2 * (n : ℝ) * P * (2 * (L:ℝ)) * (stB L : ℝ) * (stQ L : ℝ)))
        / ((L : ℝ) * Real.log (L : ℝ))
        = (4 * C * (n:ℝ) * P) * (((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ)) := by
      have h1 : C * (2 * (n : ℝ) * P * (2 * (L:ℝ)) * (stB L : ℝ) * (stQ L : ℝ))
          = (L:ℝ) * ((4 * C * (n:ℝ) * P) * ((stB L : ℝ) * (stQ L : ℝ))) := by ring
      rw [h1, mul_div_mul_left _ _ (ne_of_gt hℓpos)]
      exact mul_div_assoc _ _ _
    have h2 : (C * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)))
        / ((L : ℝ) * Real.log (L : ℝ))
        ≤ (C * (2 * (n : ℝ) * P * (2 * (L:ℝ)) * (stB L : ℝ) * (stQ L : ℝ)))
        / ((L : ℝ) * Real.log (L : ℝ)) :=
      div_le_div_of_nonneg_right hnumB hden
    exact le_trans h2 (le_of_eq hfin)
  refine
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.squeeze_ev hbound ?_
  have h1 :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.budget_tendsto_trim
  have h2 : Filter.Tendsto
      (fun L : ℕ => (4 * C * (n:ℝ) * P) * (((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ)))
      Filter.atTop (nhds 0) := by
    have h3 := h1.const_mul (4 * C * (n:ℝ) * P)
    rwa [mul_zero] at h3
  exact h2

theorem main : ∀ (C P : ℝ) (n : ℕ), 0 ≤ C → 0 ≤ P → 2 ≤ n →
    Filter.Tendsto (fun L : ℕ => C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1)
      * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹
      + 2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
      / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0) := by
  intro C P n hC hP hn
  have hfun : (fun L : ℕ => C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1)
        * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹
        + 2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
      / ((L : ℝ) * Real.log (L : ℝ)))
      = (fun L : ℕ => (C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1)
          * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹)) / ((L : ℝ) * Real.log (L : ℝ))
        + (C * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)))
          / ((L : ℝ) * Real.log (L : ℝ))) := by
    funext L
    rw [mul_add C, add_div]
  rw [hfun]
  have ht := (piece_one C P n hC hP).add (piece_two C P n hC hP)
  rw [zero_add] at ht
  exact ht


end SphereLib.Internal.Region.RegionMomentShellTransfer.HighMomentBudgetVanishing
