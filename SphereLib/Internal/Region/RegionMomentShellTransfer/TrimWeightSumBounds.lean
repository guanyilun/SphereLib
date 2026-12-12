import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_weights of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightSumBounds

-- SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_weights
-- ∀ (L l : ℕ), 0 ≤ ∑ a ∈ Finset.range (stQ L), stTrim L a l ∧ ∑ a ∈ Finset.range (stQ L), stTrim L a l ≤ 1
-- Plan: termwise 0 ≤ trim-term ≤ ramp-term (tOf ≥ 0, shellWeight ≥ 0, indicator ∈ {0,1}),
-- then sum over a ≤ ∑_a stRamp L a l = 1 (l ≤ L) or 0 (L < l).


theorem sfw_term (L a j l : ℕ) :
    (0 : ℝ) ≤ (if a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j ∧
        j ≤ (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
      then (1 : ℝ) else 0)
      * SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
      * SphereLib.Slepian.shellWeight L j l ∧
    (if a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j ∧
        j ≤ (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
      then (1 : ℝ) else 0)
      * SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
      * SphereLib.Slepian.shellWeight L j l
      ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
          * SphereLib.Slepian.shellWeight L j l := by
  have htn : 0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_nonneg L a j
  have hsw : 0 ≤ SphereLib.Slepian.shellWeight L j l :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.shellw_nonneg L j l
  by_cases hw : a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j ∧
      j ≤ (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
  · simp only [if_pos hw, one_mul]
    exact ⟨mul_nonneg htn hsw, le_rfl⟩
  · simp only [if_neg hw, zero_mul]
    exact ⟨le_rfl, mul_nonneg htn hsw⟩

theorem sfw_trim_nonneg (L a l : ℕ) :
    0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l := by
  show 0 ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j ∧
          j ≤ (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
        then (1 : ℝ) else 0)
        * SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
        * SphereLib.Slepian.shellWeight L j l
  exact Finset.sum_nonneg (fun j _ => (sfw_term L a j l).1)

theorem sfw_trim_le_ramp (L a l : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l
      ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l := by
  have hh : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
          * SphereLib.Slepian.shellWeight L j l :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stRamp_eq_tOf L a l
  rw [hh]
  show (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j ∧
          j ≤ (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
        then (1 : ℝ) else 0)
        * SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
        * SphereLib.Slepian.shellWeight L j l)
      ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
          * SphereLib.Slepian.shellWeight L j l
  exact Finset.sum_le_sum (fun j _ => (sfw_term L a j l).2)

theorem sfw_ramp_sum_le (L l : ℕ) :
    ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L),
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≤ 1 := by
  by_cases hl : l ≤ L
  · have h2 : ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L),
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l = 1 :=
      SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.h08 L l hl
    exact le_of_eq h2
  · have hlt : L < l := by omega
    have hz : ∀ a : ℕ, SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l = 0 := by
      intro a
      rw [SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stRamp_eq_tOf L a l]
      apply Finset.sum_eq_zero
      intro j hj
      rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L j l hlt,
        mul_zero]
    have h3 : ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L),
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l = 0 :=
      Finset.sum_eq_zero (fun a _ => hz a)
    exact le_trans (le_of_eq h3) zero_le_one

theorem main (L l : ℕ) :
    0 ≤ ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L),
        SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l ∧
    ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L),
        SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun a _ => sfw_trim_nonneg L a l)
  · exact le_trans
      (Finset.sum_le_sum (fun a _ => sfw_trim_le_ramp L a l))
      (sfw_ramp_sum_le L l)


end SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightSumBounds
