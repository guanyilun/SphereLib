import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
import SphereLib.Internal.Crossing.DisjointShellWeights
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_disj of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.DisjointTrimWeights

theorem dd_gap (M B : ℕ) (a c j k : ℕ) (hac : a < c) (hB : 1 ≤ B)
    (hj1 : a * M + B ≤ j) (hj2 : j ≤ (a + 1) * M - B) (hk : c * M + B ≤ k) :
    j + 2 ≤ k := by
  have hmul : (a + 1) * M ≤ c * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hac)
  have hk2 : (a + 1) * M + B ≤ k := Nat.le_trans (Nat.add_le_add_right hmul B) hk
  have hle1 : B ≤ j := Nat.le_trans (Nat.le_add_left B (a * M)) hj1
  have hle2 : j ≤ (a + 1) * M := Nat.le_trans hj2 (Nat.sub_le ((a + 1) * M) B)
  have hBle : B ≤ (a + 1) * M := Nat.le_trans hle1 hle2
  have hadd : j + B ≤ (a + 1) * M := (Nat.le_sub_iff_add_le hBle).mp hj2
  have hstep : j + B + B ≤ k := Nat.le_trans (Nat.add_le_add_right hadd B) hk2
  have h2B : j + 2 * B ≤ k := by omega
  have h2 : 2 ≤ 2 * B := by omega
  exact Nat.le_trans (Nat.add_le_add_left h2 j) h2B

theorem dd_term_zero (L a c l j k : ℕ) (hac : a < c) :
    ((if a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j ∧
        j ≤ (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L then (1 : ℝ) else 0)
        * SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
        * SphereLib.Slepian.shellWeight L j l) *
      ((if c * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ k ∧
        k ≤ (c + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L then (1 : ℝ) else 0)
        * SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L c k
        * SphereLib.Slepian.shellWeight L k l) = 0 := by
  split_ifs with h1 h2
  · have hgap : j + 2 ≤ k :=
      dd_gap (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L)
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) a c j k hac
        (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stB_ge_one L)
        h1.1 h1.2 h2.1
    have hsd : SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l = 0 :=
      SphereLib.Internal.Crossing.DisjointShellWeights.main L j k l hgap
    simp only [one_mul]
    have hre : SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
        * SphereLib.Slepian.shellWeight L j l
        * (SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L c k
            * SphereLib.Slepian.shellWeight L k l) =
        (SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L a j
          * SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.tOf L c k)
        * (SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l) := by ring
    rw [hre, hsd, mul_zero]
  · simp only [zero_mul, mul_zero]
  · simp only [zero_mul, mul_zero]
  · simp only [zero_mul, mul_zero]

theorem dd_lt (L a c l : ℕ) (hac : a < c) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l *
      SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L c l = 0 := by
  unfold SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim
  rw [Finset.sum_mul_sum]
  exact Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => dd_term_zero L a c l j k hac))

theorem main : ∀ (L a b l : ℕ), a ≠ b →
    SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l *
      SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L b l = 0 := by
  intro L a b l hab
  rcases hab.lt_or_gt with hlt | hlt
  · exact dd_lt L a b l hlt
  · rw [mul_comm]
    exact dd_lt L b a l hlt


end SphereLib.Internal.Region.RegionMomentShellTransfer.DisjointTrimWeights
