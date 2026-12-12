import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_top_two of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_top -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.TopTwoShellIndexCharacterization

-- SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_top_two
-- Goal: ∀ (L k : ℕ), k < shellCount L → ((L:ℝ)+1)/4 < (2:ℝ)^k →
--         k + 2 = shellCount L ∨ k + 1 = shellCount L
--
-- Proof idea (pure arithmetic on shellCount L = 1 + Nat.log 2 (L+1)):
--   Let n = Nat.log 2 (L + 1), so shellCount L = n + 1 and 2^n ≤ L + 1.
--   From ((L:ℝ)+1)/4 < (2:ℝ)^k we get L + 1 < 2^(k+2) in ℕ, hence
--   2^n ≤ L+1 < 2^(k+2), so n < k+2.  Together with k < shellCount L = n+1
--   we get k ≤ n ≤ k+1, i.e. n = k or n = k+1, i.e.
--   k + 1 = n + 1 = shellCount L or k + 2 = n + 1 = shellCount L.

theorem main (L k : ℕ) (hk : k < SphereLib.Slepian.shellCount L)
    (hb : ((L : ℝ) + 1) / 4 < (2 : ℝ) ^ k) :
    k + 2 = SphereLib.Slepian.shellCount L ∨ k + 1 = SphereLib.Slepian.shellCount L := by
  -- shellCount L = Nat.log 2 (L + 1) + 1
  have hval : SphereLib.Slepian.shellCount L = Nat.log 2 (L + 1) + 1 :=
    (SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_val L).trans
      (Nat.add_comm 1 (Nat.log 2 (L + 1)))
  -- The real inequality becomes a natural inequality: L + 1 < 2 ^ (k + 2)
  have hcast : L + 1 < 2 ^ (k + 2) := by
    have h4 : (0:ℝ) < 4 := by norm_num
    have ha : ((L : ℝ) + 1) < (2 : ℝ) ^ k * 4 := (div_lt_iff₀ h4).mp hb
    have hpow : (2:ℝ) ^ k * (4:ℝ) = (2:ℝ) ^ (k + 2) := by
      rw [show (4:ℝ) = (2:ℝ) ^ 2 by norm_num, ← pow_add]
    have hre : ((L : ℝ) + 1) < (2 : ℝ) ^ (k + 2) := by rwa [hpow] at ha
    exact_mod_cast hre
  -- Lower bound for Nat.log: 2 ^ Nat.log 2 (L + 1) ≤ L + 1
  have hlog : 2 ^ Nat.log 2 (L + 1) ≤ L + 1 :=
    Nat.pow_log_le_self 2 (show L + 1 ≠ 0 by omega)
  -- Hence Nat.log 2 (L + 1) < k + 2
  have h1 : Nat.log 2 (L + 1) < k + 2 :=
    (Nat.pow_lt_pow_iff_right (show 1 < (2:ℕ) by norm_num)).mp
      (lt_of_le_of_lt hlog hcast)
  -- And k < Nat.log 2 (L + 1) + 1 from the hypothesis
  have h2 : k < Nat.log 2 (L + 1) + 1 := by rw [← hval]; exact hk
  -- k ≤ Nat.log 2 (L + 1) ≤ k + 1 gives the two cases
  rw [hval]
  omega


end SphereLib.Internal.Region.RegionMomentShellTransfer.TopTwoShellIndexCharacterization
