import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TopTwoShellIndexCharacterization
import SphereLib.Internal.Region.RegionMomentShellTransfer.VanishingBeyondShellRange
import SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellRadialCancellation
import SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceCombination
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_top assembled -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellPairInteractionBound

theorem st_top_two :
    ∀ (L k : ℕ), k < SphereLib.Slepian.shellCount L → ((L : ℝ) + 1) / 4 < (2 : ℝ) ^ k → k + 2 = SphereLib.Slepian.shellCount L ∨ k + 1 = SphereLib.Slepian.shellCount L := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.TopTwoShellIndexCharacterization.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.TopTwoShellIndexCharacterization.main <;> assumption)

theorem st_beyond :
    ∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), SphereLib.Slepian.shellCount L ≤ k → kap Ω L j k = 0 := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.VanishingBeyondShellRange.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.VanishingBeyondShellRange.main <;> assumption)

theorem st_radial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      j + 4 ≤ SphereLib.Slepian.shellCount L →
      |kap Ω L j (SphereLib.Slepian.shellCount L - 2) + kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ (SphereLib.Slepian.shellCount L - 2) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellRadialCancellation.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellRadialCancellation.main <;> assumption)

theorem st_assemble :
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
    |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceCombination.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceCombination.main <;> assumption)

theorem main :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
    |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k :=
  st_assemble SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.couple_kap SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.kap_nonpos_of_le SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.shellmass_kap_abs st_top_two st_beyond st_radial


end SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellPairInteractionBound
