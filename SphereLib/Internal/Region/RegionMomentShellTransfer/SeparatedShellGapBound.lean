import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellPairTraceIdentity
import SphereLib.Internal.Region.RegionMomentShellTransfer.TraceExpansionByDegree
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimmedShellIndexGap
import SphereLib.Internal.Region.RegionMomentShellTransfer.GeometricSeriesTailBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.TracePairingIdentity
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta assembled -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.SeparatedShellGapBound

theorem de_pair :
    ∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), MeasurableSet Ω → j + 2 ≤ k →
      (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re = - kap Ω L j k := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.ShellPairTraceIdentity.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.ShellPairTraceIdentity.main <;> assumption)

theorem de_expand :
    ∀ (Ω : Set (ℝ × ℝ)) (L a b : ℕ),
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re =
        ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j) * ((if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L b k) *
            (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.TraceExpansionByDegree.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.TraceExpansionByDegree.main <;> assumption)

theorem de_gap :
    ∀ (L a b j k : ℕ), a < b → a * stM L + stB L ≤ j → j ≤ (a + 1) * stM L - stB L →
      b * stM L + stB L ≤ k → j + 2 * stB L ≤ k := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.TrimmedShellIndexGap.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.TrimmedShellIndexGap.main <;> assumption)

theorem de_geom :
    ∀ (L a b : ℕ), a < b →
      ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k)
        ≤ 4 * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.GeometricSeriesTailBound.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.GeometricSeriesTailBound.main <;> assumption)

theorem de_assemble :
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
        ≤ C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.TracePairingIdentity.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.TracePairingIdentity.main <;> assumption)

theorem main :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a b : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → a ≠ b →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 :=
  de_assemble de_pair de_expand de_gap de_geom


end SphereLib.Internal.Region.RegionMomentShellTransfer.SeparatedShellGapBound
