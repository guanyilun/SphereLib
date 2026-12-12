import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceToIntegral
import SphereLib.Internal.Region.RegionMomentShellTransfer.RadialWeightProfileBounds
import SphereLib.Internal.Region.RegionMomentShellTransfer.RadialLaplacianBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.RadialIntegralEstimate
import SphereLib.Internal.Region.RegionMomentShellTransfer.RadialTopShellEstimate
import SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial assembled -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellRadialCancellation

theorem sr_trace :
    ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      j + 4 ≤ SphereLib.Slepian.shellCount L →
      |kap Ω L j (SphereLib.Slepian.shellCount L - 2) + kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤
        4 * P * ∫ u in (0:ℝ)..Real.pi, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j) u * SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) u| * u * Real.sin u := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceToIntegral.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceToIntegral.main <;> assumption)

theorem sr_profile :
    ∀ (L : ℕ), 2 ≤ SphereLib.Slepian.shellCount L →
      (∀ l, 0 ≤ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ≤ 1) ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 1) = 0 ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 2) = 0 := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.RadialWeightProfileBounds.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.RadialWeightProfileBounds.main <;> assumption)

theorem sr_lap :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℕ), 4 ≤ SphereLib.Slepian.shellCount L →
      (∀ l, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l| ≤ M / ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 2) ∧ (∀ l, l < L + 1 - 2 * ((2:ℕ) ^ (SphereLib.Slepian.shellCount L - 2)) - 1 → SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l = 0) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.RadialLaplacianBound.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.RadialLaplacianBound.main <;> assumption)

theorem sr_radial :
    ∀ (C₁ C₂ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ → ∃ K : ℝ, 0 ≤ K ∧ ∀ (L j : ℕ) (b e : ℝ → ℝ) (w : ℝ), 0 < w →
      4 * (2:ℕ) ^ j ≤ L + 1 → Continuous b → Continuous e → (∀ u, (1 - Real.cos u) * b u = e u) →
      (∫ u in (0:ℝ)..Real.pi, b u ^ 2 * Real.sin u) ≤ C₁ * ((L:ℝ) + 1) * w →
      (∫ u in (0:ℝ)..Real.pi, e u ^ 2 * Real.sin u) ≤ C₂ * ((L:ℝ) + 1) / w ^ 3 →
      (∫ u in (0:ℝ)..Real.pi, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j) u * b u| * u * Real.sin u) ≤ K * ((L:ℝ) + 1) * 2 ^ j / w := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.RadialIntegralEstimate.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.RadialIntegralEstimate.main <;> assumption)

theorem sr_assemble :
    (∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      j + 4 ≤ SphereLib.Slepian.shellCount L →
      |kap Ω L j (SphereLib.Slepian.shellCount L - 2) + kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤
        4 * P * ∫ u in (0:ℝ)..Real.pi, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j) u * SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) u| * u * Real.sin u) →
    (∀ (L : ℕ), 2 ≤ SphereLib.Slepian.shellCount L →
      (∀ l, 0 ≤ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ≤ 1) ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 1) = 0 ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 2) = 0) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℕ), 4 ≤ SphereLib.Slepian.shellCount L →
      (∀ l, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l| ≤ M / ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 2) ∧ (∀ l, l < L + 1 - 2 * ((2:ℕ) ^ (SphereLib.Slepian.shellCount L - 2)) - 1 → SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l = 0)) →
    (∀ (C₁ C₂ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ → ∃ K : ℝ, 0 ≤ K ∧ ∀ (L j : ℕ) (b e : ℝ → ℝ) (w : ℝ), 0 < w →
      4 * (2:ℕ) ^ j ≤ L + 1 → Continuous b → Continuous e → (∀ u, (1 - Real.cos u) * b u = e u) →
      (∫ u in (0:ℝ)..Real.pi, b u ^ 2 * Real.sin u) ≤ C₁ * ((L:ℝ) + 1) * w →
      (∫ u in (0:ℝ)..Real.pi, e u ^ 2 * Real.sin u) ≤ C₂ * ((L:ℝ) + 1) / w ^ 3 →
      (∫ u in (0:ℝ)..Real.pi, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j) u * b u| * u * Real.sin u) ≤ K * ((L:ℝ) + 1) * 2 ^ j / w) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
j + 4 ≤ SphereLib.Slepian.shellCount L →
|kap Ω L j (SphereLib.Slepian.shellCount L - 2) + kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ (SphereLib.Slepian.shellCount L - 2) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.RadialTopShellEstimate.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.RadialTopShellEstimate.main <;> assumption)

theorem main :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
j + 4 ≤ SphereLib.Slepian.shellCount L →
|kap Ω L j (SphereLib.Slepian.shellCount L - 2) + kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ (SphereLib.Slepian.shellCount L - 2) :=
  sr_assemble sr_trace sr_profile sr_lap sr_radial


end SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellRadialCancellation
