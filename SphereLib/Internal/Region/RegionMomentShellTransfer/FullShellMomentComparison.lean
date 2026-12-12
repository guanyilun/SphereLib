import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.PositiveMatrixMomentBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.RegionGramPositiveSemidefinite
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightSumBounds
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellTraceDecomposition
import SphereLib.Internal.Region.RegionMomentShellTransfer.FullMomentTraceComparison
import SphereLib.Internal.CapMoments.RegionGramProperties
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_full assembled -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.FullShellMomentComparison

theorem sf_mat :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℝ) (n : ℕ),
      G.IsHermitian → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
      (∀ i, 0 ≤ d i ∧ d i ≤ 1) → 1 ≤ n →
      |(((1 - G) * G) ^ n).trace.re -
          (((1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G) ^ n).trace.re|
        ≤ 5 * (n : ℝ) * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re +
          (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.PositiveMatrixMomentBound.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.PositiveMatrixMomentBound.main <;> assumption)

theorem sf_psd :
    ∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω → (SphereLib.Slepian.regionGram Ω L).IsHermitian ∧
      ∀ x : SphereLib.Slepian.HarmonicIndex L → ℂ, 0 ≤ (star x ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ x)).re := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.RegionGramPositiveSemidefinite.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.RegionGramPositiveSemidefinite.main <;> assumption)

theorem sf_weights :
    ∀ (L l : ℕ), 0 ≤ ∑ a ∈ Finset.range (stQ L), stTrim L a l ∧ ∑ a ∈ Finset.range (stQ L), stTrim L a l ≤ 1 := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightSumBounds.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightSumBounds.main <;> assumption)

theorem sf_traces :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.regionGram Ωᶜ L).trace.re +
        (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.ShellTraceDecomposition.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.ShellTraceDecomposition.main <;> assumption)

theorem sf_assemble :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℝ) (n : ℕ),
      G.IsHermitian → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
      (∀ i, 0 ≤ d i ∧ d i ≤ 1) → 1 ≤ n →
      |(((1 - G) * G) ^ n).trace.re -
          (((1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G) ^ n).trace.re|
        ≤ 5 * (n : ℝ) * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re +
          (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)) →
    (∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω → (SphereLib.Slepian.regionGram Ω L).IsHermitian ∧
      ∀ x : SphereLib.Slepian.HarmonicIndex L → ℂ, 0 ≤ (star x ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ x)).re) →
    (∀ (L l : ℕ), 0 ≤ ∑ a ∈ Finset.range (stQ L), stTrim L a l ∧ ∑ a ∈ Finset.range (stQ L), stTrim L a l ≤ 1) →
    (∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω → SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.regionGram Ωᶜ L).trace.re +
        (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
        |stMom Ω L n (fun _ => 1) - stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)|
          ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.FullMomentTraceComparison.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.FullMomentTraceComparison.main <;> assumption)

theorem main :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
        |stMom Ω L n (fun _ => 1) - stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)|
          ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ) :=
  fun htop => sf_assemble sf_mat sf_psd sf_weights
    SphereLib.Internal.CapMoments.RegionGramProperties.gram_add_compl (sf_traces htop)


end SphereLib.Internal.Region.RegionMomentShellTransfer.FullShellMomentComparison
