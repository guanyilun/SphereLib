import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Crossing.SubshellMomentMassBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_assemble of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.FullMomentTraceComparison

theorem main
    (hmat : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℝ) (n : ℕ),
      G.IsHermitian → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
      (∀ i, 0 ≤ d i ∧ d i ≤ 1) → 1 ≤ n →
      |(((1 - G) * G) ^ n).trace.re -
          (((1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G) ^ n).trace.re|
        ≤ 5 * (n : ℝ) * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re +
          (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re))
    (hpsd : ∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω → (SphereLib.Slepian.regionGram Ω L).IsHermitian ∧
      ∀ x : SphereLib.Slepian.HarmonicIndex L → ℂ, 0 ≤ (star x ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ x)).re)
    (hw : ∀ (L l : ℕ), 0 ≤ ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l ∧ ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l ≤ 1)
    (hgadd : ∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω → SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1)
    (htr : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.regionGram Ωᶜ L).trace.re +
        (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
    |SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n (fun _ => 1) - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n (fun l => ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l)|
      ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L : ℝ) := by
  obtain ⟨C, hC0, hCtr⟩ := htr
  refine ⟨5 * C, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) hC0
  · intro Ω P L n hmeas hP hcb hn
    have hcomp : MeasurableSet (Ωᶜ) := MeasurableSet.compl hmeas
    have hG : SphereLib.Slepian.regionGram Ωᶜ L = 1 - SphereLib.Slepian.regionGram Ω L :=
      eq_sub_of_add_eq' (hgadd Ω L hmeas)
    have hD : Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L =>
        (((1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a (i.1 : ℕ)) : ℝ) : ℂ))
        = SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l) := rfl
    have hsplit : SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l)
        + SphereLib.Slepian.degreeMultiplier L (fun l => ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l) = 1 := by
      have hadd := SphereLib.Internal.Crossing.SubshellMomentMassBound.dm_add L
        (fun l => 1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l)
        (fun l => ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l)
      have hconv : (fun l : ℕ => (1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l) + ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l)
          = (fun _ => (1 : ℝ)) := funext (fun l => by ring)
      rw [← hadd, hconv]
      exact SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity.hF_one L
    have hF : (1 : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ)
        - Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L =>
            (((1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a (i.1 : ℕ)) : ℝ) : ℂ))
        = SphereLib.Slepian.degreeMultiplier L (fun l => ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l) := by
      rw [hD]
      exact (eq_sub_of_add_eq' hsplit).symm
    have hdmem : ∀ i : SphereLib.Slepian.HarmonicIndex L,
        0 ≤ (1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a (i.1 : ℕ)) ∧
          (1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a (i.1 : ℕ)) ≤ 1 := by
      intro i
      have hwi := hw L (i.1 : ℕ)
      constructor <;> linarith
    have hmat' := hmat (G := SphereLib.Slepian.regionGram Ω L)
      (d := fun i => 1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a (i.1 : ℕ)) (n := n)
      (hpsd Ω L hmeas).1 (hpsd Ω L hmeas).2
      (fun x => by rw [← hG]; exact (hpsd Ωᶜ L hcomp).2 x) hdmem hn
    rw [← hG] at hmat'
    -- e1 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom (fun _ => 1) = tr((Gᶜ G)^n)
    have e1 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n (fun _ => 1)
        = ((SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.regionGram Ω L) ^ n).trace.re := by
      show ((SphereLib.Slepian.degreeMultiplier L (fun _ => 1) * SphereLib.Slepian.regionGram Ωᶜ L *
          SphereLib.Slepian.degreeMultiplier L (fun _ => 1) * SphereLib.Slepian.regionGram Ω L) ^ n).trace.re
          = ((SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.regionGram Ω L) ^ n).trace.re
      rw [SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity.hF_one L]
      simp
    have e2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n (fun l => ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l)
        = (((1 - Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L =>
              (((1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a (i.1 : ℕ)) : ℝ) : ℂ)))
            * SphereLib.Slepian.regionGram Ωᶜ L
            * (1 - Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L =>
              (((1 - ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a (i.1 : ℕ)) : ℝ) : ℂ)))
            * SphereLib.Slepian.regionGram Ω L) ^ n).trace.re := by
      show ((SphereLib.Slepian.degreeMultiplier L (fun l => ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l) *
          SphereLib.Slepian.regionGram Ωᶜ L *
          SphereLib.Slepian.degreeMultiplier L (fun l => ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L), SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs.stTrim L a l) *
          SphereLib.Slepian.regionGram Ω L) ^ n).trace.re = _
      rw [← hF]
    rw [e1, e2]
    refine le_trans hmat' ?_
    have hle := hCtr Ω P L hmeas hP hcb
    rw [← hD] at hle
    have h5 : (0:ℝ) ≤ 5 * (n : ℝ) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hle h5) ?_
    refine le_of_eq ?_
    ring


end SphereLib.Internal.Region.RegionMomentShellTransfer.FullMomentTraceComparison
