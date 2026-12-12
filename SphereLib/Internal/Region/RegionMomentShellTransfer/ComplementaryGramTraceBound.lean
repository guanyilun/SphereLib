import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_lam of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.ComplementaryGramTraceBound

theorem main : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
(SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L).trace.re ≤ C * P * ((L : ℝ) + 1) * (stM L : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval_self_le0
  refine ⟨C, hC0, ?_⟩
  intro Ω P L a hΩ hP hcb
  classical
  -- the trimmed window of block `a`: shells `aM + b <= j <= (a+1)M - b`
  have hwin : ∀ j : ℕ, (j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
        (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L))
      ↔ (j < SphereLib.Slepian.shellCount L ∧ a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L) := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_range]
  -- the trim window is pointwise the indicator of the window times `tOf`
  have hpoint : ∀ j, j < SphereLib.Slepian.shellCount L →
      (fun j => (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0) * tOf L a j) j
        = (if j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
            (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L) then tOf L a j else 0) := by
    intro j hj
    by_cases h : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
    · have hmem : j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L) := (hwin j).2 ⟨hj, h⟩
      simp [h, hmem]
    · have hnmem : j ∉ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L) := by
        intro hx
        exact h ((hwin j).1 hx).2
      simp [h, hnmem]
  -- `dmT` of the trim weights is exactly the degree multiplier of `stTrim L a`
  have hdm : SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT L
        (fun j => (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0) * tOf L a j)
      = SphereLib.Slepian.degreeMultiplier L (stTrim L a) := by
    rw [SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT_eq]
    refine congrArg (SphereLib.Slepian.degreeMultiplier L) ?_
    funext l
    rfl
  -- the target trace is `tval` of the trim weights
  have htrace : (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L).trace.re
      = SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L
          (fun j => (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0) * tOf L a j)
          (fun j => (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0) * tOf L a j) := by
    unfold SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval
    rw [← hdm]
  -- the window has at most `stM L` shells
  have hN : ((a + 1) * stM L - stB L) + 1 - (a * stM L + stB L) ≤ stM L := by
    have h3 : (a + 1) * stM L = a * stM L + stM L := by
      rw [Nat.add_mul, Nat.one_mul]
    have hb : 1 ≤ stB L := le_max_left 1 _
    have key : ∀ (k M b : ℕ), 1 ≤ b → (k + M - b) + 1 - (k + b) ≤ M := by
      intro k M b hbb
      omega
    rw [h3]
    exact key (a * stM L) (stM L) (stB L) hb
  have hcard : ((Finset.range (SphereLib.Slepian.shellCount L)).filter
        (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L)).card ≤ stM L := by
    have hsub : (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L)
        ⊆ Finset.Icc (a * stM L + stB L) ((a + 1) * stM L - stB L) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
      exact ⟨hj.2.1, hj.2.2⟩
    have h1 : ((Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L)).card
        ≤ ((a + 1) * stM L - stB L) + 1 - (a * stM L + stB L) := by
      have h1a := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1a
      exact h1a
    exact le_trans h1 hN
  -- SUBMASS self bound on the window
  have hmain : SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L
        (fun j => if j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
            (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L) then tOf L a j else 0)
        (fun j => if j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
            (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L) then tOf L a j else 0)
      ≤ C * P * ((L : ℝ) + 1) *
          (((Finset.range (SphereLib.Slepian.shellCount L)).filter
            (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L)).card : ℕ) := by
    refine hC Ω P L ((Finset.range (SphereLib.Slepian.shellCount L)).filter
        (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L)) (tOf L a) hΩ hP hcb
      (fun j hj => Finset.mem_range.2 ((hwin j).1 hj).1) ?_
    intro j hj
    exact ⟨SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_nonneg L a j,
      SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_le_one L a j⟩
  -- assemble
  have htv : SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L
        (fun j => (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0) * tOf L a j)
        (fun j => (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0) * tOf L a j)
      = SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L
          (fun j => if j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
              (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L) then tOf L a j else 0)
          (fun j => if j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
              (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L) then tOf L a j else 0) :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval_congr Ω L _ _ _ _ hpoint hpoint
  have hnn : (0:ℝ) ≤ C * P * ((L : ℝ) + 1) := by positivity
  have hfin : C * P * ((L : ℝ) + 1) *
        (((((Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun x => a * stM L + stB L ≤ x ∧ x ≤ (a + 1) * stM L - stB L)).card : ℕ) : ℝ))
      ≤ C * P * ((L : ℝ) + 1) * (stM L : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hnn
  rw [htrace, htv]
  exact le_trans hmain hfin


end SphereLib.Internal.Region.RegionMomentShellTransfer.ComplementaryGramTraceBound
