import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial_sr_profile of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.RadialWeightProfileBounds

theorem main :
    ∀ (L : ℕ), 2 ≤ SphereLib.Slepian.shellCount L →
    (∀ l, 0 ≤ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ≤ 1) ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 1) = 0 ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 2) = 0 := by
  intro L hJ
  have hzero : ∀ (l : ℕ), L < l →
      SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l = 0 ∧
      SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l = 0 := by
    intro l hl
    exact ⟨SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L
        (SphereLib.Slepian.shellCount L - 2) l hl,
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L
        (SphereLib.Slepian.shellCount L - 1) l hl⟩
  have hnonneg : ∀ (l : ℕ), 0 ≤
      SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
      SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l := by
    intro l
    exact add_nonneg
      (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.shellw_nonneg L
        (SphereLib.Slepian.shellCount L - 2) l)
      (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.shellw_nonneg L
        (SphereLib.Slepian.shellCount L - 1) l)
  have hle : ∀ (l : ℕ),
      SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
      SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l ≤ 1 := by
    intro l
    by_cases hl : l ≤ L
    · have hsum : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          SphereLib.Slepian.shellWeight L j l) = 1 :=
        SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.shellsum_sum L l hl
      have hpair : SphereLib.Slepian.shellCount L - 2 ≠ SphereLib.Slepian.shellCount L - 1 := by
        omega
      have hsub : ({SphereLib.Slepian.shellCount L - 2, SphereLib.Slepian.shellCount L - 1} : Finset ℕ) ⊆
          Finset.range (SphereLib.Slepian.shellCount L) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact Finset.mem_range.mpr (by omega)
        · rw [hx]; exact Finset.mem_range.mpr (by omega)
      have hsubset : (∑ x ∈ ({SphereLib.Slepian.shellCount L - 2, SphereLib.Slepian.shellCount L - 1} : Finset ℕ),
            SphereLib.Slepian.shellWeight L x l) ≤
          (∑ x ∈ Finset.range (SphereLib.Slepian.shellCount L), SphereLib.Slepian.shellWeight L x l) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ =>
          SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.shellw_nonneg L x l)
      have hpairsum : (∑ x ∈ ({SphereLib.Slepian.shellCount L - 2, SphereLib.Slepian.shellCount L - 1} : Finset ℕ),
          SphereLib.Slepian.shellWeight L x l) =
          SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
          SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l :=
        Finset.sum_pair hpair
      linarith
    · have hl' : L < l := by omega
      have hz := hzero l hl'
      linarith [hz.1, hz.2, hnonneg l]
  refine ⟨?_, ?_, ?_⟩
  · intro l
    exact ⟨hnonneg l, hle l⟩
  · show SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) (L + 1) +
        SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) (L + 1) = 0
    have h := hzero (L + 1) (by omega : L < L + 1)
    rw [h.1, h.2, add_zero]
  · show SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) (L + 2) +
        SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) (L + 2) = 0
    have h := hzero (L + 2) (by omega : L < L + 2)
    rw [h.1, h.2, add_zero]


end SphereLib.Internal.Region.RegionMomentShellTransfer.RadialWeightProfileBounds
