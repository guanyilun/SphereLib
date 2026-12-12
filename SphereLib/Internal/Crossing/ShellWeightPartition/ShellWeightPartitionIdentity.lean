import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
open Matrix

/-! leaf SHELLSUM_whole of blueprint SHELLSUM -/

namespace SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity

noncomputable def shellsumStep (L l k : ℕ) : ℝ :=
  Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L k l)

theorem shellsum_telescope (s : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (s j - s (j + 1))) = s 0 - s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem shellsum_shift (L l k : ℕ) (h : l ≤ L) :
    Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L k l) =
      shellsumStep L l (k + 1) := by
  have h1 : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L (k + 1) l =
      Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l) - ((k + 1 : ℕ) : ℝ) :=
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX_eq L l (k + 1) h
  have h2 : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L k l =
      Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l) - ((k : ℕ) : ℝ) :=
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX_eq L l k h
  show Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L k l) =
    Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L (k + 1) l)
  exact congrArg Real.smoothTransition (by rw [h2, h1]; push_cast; ring)

theorem shellsum_step_zero (L l : ℕ) (h : l ≤ L) : shellsumStep L l 0 = 1 := by
  have hcast : (l : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr h
  have hv : (1 : ℝ) ≤ SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l := by
    show (1 : ℝ) ≤ (L : ℝ) + 1 - l
    linarith
  have hlog : (0 : ℝ) ≤ Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hv
  have hx : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L 0 l =
      Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l) - ((0 : ℕ) : ℝ) :=
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX_eq L l 0 h
  have hle : (1 : ℝ) ≤ 1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L 0 l := by
    rw [hx]
    push_cast
    linarith
  exact Real.smoothTransition.one_of_one_le hle

theorem shellsum_bounds (L l j : ℕ) (h : l ≤ L) :
    0 ≤ SphereLib.Slepian.shellWeight L j l ∧ SphereLib.Slepian.shellWeight L j l ≤ 1 := by
  rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L j l h]
  by_cases h1 : j + 1 = SphereLib.Slepian.shellCount L
  · rw [if_pos h1]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [if_neg h1]
    by_cases h2 : SphereLib.Slepian.shellCount L ≤ j
    · rw [if_pos h2]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [if_neg h2]
      have ha : (0 : ℝ) ≤ Real.smoothTransition
          (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l) :=
        Real.smoothTransition.nonneg _
      have hb : Real.smoothTransition
          (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l) ≤ 1 :=
        Real.smoothTransition.le_one _
      have hc : (0 : ℝ) ≤ Real.smoothTransition
          (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l) :=
        Real.smoothTransition.nonneg _
      have hd : Real.smoothTransition
          (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l) ≤ 1 :=
        Real.smoothTransition.le_one _
      have hstep : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l ≤
          1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l := by linarith
      have hm : Real.smoothTransition
          (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l) ≤
          Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l) :=
        Real.smoothTransition.monotone hstep
      constructor <;> linarith

theorem shellsum_sum (L l : ℕ) (h : l ≤ L) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      SphereLib.Slepian.shellWeight L j l) = 1 := by
  have hJ : SphereLib.Slepian.shellCount L = Nat.log 2 (L + 1) + 1 := by
    unfold SphereLib.Slepian.shellCount
    omega
  have hmid : ∀ j < Nat.log 2 (L + 1),
      SphereLib.Slepian.shellWeight L j l = shellsumStep L l j - shellsumStep L l (j + 1) := by
    intro j hj
    rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L j l h]
    have hne : j + 1 ≠ SphereLib.Slepian.shellCount L := by omega
    have hnle : ¬ SphereLib.Slepian.shellCount L ≤ j := by omega
    rw [if_neg hne, if_neg hnle, shellsum_shift L l j h]
    rfl
  have hlast : SphereLib.Slepian.shellWeight L (Nat.log 2 (L + 1)) l =
      shellsumStep L l (Nat.log 2 (L + 1)) := by
    rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L (Nat.log 2 (L + 1)) l h]
    have hj : Nat.log 2 (L + 1) + 1 = SphereLib.Slepian.shellCount L := by omega
    rw [if_pos hj]
    rfl
  have hkey : (∑ j ∈ Finset.range (Nat.log 2 (L + 1)),
        SphereLib.Slepian.shellWeight L j l) =
      (∑ j ∈ Finset.range (Nat.log 2 (L + 1)),
        (shellsumStep L l j - shellsumStep L l (j + 1))) :=
    Finset.sum_congr rfl (fun j hj => hmid j (Finset.mem_range.mp hj))
  have htel : (∑ j ∈ Finset.range (Nat.log 2 (L + 1)),
        (shellsumStep L l j - shellsumStep L l (j + 1))) =
      shellsumStep L l 0 - shellsumStep L l (Nat.log 2 (L + 1)) :=
    shellsum_telescope (fun k => shellsumStep L l k) (Nat.log 2 (L + 1))
  have hstep0 : shellsumStep L l 0 = 1 := shellsum_step_zero L l h
  rw [hJ, Finset.sum_range_succ, hkey, hlast, htel, hstep0]
  ring

theorem main : ∀ (L l : ℕ), l ≤ L →
  (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), SphereLib.Slepian.shellWeight L j l) = 1 ∧
  ∀ j : ℕ, 0 ≤ SphereLib.Slepian.shellWeight L j l ∧ SphereLib.Slepian.shellWeight L j l ≤ 1 := by
  intro L l h
  exact ⟨shellsum_sum L l h, fun j => shellsum_bounds L l j h⟩


end SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
