import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-! leaf SHELLTRANS3_tk_finite of blueprint SHELLTRANS3 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.FiniteInitialCellBound

-- SHELLTRANS3_tk_finite: uniform bound for finitely many pairs (L, a) with L < L₀, a < stQ L.
-- No imports (added by the judge); fully qualified names; `theorem main` at the end.
-- Plan: the witness is K₀ = Σ_{L < L₀} Σ_{a < stQ L} |x L a| * (stM L : ℝ) ≥ 0, which
-- dominates each summand; since (L : ℝ) + 1 ≥ 1 and 0 < stM L, division gives the claim.

theorem tkf_stB_ge_one (L : ℕ) :
    1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L :=
  le_max_left 1 _

theorem tkf_stM_val (L : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
      = (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) ^ 2 :=
  rfl

theorem tkf_stM_ge_one (L : ℕ) :
    1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  rw [tkf_stM_val]
  refine Nat.one_le_pow 2 (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) ?_
  exact lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) (tkf_stB_ge_one L)

theorem tkf_stM_pos (L : ℕ) :
    0 < (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) := by
  have h : 0 < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
    lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) (tkf_stM_ge_one L)
  exact Nat.cast_pos.mpr h

/-- The candidate constant: the sum of |x L a| * stM L over the relevant finite set of pairs. -/
noncomputable def tkfK (x : ℕ → ℕ → ℝ) (L₀ : ℕ) : ℝ :=
  ∑ L ∈ Finset.range L₀,
    ∑ a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L),
      |x L a| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)

theorem tkf_term_nonneg (x : ℕ → ℕ → ℝ) (i j : ℕ) :
    0 ≤ |x i j| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM i : ℝ) :=
  mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem tkfK_nonneg (x : ℕ → ℕ → ℝ) (L₀ : ℕ) : 0 ≤ tkfK x L₀ := by
  apply Finset.sum_nonneg
  intro L _
  apply Finset.sum_nonneg
  intro a _
  exact tkf_term_nonneg x L a

theorem tkfK_le (x : ℕ → ℕ → ℝ) (L₀ L a : ℕ) (hL : L < L₀)
    (ha : a < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L) :
    |x L a| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ≤ tkfK x L₀ := by
  have hmema : a ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L) :=
    Finset.mem_range.mpr ha
  have hinner :
      |x L a| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)
        ≤ ∑ a' ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L),
          |x L a'| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) :=
    Finset.single_le_sum
      (f := fun j => |x L j| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ))
      (fun j _ => tkf_term_nonneg x L j) hmema
  refine le_trans hinner ?_
  change (∑ a' ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L),
      |x L a'| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) ≤ tkfK x L₀
  exact Finset.single_le_sum
    (f := fun i =>
      ∑ a' ∈ Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ i),
        |x i a'| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM i : ℝ))
    (fun i _ => Finset.sum_nonneg (fun j _ => tkf_term_nonneg x i j))
    (Finset.mem_range.mpr hL)

theorem main (x : ℕ → ℕ → ℝ) (L₀ : ℕ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ L a : ℕ, L < L₀ →
      a < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L →
      |x L a| ≤ K₀ * (((L : ℝ) + 1)
        / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)) := by
  refine ⟨tkfK x L₀, tkfK_nonneg x L₀, ?_⟩
  intro L a hL ha
  have hMpos : 0 < (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) :=
    tkf_stM_pos L
  have hKle : |x L a| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)
      ≤ tkfK x L₀ :=
    tkfK_le x L₀ L a hL ha
  have hone : (1:ℝ) ≤ (L : ℝ) + 1 := by
    have h : (1:ℕ) ≤ L + 1 := by omega
    exact_mod_cast h
  have hKK : tkfK x L₀ ≤ tkfK x L₀ * ((L : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left hone (tkfK_nonneg x L₀)
    rwa [mul_one] at h
  have hstep : |x L a| * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)
      ≤ tkfK x L₀ * ((L : ℝ) + 1) :=
    le_trans hKle hKK
  have h5 : |x L a| ≤ tkfK x L₀ * ((L : ℝ) + 1)
      / (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) :=
    (le_div_iff₀ hMpos).mpr hstep
  rw [mul_div_assoc] at h5
  exact h5


end SphereLib.Internal.Region.RegionMomentShellTransfer.FiniteInitialCellBound
