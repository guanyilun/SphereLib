import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_geom of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.GeometricSeriesTailBound

-- SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_geom: geometric bound for the
-- decoupled double sum over two windows a < b.
-- The double sum factorizes into (sum over the a-window of 2^j) times
-- (sum over the b-window of 2^(-k)); the two windows are separated by 2 * stB L,
-- so the product is at most 4 * (2 ^ (-2 * stB L)).

-- Auxiliary: (2:ℝ) ^ x * 2 = (2:ℝ) ^ (x + 1).
lemma two_pow_succ_mul (x : ℕ) : (2:ℝ) ^ x * 2 = (2:ℝ) ^ (x + 1) := by
  rw [pow_succ]

-- Auxiliary: 4 = (2:ℝ) ^ 2.
lemma two_pow_two : (2:ℝ) ^ 2 = 4 := by norm_num

-- Sum of the geometric series 2^0 + ... + 2^(n-1) in the reals.
lemma geom_two_sum (n : ℕ) : (∑ i ∈ Finset.range n, (2:ℝ) ^ i) = (2:ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

-- Pull the constant factor out of ((2:ℝ) ^ (m + k))⁻¹.
lemma inv_two_pow_add (m k : ℕ) : (((2:ℝ) ^ (m + k)))⁻¹ = ((2:ℝ) ^ m)⁻¹ * ((2:ℝ) ^ k)⁻¹ := by
  rw [pow_add, _root_.mul_inv_rev, mul_comm]

-- The a-window contributes at most 2 ^ ((a+1) * M - B + 1).
lemma sum_A_le (M B N : ℕ) (a : ℕ) :
    (∑ j ∈ Finset.range N,
      (if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (1 : ℝ) else 0) * (2 : ℝ) ^ j)
      ≤ (2 : ℝ) ^ ((a + 1) * M - B + 1) := by
  have hite : ∀ j : ℕ,
      (if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (1 : ℝ) else 0) * (2 : ℝ) ^ j
        = if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (2 : ℝ) ^ j else 0 := by
    intro j
    by_cases h : a * M + B ≤ j ∧ j ≤ (a + 1) * M - B
    · simp [h]
    · simp [h]
  have hsum : (∑ j ∈ Finset.range N,
      (if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (1 : ℝ) else 0) * (2 : ℝ) ^ j)
      = ∑ j ∈ Finset.range N,
          (if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (2 : ℝ) ^ j else 0) :=
    Finset.sum_congr rfl (fun j _ => hite j)
  rw [hsum, ← Finset.sum_filter]
  have hsub : (Finset.range N).filter (fun j : ℕ => a * M + B ≤ j ∧ j ≤ (a + 1) * M - B)
      ⊆ Finset.range ((a + 1) * M - B + 1) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_range]
    omega
  have h1 : (∑ j ∈ (Finset.range N).filter (fun j : ℕ => a * M + B ≤ j ∧ j ≤ (a + 1) * M - B),
        (2 : ℝ) ^ j) ≤ ∑ j ∈ Finset.range ((a + 1) * M - B + 1), (2 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (i : ℕ) _ _ => pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) i)
  rw [geom_two_sum] at h1
  have h2 : (2 : ℝ) ^ ((a + 1) * M - B + 1) - 1 ≤ (2 : ℝ) ^ ((a + 1) * M - B + 1) :=
    by linarith
  exact le_trans h1 h2

-- The b-window contributes at most ((2:ℝ) ^ (b * M + B))⁻¹ * 2.
lemma sum_B_le (M B N : ℕ) (b : ℕ) :
    (∑ k ∈ Finset.range N,
      (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0) * ((2 : ℝ) ^ k)⁻¹)
      ≤ ((2 : ℝ) ^ (b * M + B))⁻¹ * 2 := by
  have hite : ∀ k : ℕ,
      (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0) * ((2 : ℝ) ^ k)⁻¹
        = if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then ((2 : ℝ) ^ k)⁻¹ else 0 := by
    intro k
    by_cases h : b * M + B ≤ k ∧ k ≤ (b + 1) * M - B
    · simp [h]
    · simp [h]
  have hsum : (∑ k ∈ Finset.range N,
      (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0) * ((2 : ℝ) ^ k)⁻¹)
      = ∑ k ∈ Finset.range N,
          (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then ((2 : ℝ) ^ k)⁻¹ else 0) :=
    Finset.sum_congr rfl (fun k _ => hite k)
  rw [hsum, ← Finset.sum_filter]
  have hsub : (Finset.range N).filter (fun k : ℕ => b * M + B ≤ k ∧ k ≤ (b + 1) * M - B)
      ⊆ Finset.Ico (b * M + B) N := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_Ico]
    omega
  have h1 : (∑ k ∈ (Finset.range N).filter (fun k : ℕ => b * M + B ≤ k ∧ k ≤ (b + 1) * M - B),
        ((2 : ℝ) ^ k)⁻¹) ≤ ∑ k ∈ Finset.Ico (b * M + B) N, ((2 : ℝ) ^ k)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (i : ℕ) _ _ => inv_nonneg.mpr (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) i))
  rw [Finset.sum_Ico_eq_sum_range] at h1
  have hpull : (∑ k ∈ Finset.range (N - (b * M + B)), (((2 : ℝ) ^ (b * M + B + k)))⁻¹)
      = ((2 : ℝ) ^ (b * M + B))⁻¹ * ∑ k ∈ Finset.range (N - (b * M + B)), (((2 : ℝ) ^ k))⁻¹ := by
    have hc : (∑ k ∈ Finset.range (N - (b * M + B)), (((2 : ℝ) ^ (b * M + B + k)))⁻¹)
        = ∑ k ∈ Finset.range (N - (b * M + B)),
            (((2 : ℝ) ^ (b * M + B))⁻¹ * (((2 : ℝ) ^ k))⁻¹) :=
      Finset.sum_congr rfl (fun k _ => inv_two_pow_add (b * M + B) k)
    rw [hc, ← Finset.mul_sum]
  rw [hpull] at h1
  have hgeo : (∑ k ∈ Finset.range (N - (b * M + B)), (((2 : ℝ) ^ k))⁻¹) ≤ 2 :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.geom_sum_inv_two
      (N - (b * M + B))
  have hle : ((2 : ℝ) ^ (b * M + B))⁻¹ * (∑ k ∈ Finset.range (N - (b * M + B)), (((2 : ℝ) ^ k))⁻¹)
      ≤ ((2 : ℝ) ^ (b * M + B))⁻¹ * 2 :=
    mul_le_mul_of_nonneg_left hgeo (by positivity)
  exact le_trans h1 hle

-- Product of the two window bounds: at most 4 * ((2 ^ B)⁻¹) ^ 2 when the windows
-- are separated, i.e. ((a+1) * M - B) + 2 * B ≤ b * M + B.
lemma geom_final (M B : ℕ) (a b : ℕ)
    (hgap : ((a + 1) * M - B) + 2 * B ≤ b * M + B) :
    (2 : ℝ) ^ ((a + 1) * M - B + 1) * (((2 : ℝ) ^ (b * M + B))⁻¹ * 2)
      ≤ 4 * (((2 : ℝ) ^ B)⁻¹) ^ 2 := by
  have hL : (2 : ℝ) ^ ((a + 1) * M - B + 1) * (((2 : ℝ) ^ (b * M + B))⁻¹ * 2)
      = (2 : ℝ) ^ ((a + 1) * M - B + 2) / (2 : ℝ) ^ (b * M + B) := by
    have heq : ((a + 1) * M - B + 1) + 1 = (a + 1) * M - B + 2 := by omega
    have e : (2 : ℝ) ^ ((a + 1) * M - B + 1) * 2 = (2 : ℝ) ^ ((a + 1) * M - B + 2) :=
      (two_pow_succ_mul ((a + 1) * M - B + 1)).trans
        (congrArg (fun n : ℕ => (2:ℝ) ^ n) heq)
    rw [div_eq_mul_inv, ← e]
    ring
  have hR : (4 : ℝ) * (((2 : ℝ) ^ B)⁻¹) ^ 2 = (2 : ℝ) ^ 2 / (2 : ℝ) ^ (2 * B) := by
    have e : (((2 : ℝ) ^ B)⁻¹) ^ 2 = ((2 : ℝ) ^ (2 * B))⁻¹ := by
      rw [inv_pow, ← pow_mul, Nat.mul_comm]
    rw [e, div_eq_mul_inv, two_pow_two]
  rw [hL, hR]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (2 : ℝ) ^ (((a + 1) * M - B + 2) + 2 * B) ≤ (2 : ℝ) ^ (2 + (b * M + B)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add (2:ℝ) ((a + 1) * M - B + 2) (2 * B),
      pow_add (2:ℝ) 2 (b * M + B)] at hpow
  exact hpow

-- The factorized double sum, bounded through the two window bounds.
lemma core (M B N : ℕ) (a b : ℕ)
    (hgap : ((a + 1) * M - B) + 2 * B ≤ b * M + B) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (1 : ℝ) else 0)
        * (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0)
        * ((2 : ℝ) ^ j / 2 ^ k))
      ≤ 4 * (((2 : ℝ) ^ B)⁻¹) ^ 2 := by
  have hterm : ∀ j k : ℕ,
      (if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (1 : ℝ) else 0)
        * (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0)
        * ((2 : ℝ) ^ j / 2 ^ k)
        = ((if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (1 : ℝ) else 0) * (2 : ℝ) ^ j)
          * ((if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0) * ((2 : ℝ) ^ k)⁻¹) := by
    intro j k
    rw [div_eq_mul_inv]
    ring
  have hfact : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (1 : ℝ) else 0)
          * (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0)
          * ((2 : ℝ) ^ j / 2 ^ k))
      = (∑ j ∈ Finset.range N,
          (if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (1 : ℝ) else 0) * (2 : ℝ) ^ j)
        * ∑ k ∈ Finset.range N,
            (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0) * ((2 : ℝ) ^ k)⁻¹ := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => hterm j k))
  rw [hfact]
  have hP : (∑ j ∈ Finset.range N,
        (if a * M + B ≤ j ∧ j ≤ (a + 1) * M - B then (1 : ℝ) else 0) * (2 : ℝ) ^ j)
      ≤ (2 : ℝ) ^ ((a + 1) * M - B + 1) := sum_A_le M B N a
  have hQ : (∑ k ∈ Finset.range N,
        (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0) * ((2 : ℝ) ^ k)⁻¹)
      ≤ ((2 : ℝ) ^ (b * M + B))⁻¹ * 2 := sum_B_le M B N b
  have hQ0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range N,
      (if b * M + B ≤ k ∧ k ≤ (b + 1) * M - B then (1 : ℝ) else 0) * ((2 : ℝ) ^ k)⁻¹ := by
    apply Finset.sum_nonneg
    intro k _
    by_cases h : b * M + B ≤ k ∧ k ≤ (b + 1) * M - B
    · simp [h]
    · simp [h]
  have hmul := mul_le_mul hP hQ hQ0 (by positivity)
  exact le_trans hmul (geom_final M B a b hgap)

theorem main : ∀ (L a b : ℕ), a < b →
    ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j ∧
          j ≤ (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L then (1 : ℝ) else 0)
          * (if b * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
              + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ k ∧
            k ≤ (b + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
              - SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L then (1 : ℝ) else 0)
          * ((2 : ℝ) ^ j / 2 ^ k)
    ≤ 4 * (((2 : ℝ) ^ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)⁻¹) ^ 2 := by
  intro L a b hab
  set M : ℕ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L with hM
  set B : ℕ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L with hB
  set N : ℕ := SphereLib.Slepian.shellCount L with hN
  have hMval : M = B ^ 2 := by
    rw [hM, hB]
    exact SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound.stM_val L
  have hB1 : 1 ≤ B := by
    rw [hB]
    exact SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound.stB_ge_one L
  have hBM : B ≤ M := by
    have hbb : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
    rw [hMval, pow_two]
    exact hbb
  have hmul : (a + 1) * M ≤ b * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hab)
  have hB2 : B ≤ (a + 1) * M := by
    have h : (1 : ℕ) * M ≤ (a + 1) * M := Nat.mul_le_mul_right M (by omega)
    omega
  have hgap : ((a + 1) * M - B) + 2 * B ≤ b * M + B := by
    omega
  exact core M B N a b hgap


end SphereLib.Internal.Region.RegionMomentShellTransfer.GeometricSeriesTailBound
