import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.MaskedTraceMomentBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound
import SphereLib.Internal.CapMoments.RegionGramProperties
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2 of blueprint SHELLTRANS3_st_decouple_sd_ge2 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.MatrixTraceBlockBound

-- helpers: trace sums and telescoping -----------------------------------------

theorem th_trace_sum {ι : Type} [Fintype ι] (s : Finset ℕ) (f : ℕ → Matrix ι ι ℂ) :
    (∑ j ∈ s, f j).trace = ∑ j ∈ s, (f j).trace :=
  map_sum (Matrix.traceAddMonoidHom ι ℂ) f s

theorem th_pow_form {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) (m : ℕ) :
    (X * Y) ^ (m + 1) = X * ((Y * X) ^ m) * Y := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (X * Y) ^ (m + 1 + 1) = ((X * Y) ^ (m + 1)) * (X * Y) := by rw [pow_succ]
      _ = (X * ((Y * X) ^ m) * Y) * (X * Y) := by rw [ih]
      _ = X * ((Y * X) ^ m) * ((Y * X) * Y) := by noncomm_ring
      _ = X * (((Y * X) ^ m) * (Y * X)) * Y := by noncomm_ring
      _ = X * ((Y * X) ^ (m + 1)) * Y := by rw [← pow_succ]

theorem th_tr_swap {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) (k : ℕ) :
    ((X * Y) ^ k).trace = ((Y * X) ^ k).trace := by
  induction k with
  | zero => simp
  | succ k =>
    rw [th_pow_form X Y k, mul_assoc, Matrix.trace_mul_comm]
    rw [mul_assoc, ← pow_succ]

theorem th_pow_sub {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (n : ℕ) :
    A ^ n - B ^ n
      = ∑ j ∈ Finset.range n, (((A ^ j) * (A - B)) * (B ^ (n - 1 - j))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : A ^ (n + 1) - B ^ (n + 1)
        = A * (A ^ n - B ^ n) + (A - B) * B ^ n := by
      have hA : A ^ (n + 1) = A * A ^ n := pow_succ' A n
      have hB : B ^ (n + 1) = B * B ^ n := pow_succ' B n
      rw [hA, hB]
      noncomm_ring
    have hterm : (A - B) * B ^ n = (((A ^ 0) * (A - B)) * (B ^ ((n + 1) - 1 - 0))) := by
      simp
    have hsum1 : (∑ j ∈ Finset.range n, A * (((A ^ j) * (A - B)) * (B ^ (n - 1 - j))))
        = ∑ j ∈ Finset.range n, (((A ^ (j + 1)) * (A - B)) * (B ^ ((n + 1) - 1 - (j + 1)))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have he : (n + 1) - 1 - (j + 1) = n - 1 - j := by omega
      calc A * (((A ^ j) * (A - B)) * (B ^ (n - 1 - j)))
          = (A * (A ^ j)) * ((A - B) * (B ^ (n - 1 - j))) := by noncomm_ring
        _ = (((A ^ (j + 1)) * (A - B)) * (B ^ (n - 1 - j))) := by rw [← pow_succ', mul_assoc]
        _ = (((A ^ (j + 1)) * (A - B)) * (B ^ ((n + 1) - 1 - (j + 1)))) := by rw [he]
    have key : ∑ j ∈ Finset.range (n + 1), (((A ^ j) * (A - B)) * (B ^ ((n + 1) - 1 - j)))
        = ∑ j ∈ Finset.range n, (((A ^ (j + 1)) * (A - B)) * (B ^ ((n + 1) - 1 - (j + 1))))
            + (((A ^ 0) * (A - B)) * (B ^ ((n + 1) - 1 - 0))) :=
      Finset.sum_range_succ' (fun j => (((A ^ j) * (A - B)) * (B ^ ((n + 1) - 1 - j)))) n
    rw [hsplit, ih, Matrix.mul_sum, hsum1, hterm, ← key]

theorem th_tel {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (n : ℕ) :
    (A ^ n).trace - (B ^ n).trace
      = ∑ j ∈ Finset.range n, (((A ^ j) * (A - B)) * (B ^ (n - 1 - j))).trace := by
  rw [← Matrix.trace_sub, th_pow_sub, th_trace_sum]

theorem th_tr_rot3 {ι : Type} [Fintype ι] (U V W : Matrix ι ι ℂ) :
    (U * V * W).trace = (V * W * U).trace := by
  have ha : U * V * W = U * (V * W) := mul_assoc U V W
  rw [ha, Matrix.trace_mul_comm]

-- hs norms -------------------------------------------------------------------

theorem th_trace_self_nonneg {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    (0 : ℝ) ≤ ((X * Matrix.conjTranspose X).trace).re := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  exact (RCLike.nonneg_iff.mp (Matrix.PosSemidef.trace_nonneg
    (Matrix.posSemidef_self_mul_conjTranspose X))).1

theorem th_hs_eq {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    SphereLib.Internal.Region.MaskedTraceMomentBound.hs X
      = Real.sqrt ((X * Matrix.conjTranspose X).trace).re := by
  rfl

theorem th_hs_sq {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    (SphereLib.Internal.Region.MaskedTraceMomentBound.hs X) ^ 2 = ((X * Matrix.conjTranspose X).trace).re := by
  have hnn : (0 : ℝ) ≤ ((X * Matrix.conjTranspose X).trace).re := th_trace_self_nonneg X
  rw [th_hs_eq, pow_two, Real.mul_self_sqrt hnn]

theorem th_hs_left_sq {ι : Type} [Fintype ι] (S T G Gc F : Matrix ι ι ℂ)
    (hS : Matrix.conjTranspose S = S) (hT : Matrix.conjTranspose T = T)
    (hF : Matrix.conjTranspose F = F) (hSS : S * S = G) (hTT : T * T = Gc) :
    SphereLib.Internal.Region.MaskedTraceMomentBound.hs (S * F * T) = Real.sqrt (((F * Gc * F * G).trace).re) := by
  have hconj : Matrix.conjTranspose (S * F * T) = T * F * S := by
    simp only [Matrix.conjTranspose_mul, hS, hF, hT]
    rw [← mul_assoc]
  have hMM : (S * F * T) * Matrix.conjTranspose (S * F * T) = S * F * Gc * F * S := by
    rw [hconj]
    have hreg : (S * F * T) * (T * F * S) = S * F * (T * T) * F * S := by noncomm_ring
    rw [hreg, hTT]
  have htr : ((S * F * Gc * F * S).trace).re = ((F * Gc * F * G).trace).re := by
    apply congrArg Complex.re
    have hreg : S * F * Gc * F * S = S * (F * Gc * F) * S := by noncomm_ring
    have hreg2 : ((F * Gc * F) * S) * S = (F * Gc * F) * (S * S) := by rw [← mul_assoc]
    rw [hreg, th_tr_rot3 S (F * Gc * F) S, hreg2, hSS]
  rw [th_hs_eq, hMM, htr]

theorem th_hs_right_sq {ι : Type} [Fintype ι] (S T G Gc F : Matrix ι ι ℂ)
    (hS : Matrix.conjTranspose S = S) (hT : Matrix.conjTranspose T = T)
    (hF : Matrix.conjTranspose F = F) (hSS : S * S = G) (hTT : T * T = Gc) :
    SphereLib.Internal.Region.MaskedTraceMomentBound.hs (T * F * S) = Real.sqrt (((F * Gc * F * G).trace).re) := by
  have hconj : Matrix.conjTranspose (T * F * S) = S * F * T := by
    simp only [Matrix.conjTranspose_mul, hS, hF, hT]
    rw [← mul_assoc]
  have hMM : (T * F * S) * Matrix.conjTranspose (T * F * S) = T * F * G * F * T := by
    rw [hconj]
    have hreg : (T * F * S) * (S * F * T) = T * F * (S * S) * F * T := by noncomm_ring
    rw [hreg, hSS]
  have htr : ((T * F * G * F * T).trace).re = ((F * Gc * F * G).trace).re := by
    apply congrArg Complex.re
    have hreg : T * F * G * F * T = T * (F * G * F) * T := by noncomm_ring
    have hreg2 : ((F * G * F) * T) * T = (F * G * F) * (T * T) := by rw [← mul_assoc]
    rw [hreg, th_tr_rot3 T (F * G * F) T, hreg2, hTT]
    have h3 : (F * G * F) * Gc = (F * G) * (F * Gc) := by noncomm_ring
    rw [h3, Matrix.trace_mul_comm]
    apply congrArg Matrix.trace
    noncomm_ring
  rw [th_hs_eq, hMM, htr]

-- contraction ---------------------------------------------------------------

theorem th_contract_H {ι : Type} [Fintype ι] [DecidableEq ι] (S T G Gc F : Matrix ι ι ℂ)
    (hS : Matrix.conjTranspose S = S) (hT : Matrix.conjTranspose T = T)
    (hF : Matrix.conjTranspose F = F)
    (hSS : S * S = G) (hTT : T * T = Gc) (hGadd : G + Gc = 1)
    (hG : SphereLib.Internal.Region.MaskedTraceMomentBound.mpsd G)
    (hFc : SphereLib.Internal.Region.MaskedTraceMomentBound.contract F) :
    SphereLib.Internal.Region.MaskedTraceMomentBound.contract (S * F * Gc * F * S) := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  have hconj : Matrix.conjTranspose (S * F * T) = T * F * S := by
    simp only [Matrix.conjTranspose_mul, hS, hF, hT]
    rw [← mul_assoc]
  have hH : S * F * Gc * F * S = (S * F * T) * Matrix.conjTranspose (S * F * T) := by
    rw [hconj]
    have hreg : (S * F * T) * (T * F * S) = S * F * (T * T) * F * S := by noncomm_ring
    rw [hreg, hTT]
  have hGc : Gc = 1 - G := by
    have hh : Gc + G = 1 := by rw [add_comm]; exact hGadd
    exact eq_sub_of_add_eq hh
  have hmpsdH : SphereLib.Internal.Region.MaskedTraceMomentBound.mpsd (S * F * Gc * F * S) := by
    rw [hH]
    exact Matrix.posSemidef_self_mul_conjTranspose (S * F * T)
  have hFG : (1 : Matrix ι ι ℂ) - F * Gc * F
      = (1 - Matrix.conjTranspose F * F) + Matrix.conjTranspose F * G * F := by
    rw [hGc, hF]
    noncomm_ring
  have hmpsdFG : SphereLib.Internal.Region.MaskedTraceMomentBound.mpsd (1 - F * Gc * F) := by
    rw [hFG]
    exact Matrix.PosSemidef.add hFc.1 (Matrix.PosSemidef.conjTranspose_mul_mul_same hG F)
  have hkey : Matrix.conjTranspose S * (1 - F * Gc * F) * S = S * (1 - F * Gc * F) * S := by
    rw [hS]
  have hmpsdS : SphereLib.Internal.Region.MaskedTraceMomentBound.mpsd (S * (1 - F * Gc * F) * S) := by
    rw [← hkey]
    exact Matrix.PosSemidef.conjTranspose_mul_mul_same hmpsdFG S
  have h1H : (1 : Matrix ι ι ℂ) - S * F * Gc * F * S
      = T * Matrix.conjTranspose T + S * (1 - F * Gc * F) * S := by
    rw [hT]
    have hreg : T * T + S * (1 - F * Gc * F) * S = (T * T) + (S * S) - S * F * Gc * F * S := by
      noncomm_ring
    rw [hreg, hTT, hSS]
    have hg : Gc + G = 1 := by rw [add_comm]; exact hGadd
    rw [hg]
  have hmpsd1 : SphereLib.Internal.Region.MaskedTraceMomentBound.mpsd (1 - S * F * Gc * F * S) := by
    rw [h1H]
    exact Matrix.PosSemidef.add (Matrix.posSemidef_self_mul_conjTranspose T) hmpsdS
  exact SphereLib.Internal.Region.MaskedTraceMomentBound.contract_psd hmpsdH hmpsd1

theorem th_count (b P Q : ℕ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, (P < j + b ∧ j < P + b) ∨ (Q - b < j ∧ j + b < Q + 2 * b)) :
    s.card ≤ 4 * b + 4 := by
  classical
  have hsub : s ⊆ Finset.Icc (P + 1 - b) (P + b - 1) ∪ Finset.Icc (Q + 1 - b) (Q + b - 1) := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_Icc]
    rcases hs j hj with ⟨h1, h1'⟩ | ⟨h2, h2'⟩
    · left
      constructor <;> omega
    · right
      constructor <;> omega
  have h1 : (Finset.Icc (P + 1 - b) (P + b - 1)).card ≤ 2 * b + 2 := by
    rw [Nat.card_Icc]
    omega
  have h2 : (Finset.Icc (Q + 1 - b) (Q + b - 1)).card ≤ 2 * b + 2 := by
    rw [Nat.card_Icc]
    omega
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le (Finset.Icc (P + 1 - b) (P + b - 1)) (Finset.Icc (Q + 1 - b) (Q + b - 1))
  calc s.card ≤ (Finset.Icc (P + 1 - b) (P + b - 1) ∪ Finset.Icc (Q + 1 - b) (Q + b - 1)).card := hc
    _ ≤ (Finset.Icc (P + 1 - b) (P + b - 1)).card + (Finset.Icc (Q + 1 - b) (Q + b - 1)).card := hu
    _ ≤ (2 * b + 2) + (2 * b + 2) := add_le_add h1 h2
    _ = 4 * b + 4 := by ring

-- moment identity -----------------------------------------------------------

theorem th_stmom_gen {ι : Type} [Fintype ι] [DecidableEq ι] (S G Gc F : Matrix ι ι ℂ) (n : ℕ)
    (hSS : S * S = G) :
    ((F * Gc * F * G) ^ n).trace = ((S * F * Gc * F * S) ^ n).trace := by
  have h1 : ((F * Gc * F * G) ^ n).trace = ((G * (F * Gc * F)) ^ n).trace := by
    have ha : F * Gc * F * G = (F * Gc * F) * G := by noncomm_ring
    rw [ha, th_tr_swap (F * Gc * F) G n]
  have h2 : ((S * F * Gc * F * S) ^ n).trace = ((G * (F * Gc * F)) ^ n).trace := by
    have hreg : S * F * Gc * F * S = (S * (F * Gc * F)) * S := by noncomm_ring
    rw [hreg, th_tr_swap (S * (F * Gc * F)) S n]
    apply congrArg Matrix.trace
    have hreg2 : S * (S * (F * Gc * F)) = (S * S) * (F * Gc * F) := by rw [← mul_assoc]
    rw [hreg2, hSS]
  rw [h1, h2]

-- block bookkeeping ----------------------------------------------------------

noncomputable def wOf (L a j : ℕ) : ℝ :=
  (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0) * tOf L a j

noncomputable def dOf (L a j : ℕ) : ℝ := tOf L a j - wOf L a j

theorem th_stRamp_le_one (L a l : ℕ) (ha : a < stQ L) : stRamp L a l ≤ 1 := by
  by_cases hl : l ≤ L
  · have hsum := SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.h08 L l hl
    have hnn : ∀ a' : ℕ, 0 ≤ stRamp L a' l :=
      fun a' => SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.h07 L a' l
    have hle : stRamp L a l ≤ ∑ a' ∈ Finset.range (stQ L), stRamp L a' l :=
      Finset.single_le_sum (fun a' _ => hnn a') (Finset.mem_range.2 ha)
    rw [hsum] at hle
    exact hle
  · have hlt : L < l := by omega
    have hz : ∀ j : ℕ, SphereLib.Slepian.shellWeight L j l = 0 := fun j =>
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L j l hlt
    have heq : stRamp L a l = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l := rfl
    rw [heq]
    have hz2 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz j, mul_zero]
    rw [hz2]
    exact zero_le_one

theorem th_stTrim_le_one (L a l : ℕ) (ha : a < stQ L) :
    0 ≤ stTrim L a l ∧ stTrim L a l ≤ 1 := by
  have hterm : ∀ j : ℕ,
      0 ≤ (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0)
          * tOf L a j * SphereLib.Slepian.shellWeight L j l ∧
        (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0)
          * tOf L a j * SphereLib.Slepian.shellWeight L j l ≤
        (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l := by
    intro j
    have htn : 0 ≤ tOf L a j := SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_nonneg L a j
    have hsw : 0 ≤ SphereLib.Slepian.shellWeight L j l :=
      SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.shellw_nonneg L j l
    by_cases hw : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
    · simp only [if_pos hw]
      have hto : tOf L a j = stH L a j - stH L (a + 1) j := rfl
      constructor
      · positivity
      · rw [one_mul, hto]
    · simp only [if_neg hw, zero_mul]
      constructor
      · exact le_rfl
      · have hto : (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l
            = tOf L a j * SphereLib.Slepian.shellWeight L j l := rfl
        rw [hto]
        exact mul_nonneg htn hsw
  have h0 : 0 ≤ stTrim L a l := by
    show 0 ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0)
          * tOf L a j * SphereLib.Slepian.shellWeight L j l
    exact Finset.sum_nonneg (fun j _ => (hterm j).1)
  have h1 : stTrim L a l ≤ stRamp L a l := by
    show (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1:ℝ) else 0)
          * tOf L a j * SphereLib.Slepian.shellWeight L j l) ≤ _
    have hh : stRamp L a l = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l := rfl
    rw [hh]
    exact Finset.sum_le_sum (fun j hj => (hterm j).2)
  exact ⟨h0, le_trans h1 (th_stRamp_le_one L a l ha)⟩

theorem th_abs_sum {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    |∑ a ∈ s, f a| ≤ ∑ a ∈ s, |f a| := by
  have h1 : ∑ a ∈ s, f a ≤ ∑ a ∈ s, |f a| :=
    Finset.sum_le_sum (fun a _ => le_abs_self (f a))
  have h2 : -(∑ a ∈ s, f a) ≤ ∑ a ∈ s, |f a| := by
    have h : (∑ a ∈ s, -(f a)) ≤ ∑ a ∈ s, |f a| :=
      Finset.sum_le_sum (fun a _ => neg_le_abs (f a))
    rw [Finset.sum_neg_distrib] at h
    exact h
  exact abs_le.mpr ⟨neg_le.mpr h2, h1⟩

theorem th_tval_bd (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ) (C₀ : ℝ) (S : Finset ℕ) (t : ℕ → ℝ) (X : ℝ)
    (hΩ : MeasurableSet Ω) (hP : 0 ≤ P) (hcb : SphereLib.Slepian.crossingBound Ω P)
    (hC₀ : 0 ≤ C₀)
    (hC₀b : ∀ (S' : Finset ℕ) (t' : ℕ → ℝ), S' ⊆ Finset.range (SphereLib.Slepian.shellCount L) →
        (∀ j ∈ S', 0 ≤ t' j ∧ t' j ≤ 1) →
        SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L
          (fun j => if j ∈ S' then t' j else 0) (fun j => if j ∈ S' then t' j else 0)
          ≤ C₀ * P * ((L:ℝ) + 1) * S'.card)
    (hsub : S ⊆ Finset.range (SphereLib.Slepian.shellCount L))
    (hbd : ∀ j ∈ S, 0 ≤ t j ∧ t j ≤ 1)
    (hcong : ∀ j < SphereLib.Slepian.shellCount L, t j = if j ∈ S then t j else 0)
    (hcard : (S.card : ℝ) ≤ X) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L t t
      ≤ C₀ * P * ((L:ℝ) + 1) * X := by
  have h1 : SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L t t
      = SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L
          (fun j => if j ∈ S then t j else 0) (fun j => if j ∈ S then t j else 0) :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval_congr Ω L t
        (fun j => if j ∈ S then t j else 0) t (fun j => if j ∈ S then t j else 0)
        (fun j hj => hcong j hj) (fun j hj => hcong j hj)
  have h2 := hC₀b S t hsub hbd
  have h3 : C₀ * P * ((L:ℝ) + 1) * S.card ≤ C₀ * P * ((L:ℝ) + 1) * X := by
    apply mul_le_mul_of_nonneg_left hcard
    positivity
  calc SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L t t
      = SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L
          (fun j => if j ∈ S then t j else 0) (fun j => if j ∈ S then t j else 0) := h1
    _ ≤ C₀ * P * ((L:ℝ) + 1) * S.card := h2
    _ ≤ C₀ * P * ((L:ℝ) + 1) * X := h3

theorem th_hs_nonneg {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    (0 : ℝ) ≤ SphereLib.Internal.Region.MaskedTraceMomentBound.hs X := by
  unfold SphereLib.Internal.Region.MaskedTraceMomentBound.hs
  exact Real.sqrt_nonneg _

-- core HS estimate for one telescoping term
theorem th_core {ι : Type} [Fintype ι] [DecidableEq ι]
    (S T G Gc F1 F2 D : Matrix ι ι ℂ) (i k : ℕ)
    (_hSS : S * S = G) (hTT : T * T = Gc) (hD : D = F1 - F2)
    (hc1 : SphereLib.Internal.Region.MaskedTraceMomentBound.contract (S * F1 * Gc * F1 * S))
    (hc2 : SphereLib.Internal.Region.MaskedTraceMomentBound.contract (S * F2 * Gc * F2 * S)) :
    ‖((((S * F1 * Gc * F1 * S) ^ i) * ((S * F1 * Gc * F1 * S) - (S * F2 * Gc * F2 * S)))
        * ((S * F2 * Gc * F2 * S) ^ k)).trace‖
      ≤ SphereLib.Internal.Region.MaskedTraceMomentBound.hs (S * D * T)
          * SphereLib.Internal.Region.MaskedTraceMomentBound.hs (T * F1 * S)
        + SphereLib.Internal.Region.MaskedTraceMomentBound.hs (S * F2 * T)
          * SphereLib.Internal.Region.MaskedTraceMomentBound.hs (T * D * S) := by
  set A1 : Matrix ι ι ℂ := S * F1 * Gc * F1 * S with hA1
  set A2 : Matrix ι ι ℂ := S * F2 * Gc * F2 * S with hA2
  set X : Matrix ι ι ℂ := S * D * T with hX
  set Y : Matrix ι ι ℂ := T * F1 * S with hY
  set Z : Matrix ι ι ℂ := S * F2 * T with hZ
  set W : Matrix ι ι ℂ := T * D * S with hW
  have hc1' : SphereLib.Internal.Region.MaskedTraceMomentBound.contract A1 := hc1
  have hc2' : SphereLib.Internal.Region.MaskedTraceMomentBound.contract A2 := hc2
  have hpow1 : SphereLib.Internal.Region.MaskedTraceMomentBound.contract (A1 ^ i) :=
    SphereLib.Internal.Region.MaskedTraceMomentBound.contract_pow hc1' i
  have hpow2 : SphereLib.Internal.Region.MaskedTraceMomentBound.contract (A2 ^ k) :=
    SphereLib.Internal.Region.MaskedTraceMomentBound.contract_pow hc2' k
  have hsplit : A1 - A2 = X * Y + Z * W := by
    rw [hA1, hA2, hX, hY, hZ, hW, hD, ← hTT]
    noncomm_ring
  have hlin : (A1 ^ i) * (A1 - A2) * (A2 ^ k)
      = ((A1 ^ i) * (X * Y)) * (A2 ^ k) + ((A1 ^ i) * (Z * W)) * (A2 ^ k) := by
    rw [hsplit]
    noncomm_ring
  have htr : (((A1 ^ i) * (A1 - A2)) * (A2 ^ k)).trace
      = (((A1 ^ i) * (X * Y)) * (A2 ^ k)).trace
          + (((A1 ^ i) * (Z * W)) * (A2 ^ k)).trace := by
    rw [hlin]
    exact map_add (Matrix.traceAddMonoidHom ι ℂ) _ _
  have key1 : ‖(((A1 ^ i) * (X * Y)) * (A2 ^ k)).trace‖
      ≤ SphereLib.Internal.Region.MaskedTraceMomentBound.hs X
          * SphereLib.Internal.Region.MaskedTraceMomentBound.hs Y := by
    have hcy : (((A1 ^ i) * (X * Y)) * (A2 ^ k)).trace
        = (X * ((Y * (A2 ^ k)) * (A1 ^ i))).trace := by
      rw [th_tr_rot3 (A1 ^ i) (X * Y) (A2 ^ k)]
      apply congrArg Matrix.trace
      noncomm_ring
    rw [hcy]
    refine le_trans
        (SphereLib.Internal.Region.MaskedTraceMomentBound.hs_cs X ((Y * (A2 ^ k)) * (A1 ^ i)))
        (mul_le_mul_of_nonneg_left ?_ (th_hs_nonneg X))
    exact le_trans
        (SphereLib.Internal.Region.MaskedTraceMomentBound.hs_mul_right hpow1 (Y * (A2 ^ k)))
        (SphereLib.Internal.Region.MaskedTraceMomentBound.hs_mul_right hpow2 Y)
  have key2 : ‖(((A1 ^ i) * (Z * W)) * (A2 ^ k)).trace‖
      ≤ SphereLib.Internal.Region.MaskedTraceMomentBound.hs Z
          * SphereLib.Internal.Region.MaskedTraceMomentBound.hs W := by
    have hcy : (((A1 ^ i) * (Z * W)) * (A2 ^ k)).trace
        = (Z * ((W * (A2 ^ k)) * (A1 ^ i))).trace := by
      rw [th_tr_rot3 (A1 ^ i) (Z * W) (A2 ^ k)]
      apply congrArg Matrix.trace
      noncomm_ring
    rw [hcy]
    refine le_trans
        (SphereLib.Internal.Region.MaskedTraceMomentBound.hs_cs Z ((W * (A2 ^ k)) * (A1 ^ i)))
        (mul_le_mul_of_nonneg_left ?_ (th_hs_nonneg Z))
    exact le_trans
        (SphereLib.Internal.Region.MaskedTraceMomentBound.hs_mul_right hpow1 (W * (A2 ^ k)))
        (SphereLib.Internal.Region.MaskedTraceMomentBound.hs_mul_right hpow2 W)
  have hfin : ‖(((A1 ^ i) * (A1 - A2)) * (A2 ^ k)).trace‖
      ≤ SphereLib.Internal.Region.MaskedTraceMomentBound.hs X
          * SphereLib.Internal.Region.MaskedTraceMomentBound.hs Y
        + SphereLib.Internal.Region.MaskedTraceMomentBound.hs Z
          * SphereLib.Internal.Region.MaskedTraceMomentBound.hs W := by
    rw [htr]
    exact le_trans (norm_add_le _ _) (add_le_add key1 key2)
  exact hfin

theorem main : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
    |∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)
        - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
      ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) := by
  obtain ⟨C₀, hC₀0, hC₀b⟩ :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval_self_le0
  refine ⟨18 * C₀, by positivity, ?_⟩
  intro Ω P L n hΩ hP hcb _hn
  have hC₀bs : ∀ (S' : Finset ℕ) (t' : ℕ → ℝ),
      S' ⊆ Finset.range (SphereLib.Slepian.shellCount L) →
      (∀ j ∈ S', 0 ≤ t' j ∧ t' j ≤ 1) →
      SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L
        (fun j => if j ∈ S' then t' j else 0) (fun j => if j ∈ S' then t' j else 0)
        ≤ C₀ * P * ((L:ℝ) + 1) * S'.card :=
    fun S' t' hs' hbd' => hC₀b Ω P L S' t' hΩ hP hcb hs' hbd'
  classical
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  let := Matrix.instPartialOrder (n := SphereLib.Slepian.HarmonicIndex L) (𝕜 := ℂ)
  let := Matrix.instStarOrderedRing (n := SphereLib.Slepian.HarmonicIndex L) (𝕜 := ℂ)
  let := Matrix.instNonnegSpectrumClass (n := SphereLib.Slepian.HarmonicIndex L) (𝕜 := ℂ)
  let := Matrix.instOrderClosedTopology (n := SphereLib.Slepian.HarmonicIndex L) (𝕜 := ℂ)
  have hper : ∀ a ∈ Finset.range (stQ L),
      |stMom Ω L n (stTrim L a) - stMom Ω L n (stRamp L a)|
        ≤ 18 * C₀ * (n:ℝ) * P * ((L:ℝ) + 1) * ((stB L:ℝ) * Real.sqrt (stB L:ℝ)) := by
    intro a ha
    have hqa : a < stQ L := Finset.mem_range.1 ha
    set G : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ
        := SphereLib.Slepian.regionGram Ω L with hGeq
    set Gc : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ
        := SphereLib.Slepian.regionGram Ωᶜ L with hGceq
    set S : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ
        := CFC.sqrt G with hSeq
    set T : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ
        := CFC.sqrt Gc with hTeq
    set F1 : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ
        := SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT L (tOf L a) with hF1eq
    set F2 : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ
        := SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT L (wOf L a) with hF2eq
    set D : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ
        := SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT L (dOf L a) with hDeq
    set H1 : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ
        := S * F1 * Gc * F1 * S with hH1eq
    set H2 : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ
        := S * F2 * Gc * F2 * S with hH2eq
    -- basic matrix facts
    have hGadd : G + Gc = 1 := by
      rw [hGeq, hGceq]
      exact SphereLib.Internal.CapMoments.RegionGramProperties.gram_add_compl Ω L hΩ
    have hGm : SphereLib.Internal.Region.MaskedTraceMomentBound.mpsd G := by
      rw [hGeq]
      exact SphereLib.Internal.Region.MaskedTraceMomentBound.mt_psd_gram Ω L hΩ
    have hGcm : SphereLib.Internal.Region.MaskedTraceMomentBound.mpsd Gc := by
      rw [hGceq]
      have hg : SphereLib.Slepian.regionGram Ωᶜ L = 1 - SphereLib.Slepian.regionGram Ω L :=
        eq_sub_of_add_eq' (SphereLib.Internal.CapMoments.RegionGramProperties.gram_add_compl Ω L hΩ)
      rw [hg]
      exact SphereLib.Internal.Region.MaskedTraceMomentBound.mt_psd_gram_compl Ω L hΩ
    have hSconj : Matrix.conjTranspose S = S := by
      rw [hSeq]
      exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg G)).star_eq
    have hTconj : Matrix.conjTranspose T = T := by
      rw [hTeq]
      exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Gc)).star_eq
    have hSsq : S * S = G := by
      rw [hSeq]
      exact CFC.sqrt_mul_sqrt_self G hGm.nonneg
    have hTsq : T * T = Gc := by
      rw [hTeq]
      exact CFC.sqrt_mul_sqrt_self Gc hGcm.nonneg
    -- dmT facts
    have hF1c : Matrix.conjTranspose F1 = F1 := by
      rw [hF1eq, SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT_eq]
      exact SphereLib.Internal.Region.MaskedTraceMomentBound.mt_herm_F L _
    have hF2c : Matrix.conjTranspose F2 = F2 := by
      rw [hF2eq, SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT_eq]
      exact SphereLib.Internal.Region.MaskedTraceMomentBound.mt_herm_F L _
    have hDc : Matrix.conjTranspose D = D := by
      rw [hDeq, SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT_eq]
      exact SphereLib.Internal.Region.MaskedTraceMomentBound.mt_herm_F L _
    have hF1 : SphereLib.Slepian.degreeMultiplier L (stRamp L a)
        = SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT L (tOf L a) := by
      rw [SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT_eq]
      exact congrArg (SphereLib.Slepian.degreeMultiplier L)
        (funext fun l => SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stRamp_eq_tOf L a l)
    have hF2 : SphereLib.Slepian.degreeMultiplier L (stTrim L a)
        = SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT L (wOf L a) := by
      rw [SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT_eq]
      have htr2 : ∀ l : ℕ, stTrim L a l
          = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
              wOf L a j * SphereLib.Slepian.shellWeight L j l := by
        intro l
        unfold stTrim wOf
        apply Finset.sum_congr rfl
        intro j _hj
        ring
      exact congrArg (SphereLib.Slepian.degreeMultiplier L) (funext htr2)
    have hDv : D = F1 - F2 := by
      rw [hDeq, hF1eq, hF2eq]
      have hd : dOf L a = fun j => tOf L a j + (-1) * wOf L a j := by
        funext j
        simp only [dOf]
        ring
      rw [hd, SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT_add,
        SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT_smul]
      have hsm : ((((-1 : ℝ) : ℂ)) • SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT L (wOf L a))
          = - SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.dmT L (wOf L a) := by
        rw [show (((-1 : ℝ) : ℂ)) = (-1 : ℂ) by norm_num, neg_smul, one_smul]
      rw [hsm]
      noncomm_ring
    -- contractions of F1, F2
    have hbR : ∀ l : ℕ, 0 ≤ stRamp L a l ∧ stRamp L a l ≤ 1 := fun l =>
      ⟨SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.h07 L a l,
        th_stRamp_le_one L a l hqa⟩
    have hbT : ∀ l : ℕ, 0 ≤ stTrim L a l ∧ stTrim L a l ≤ 1 := fun l =>
      th_stTrim_le_one L a l hqa
    have hFc1 : SphereLib.Internal.Region.MaskedTraceMomentBound.contract F1 := by
      rw [hF1eq, ← hF1]
      exact SphereLib.Internal.Region.MaskedTraceMomentBound.mt_contract_F L (stRamp L a) hbR
    have hFc2 : SphereLib.Internal.Region.MaskedTraceMomentBound.contract F2 := by
      rw [hF2eq, ← hF2]
      exact SphereLib.Internal.Region.MaskedTraceMomentBound.mt_contract_F L (stTrim L a) hbT
    have hc1 : SphereLib.Internal.Region.MaskedTraceMomentBound.contract H1 := by
      rw [hH1eq]
      exact th_contract_H S T G Gc F1 hSconj hTconj hF1c hSsq hTsq hGadd hGm hFc1
    have hc2 : SphereLib.Internal.Region.MaskedTraceMomentBound.contract H2 := by
      rw [hH2eq]
      exact th_contract_H S T G Gc F2 hSconj hTconj hF2c hSsq hTsq hGadd hGm hFc2
    -- stMom identities
    have hsm1 : stMom Ω L n (stRamp L a) = ((H1) ^ n).trace.re := by
      have e1 : stMom Ω L n (stRamp L a) = ((F1 * Gc * F1 * G) ^ n).trace.re := by
        unfold stMom
        rw [hF1, ← hGceq, ← hGeq, ← hF1eq]
      have e2 := th_stmom_gen S G Gc F1 n hSsq
      have e3 : ((F1 * Gc * F1 * G) ^ n).trace.re = ((H1) ^ n).trace.re := by
        rw [e2, ← hH1eq]
      exact e1.trans e3
    have hsm2 : stMom Ω L n (stTrim L a) = ((H2) ^ n).trace.re := by
      have e1 : stMom Ω L n (stTrim L a) = ((F2 * Gc * F2 * G) ^ n).trace.re := by
        unfold stMom
        rw [hF2, ← hGceq, ← hGeq, ← hF2eq]
      have e2 := th_stmom_gen S G Gc F2 n hSsq
      have e3 : ((F2 * Gc * F2 * G) ^ n).trace.re = ((H2) ^ n).trace.re := by
        rw [e2, ← hH2eq]
      exact e1.trans e3
    -- tval bounds
    have hSsub : (Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0)
        ⊆ Finset.range (SphereLib.Slepian.shellCount L) := Finset.filter_subset _ _
    have hSbd : ∀ j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0),
        0 ≤ tOf L a j ∧ tOf L a j ≤ 1 := by
      intro j hj
      exact ⟨SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_nonneg L a j,
        SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_le_one L a j⟩
    have hScong : ∀ j < SphereLib.Slepian.shellCount L,
        tOf L a j = if j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter (fun k => tOf L a k ≠ 0)
          then tOf L a j else 0 := by
      intro j hj
      by_cases hh : tOf L a j = 0
      · simp [hh]
      · have hjm : j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter (fun k => tOf L a k ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.2 hj, hh⟩
        simp [hjm]
    have hScard : (((Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0)).card : ℝ)
        ≤ ((stB L : ℝ) + 2) ^ 2 :=
      SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_supp_real L a
    have htt : SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a)
        ≤ C₀ * P * ((L:ℝ) + 1) * (((stB L : ℝ) + 2) ^ 2) :=
      th_tval_bd Ω P L C₀ ((Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0))
        (tOf L a) (((stB L : ℝ) + 2) ^ 2) hΩ hP hcb hC₀0 hC₀bs hSsub hSbd hScong hScard
    have hwsbd : ∀ j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0),
        0 ≤ wOf L a j ∧ wOf L a j ≤ 1 := by
      intro j hj
      have htn : 0 ≤ tOf L a j ∧ tOf L a j ≤ 1 :=
        ⟨SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_nonneg L a j,
          SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_le_one L a j⟩
      by_cases hw : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
      · have he : wOf L a j = tOf L a j := by
          unfold wOf
          simp only [if_pos hw, one_mul]
        rw [he]
        exact htn
      · have he : wOf L a j = 0 := by
          unfold wOf
          simp only [if_neg hw, zero_mul]
        rw [he]
        constructor <;> norm_num
    have hwscong : ∀ j < SphereLib.Slepian.shellCount L,
        wOf L a j = if j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter (fun k => tOf L a k ≠ 0)
          then wOf L a j else 0 := by
      intro j hj
      by_cases hh : tOf L a j = 0
      · have hz : wOf L a j = 0 := by
          unfold wOf
          simp [hh]
        simp [hz]
      · have hjm : j ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter (fun k => tOf L a k ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.2 hj, hh⟩
        simp [hjm]
    have hww : SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a)
        ≤ C₀ * P * ((L:ℝ) + 1) * (((stB L : ℝ) + 2) ^ 2) :=
      th_tval_bd Ω P L C₀ ((Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0))
        (wOf L a) (((stB L : ℝ) + 2) ^ 2) hΩ hP hcb hC₀0 hC₀bs hSsub hwsbd hwscong hScard
    -- seam support
    set Sd : Finset ℕ := (Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => dOf L a j ≠ 0)
        with hSde
    have hSdsub : Sd ⊆ Finset.range (SphereLib.Slepian.shellCount L) := Finset.filter_subset _ _
    have hSdbd : ∀ j ∈ Sd, 0 ≤ dOf L a j ∧ dOf L a j ≤ 1 := by
      intro j hj
      have hjr : j ∈ Finset.range (SphereLib.Slepian.shellCount L) := hSdsub hj
      have hdne : dOf L a j ≠ 0 := by
        have := Finset.mem_filter.1 hj
        exact this.2
      by_cases hw : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
      · exfalso
        have he : dOf L a j = 0 := by
          unfold dOf
          have hwo : wOf L a j = tOf L a j := by
            unfold wOf
            simp only [if_pos hw, one_mul]
          rw [hwo]
          ring
        exact hdne he
      · have hwo : wOf L a j = 0 := by
          unfold wOf
          simp only [if_neg hw, zero_mul]
        have he : dOf L a j = tOf L a j := by
          unfold dOf
          rw [hwo]
          ring
        rw [he]
        exact ⟨SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_nonneg L a j,
          SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_le_one L a j⟩
    have hSdcong : ∀ j < SphereLib.Slepian.shellCount L, dOf L a j = if j ∈ Sd then dOf L a j else 0 := by
      intro j hj
      by_cases hh : dOf L a j = 0
      · simp [hh]
      · have hjm : j ∈ Sd := by
          rw [hSde]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.2 hj, hh⟩
        simp [hjm]
    have hSdcard : Sd.card ≤ 4 * stB L + 4 := by
      apply th_count (stB L) (a * stM L) ((a + 1) * stM L) Sd
      intro j hj
      have hjr : j ∈ Finset.range (SphereLib.Slepian.shellCount L) := hSdsub hj
      have hdne : dOf L a j ≠ 0 := (Finset.mem_filter.1 hj).2
      by_cases hw : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
      · exfalso
        have he : dOf L a j = 0 := by
          unfold dOf
          have hwo : wOf L a j = tOf L a j := by
            unfold wOf
            simp only [if_pos hw, one_mul]
          rw [hwo]
          ring
        exact hdne he
      · rw [not_and_or] at hw
        have hto0 : 0 < tOf L a j := by
          have hwo : wOf L a j = 0 := by
            unfold wOf
            simp only [if_neg (not_and_or.mpr hw), zero_mul]
          refine lt_of_le_of_ne
            (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_nonneg L a j) ?_
          intro hzero
          apply hdne
          unfold dOf
          rw [hzero, hwo]
          ring
        have hleft : a * stM L < j + stB L :=
          SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_supp_left L a j hto0
        have hright : j + stB L < (a + 1) * stM L + 2 * stB L :=
          SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tOf_supp_right L a j
            (Finset.mem_range.1 hjr) hqa hto0
        rcases hw with h1 | h1
        · left
          constructor
          · exact hleft
          · omega
        · right
          constructor
          · omega
          · exact hright
    have hSdcardR : (Sd.card : ℝ) ≤ (4 * (stB L : ℝ) + 4) := by
      exact_mod_cast hSdcard
    have hdd : SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a)
        ≤ C₀ * P * ((L:ℝ) + 1) * (4 * (stB L : ℝ) + 4) :=
      th_tval_bd Ω P L C₀ Sd (dOf L a) (4 * (stB L : ℝ) + 4) hΩ hP hcb hC₀0 hC₀bs hSdsub hSdbd
        hSdcong hSdcardR
    -- core estimate
    have hcore : ∀ i ∈ Finset.range n,
        ‖((((H1) ^ i) * ((H1) - (H2))) * ((H2) ^ (n - 1 - i))).trace‖
          ≤ Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a))
            + Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a)) := by
      intro i hi
      have hk := th_core S T G Gc F1 F2 D i (n - 1 - i) hSsq hTsq hDv hc1 hc2
      rw [← hH1eq, ← hH2eq] at hk
      have hsd : SphereLib.Internal.Region.MaskedTraceMomentBound.hs (S * D * T)
          = Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a)) := by
        rw [th_hs_left_sq S T G Gc D hSconj hTconj hDc hSsq hTsq]
        rw [hDeq, hGceq, hGeq]
        rfl
      have htd : SphereLib.Internal.Region.MaskedTraceMomentBound.hs (T * F1 * S)
          = Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a)) := by
        rw [th_hs_right_sq S T G Gc F1 hSconj hTconj hF1c hSsq hTsq]
        rw [hF1eq, hGceq, hGeq]
        rfl
      have hwd : SphereLib.Internal.Region.MaskedTraceMomentBound.hs (S * F2 * T)
          = Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a)) := by
        rw [th_hs_left_sq S T G Gc F2 hSconj hTconj hF2c hSsq hTsq]
        rw [hF2eq, hGceq, hGeq]
        rfl
      have hdd' : SphereLib.Internal.Region.MaskedTraceMomentBound.hs (T * D * S)
          = Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a)) := by
        rw [th_hs_right_sq S T G Gc D hSconj hTconj hDc hSsq hTsq]
        rw [hDeq, hGceq, hGeq]
        rfl
      rw [hsd, htd, hwd, hdd'] at hk
      exact hk
    -- telescope
    have htel : ((H1) ^ n).trace - ((H2) ^ n).trace
        = ∑ i ∈ Finset.range n, ((((H1) ^ i) * ((H1) - (H2))) * ((H2) ^ (n - 1 - i))).trace :=
      th_tel H1 H2 n
    have hnorm : ‖((H1) ^ n).trace - ((H2) ^ n).trace‖
        ≤ ∑ i ∈ Finset.range n, ‖((((H1) ^ i) * ((H1) - (H2))) * ((H2) ^ (n - 1 - i))).trace‖ := by
      rw [htel]
      exact norm_sum_le _ _
    have hsum : ∑ i ∈ Finset.range n, ‖((((H1) ^ i) * ((H1) - (H2))) * ((H2) ^ (n - 1 - i))).trace‖
        ≤ ∑ i ∈ Finset.range n,
            (Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a))
            + Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))) :=
      Finset.sum_le_sum (fun i hi => hcore i hi)
    have hconst : (∑ i ∈ Finset.range n,
            (Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a))
            + Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))))
        = (n:ℝ) *
            (Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a))
            + Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnsub : ((H1) ^ n).trace - ((H2) ^ n).trace = -(((H2) ^ n).trace - ((H1) ^ n).trace) := by
      ring
    have hreal : |stMom Ω L n (stTrim L a) - stMom Ω L n (stRamp L a)|
        ≤ ‖((H1) ^ n).trace - ((H2) ^ n).trace‖ := by
      rw [hsm2, hsm1]
      have hre : ((H2) ^ n).trace.re - ((H1) ^ n).trace.re
          = (((H2) ^ n).trace - ((H1) ^ n).trace).re := by
        rw [Complex.sub_re]
      rw [hre]
      have hnormeq : ‖((H2) ^ n).trace - ((H1) ^ n).trace‖
          = ‖((H1) ^ n).trace - ((H2) ^ n).trace‖ := by
        rw [hnsub, norm_neg]
      rw [← hnormeq]
      exact Complex.abs_re_le_norm (((H2) ^ n).trace - ((H1) ^ n).trace)
    -- combine: |diff| ≤ n * (...)
    have hmain : ‖((H1) ^ n).trace - ((H2) ^ n).trace‖
        ≤ (n:ℝ) *
            (Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a))
            + Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))) := by
      exact le_trans hnorm (le_trans hsum (le_of_eq hconst))
    -- plug in tval bounds and finish the block
    have hs1 : Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
        ≤ Real.sqrt (C₀ * P * ((L:ℝ) + 1)) * Real.sqrt (4 * (stB L : ℝ) + 4) := by
      have h0 : 0 ≤ C₀ * P * ((L:ℝ) + 1) := by positivity
      have := Real.sqrt_le_sqrt hdd
      rw [Real.sqrt_mul h0] at this
      exact this
    have hs2 : Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a))
        ≤ Real.sqrt (C₀ * P * ((L:ℝ) + 1)) * ((stB L : ℝ) + 2) := by
      have h0 : 0 ≤ C₀ * P * ((L:ℝ) + 1) := by positivity
      have h1 : 0 ≤ (stB L : ℝ) + 2 := by positivity
      have := Real.sqrt_le_sqrt htt
      rw [Real.sqrt_mul h0, Real.sqrt_sq h1] at this
      exact this
    have hs3 : Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a))
        ≤ Real.sqrt (C₀ * P * ((L:ℝ) + 1)) * ((stB L : ℝ) + 2) := by
      have h0 : 0 ≤ C₀ * P * ((L:ℝ) + 1) := by positivity
      have h1 : 0 ≤ (stB L : ℝ) + 2 := by positivity
      have := Real.sqrt_le_sqrt hww
      rw [Real.sqrt_mul h0, Real.sqrt_sq h1] at this
      exact this
    have hb1 : 1 ≤ (stB L : ℝ) := by exact_mod_cast
      (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stB_ge_one L)
    have hsq4 : Real.sqrt (4 * (stB L : ℝ) + 4) ≤ 3 * Real.sqrt (stB L : ℝ) := by
      have h4b : 4 * (stB L : ℝ) + 4 ≤ 8 * (stB L : ℝ) := by nlinarith [hb1]
      have h5 : Real.sqrt (4 * (stB L : ℝ) + 4) ≤ Real.sqrt (8 * (stB L : ℝ)) :=
        Real.sqrt_le_sqrt h4b
      have h8 : Real.sqrt (8 * (stB L : ℝ)) = Real.sqrt 8 * Real.sqrt (stB L : ℝ) :=
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8) ((stB L : ℝ))
      have h7 : Real.sqrt (8:ℝ) ≤ 3 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      calc Real.sqrt (4 * (stB L : ℝ) + 4)
          ≤ Real.sqrt (8 * (stB L : ℝ)) := h5
        _ = Real.sqrt 8 * Real.sqrt (stB L : ℝ) := h8
        _ ≤ 3 * Real.sqrt (stB L : ℝ) :=
          mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg _)
    have hb2 : (stB L : ℝ) + 2 ≤ 3 * (stB L : ℝ) := by nlinarith [hb1]
    have hblock : (n:ℝ) *
            (Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a))
            + Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a)))
        ≤ 18 * C₀ * (n:ℝ) * P * ((L:ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) := by
      have h0 : 0 ≤ C₀ * P * ((L:ℝ) + 1) := by positivity
      have hA : Real.sqrt (C₀ * P * ((L:ℝ) + 1)) * Real.sqrt (C₀ * P * ((L:ℝ) + 1))
          = C₀ * P * ((L:ℝ) + 1) := Real.mul_self_sqrt h0
      have hprod : ∀ u v : ℝ,
          (Real.sqrt (C₀ * P * ((L:ℝ) + 1)) * u) * (Real.sqrt (C₀ * P * ((L:ℝ) + 1)) * v)
            = C₀ * P * ((L:ℝ) + 1) * (u * v) := by
        intro u v
        have h1 : (Real.sqrt (C₀ * P * ((L:ℝ) + 1)) * u) * (Real.sqrt (C₀ * P * ((L:ℝ) + 1)) * v)
            = (Real.sqrt (C₀ * P * ((L:ℝ) + 1)) * Real.sqrt (C₀ * P * ((L:ℝ) + 1))) * (u * v) := by
          ring
        rw [h1, hA]
      have hpA : Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a))
          ≤ C₀ * P * ((L:ℝ) + 1) * (Real.sqrt (4 * (stB L : ℝ) + 4) * ((stB L : ℝ) + 2)) := by
        have h := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)
        rw [hprod] at h
        exact h
      have hpB : Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
          ≤ C₀ * P * ((L:ℝ) + 1) * (Real.sqrt (4 * (stB L : ℝ) + 4) * ((stB L : ℝ) + 2)) := by
        have h := mul_le_mul hs3 hs1 (Real.sqrt_nonneg _) (by positivity)
        rw [hprod] at h
        have hc : ((stB L : ℝ) + 2) * Real.sqrt (4 * (stB L : ℝ) + 4)
            = Real.sqrt (4 * (stB L : ℝ) + 4) * ((stB L : ℝ) + 2) := by ring
        rw [hc] at h
        exact h
      have hsq : Real.sqrt (4 * (stB L : ℝ) + 4) * ((stB L : ℝ) + 2)
          ≤ 9 * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) := by
        have h := mul_le_mul hsq4 hb2 (by positivity) (by positivity)
        have hc : (3 * Real.sqrt (stB L : ℝ)) * (3 * (stB L : ℝ))
            = 9 * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) := by ring
        rw [hc] at h
        exact h
      have hpair : Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (tOf L a) (tOf L a))
            + Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (wOf L a) (wOf L a))
              * Real.sqrt (SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound.tval Ω L (dOf L a) (dOf L a))
          ≤ 2 * (C₀ * P * ((L:ℝ) + 1) * (9 * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)))) := by
        have h1 := le_trans hpA (mul_le_mul_of_nonneg_left hsq h0)
        have h2 := le_trans hpB (mul_le_mul_of_nonneg_left hsq h0)
        have hz := add_le_add h1 h2
        rw [← two_mul] at hz
        exact hz
      have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      have hmul := mul_le_mul_of_nonneg_left hpair hn0
      have hz : (n:ℝ) * (2 * (C₀ * P * ((L:ℝ) + 1) * (9 * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)))))
          = 18 * C₀ * (n:ℝ) * P * ((L:ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) := by
        ring
      rw [hz] at hmul
      exact hmul
    exact le_trans hreal (le_trans hmain hblock)
  -- sum over blocks
  have hsum2 : |∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)
        - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
      ≤ ∑ a ∈ Finset.range (stQ L), |stMom Ω L n (stTrim L a) - stMom Ω L n (stRamp L a)| := by
    have h1 : (∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a))
        - (∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a))
        = ∑ a ∈ Finset.range (stQ L),
            (stMom Ω L n (stTrim L a) - stMom Ω L n (stRamp L a)) := by
      rw [← Finset.sum_sub_distrib]
    rw [h1]
    exact th_abs_sum (Finset.range (stQ L)) (fun a => stMom Ω L n (stTrim L a) - stMom Ω L n (stRamp L a))
  have hsum3 : (∑ a ∈ Finset.range (stQ L), |stMom Ω L n (stTrim L a) - stMom Ω L n (stRamp L a)|)
      ≤ ∑ a ∈ Finset.range (stQ L),
          (18 * C₀ * (n:ℝ) * P * ((L:ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ))) :=
    Finset.sum_le_sum (fun a ha => hper a ha)
  have hsum4 : (∑ a ∈ Finset.range (stQ L),
        (18 * C₀ * (n:ℝ) * P * ((L:ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ))))
      = 18 * C₀ * (n:ℝ) * P * ((L:ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hfinal : |∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)
        - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
      ≤ 18 * C₀ * (n:ℝ) * P * ((L:ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) :=
    le_trans hsum2 (le_trans hsum3 (le_of_eq hsum4))
  have hconv : 18 * C₀ * (n:ℝ) * P * ((L:ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
      = (18 * C₀) * (n:ℝ) * P * ((L:ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) := by
    ring
  rw [hconv]
  exact hfinal


end SphereLib.Internal.Region.RegionMomentShellTransfer.MatrixTraceBlockBound
