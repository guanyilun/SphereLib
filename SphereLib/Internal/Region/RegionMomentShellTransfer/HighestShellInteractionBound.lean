import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Crossing.DisjointMultiplierTraceBound
import SphereLib.Internal.Crossing.SubshellMomentMassBound
import SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
import SphereLib.Internal.Crossing.ShellMomentMassBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs

/-! leaf SHELLTRANS3_st_decouple_sd1_top of blueprint SHELLTRANS3_st_decouple -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound

theorem telesc (f : ℕ → ℝ) (N : ℕ) :
    ∑ a ∈ Finset.range N, (f a - f (a + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem stM_pos (L : ℕ) : 0 < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  unfold SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM
  have h : 0 < stB L := lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) (le_max_left 1 _)
  positivity

theorem stQ_pos (L : ℕ) : 1 ≤ stQ L := by
  unfold stQ
  have hM : 0 < stM L := stM_pos L
  have h1 : 1 ≤ SphereLib.Slepian.shellCount L := by
    unfold SphereLib.Slepian.shellCount; omega
  have h2 : 1 * stM L ≤ SphereLib.Slepian.shellCount L + stM L - 1 := by omega
  exact (Nat.le_div_iff_mul_le hM).2 h2

theorem h01 (L j : ℕ) : stH L 0 j = 1 := by
  simp [stH]

theorem h02 (L a j : ℕ) (h : stQ L ≤ a) : stH L a j = 0 := by
  have ha : a ≠ 0 := by
    have := stQ_pos L; omega
  simp [stH, ha, h]

theorem h03 (L a j : ℕ) : 0 ≤ stH L a j := by
  unfold stH
  split_ifs
  · norm_num
  · norm_num
  · exact le_max_left _ _

theorem h04 (L a j : ℕ) : stH L a j ≤ 1 := by
  unfold stH
  split_ifs
  · norm_num
  · norm_num
  · exact max_le (by norm_num) (min_le_left 1 _)

theorem h05 (L a j : ℕ) : stH L (a + 1) j ≤ stH L a j := by
  by_cases ha : a = 0
  · subst ha; exact h04 L 1 j
  · by_cases hq : stQ L ≤ a
    · have hq' : stQ L ≤ a + 1 := by omega
      rw [h02 L a j hq, h02 L (a + 1) j hq']
    · by_cases hqa : stQ L ≤ a + 1
      · rw [h02 L (a + 1) j hqa]; exact h03 L a j
      · have e1 : stH L (a + 1) j =
            max 0 (min 1 (((j : ℝ) - (((a + 1) * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L))) := by
          simp [stH, ha, hqa]
        have e2 : stH L a j =
            max 0 (min 1 (((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L))) := by
          simp [stH, ha, hq]
        rw [e1, e2]
        apply max_le_max
        · exact le_rfl
        · apply min_le_min
          · exact le_rfl
          · have hM : (a * stM L : ℕ) ≤ (a + 1) * stM L :=
              Nat.mul_le_mul_right _ (by omega)
            have hM' : ((a * stM L : ℕ) : ℝ) ≤ (((a + 1) * stM L : ℕ) : ℝ) := by exact_mod_cast hM
            have hnum : ((a * stM L : ℕ) - (stB L : ℝ))
                ≤ (((a + 1) * stM L : ℕ) - (stB L : ℝ)) := by
              linarith
            have hden : (0 : ℝ) ≤ 2 * stB L := by positivity
            exact div_le_div_of_nonneg_right (sub_le_sub_left hnum _) hden

theorem h06 (L j : ℕ) :
    ∑ a ∈ Finset.range (stQ L), (stH L a j - stH L (a + 1) j) = 1 := by
  rw [telesc, h01, h02 L (stQ L) j le_rfl]
  ring

theorem tOf_sum_one (L j : ℕ) : ∑ a ∈ Finset.range (stQ L), tOf L a j = 1 :=
  h06 L j

theorem tOf_nonneg (L a j : ℕ) : 0 ≤ tOf L a j := by
  unfold tOf
  linarith [h05 L a j]

theorem tOf_le_one (L a j : ℕ) : tOf L a j ≤ 1 := by
  unfold tOf
  linarith [h04 L a j, h03 L (a + 1) j]

theorem stB_pos' (L : ℕ) : 0 < stB L :=
  lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) (le_max_left 1 _)

theorem two_stB_pos (L : ℕ) : (0:ℝ) < 2 * (stB L : ℝ) :=
  mul_pos (by norm_num) (by exact_mod_cast stB_pos' L)

theorem two_stB_nonneg (L : ℕ) : (0:ℝ) ≤ 2 * (stB L : ℝ) :=
  le_of_lt (two_stB_pos L)

noncomputable def stR (L a j : ℕ) : ℝ :=
  (((j : ℝ) + (stB L : ℝ) - ((a * stM L : ℕ) : ℝ)) / (2 * (stB L : ℝ)))

theorem stR_eq (L a j : ℕ) :
    stR L a j = (((j : ℝ) + (stB L : ℝ) - ((a * stM L : ℕ) : ℝ)) / (2 * (stB L : ℝ))) :=
  rfl

theorem stH_clamp (L a j : ℕ) (ha : a ≠ 0) (hq : a < stQ L) :
    stH L a j = max 0 (min 1 (stR L a j)) := by
  have hle : ¬ stQ L ≤ a := Nat.not_le.mpr hq
  rw [stH, ite_eq_right ha, ite_eq_right hle]
  have hnum : ((j : ℝ) - (((a * stM L : ℕ) : ℝ) - (stB L : ℝ)))
      = ((j : ℝ) + (stB L : ℝ) - ((a * stM L : ℕ) : ℝ)) := by ring
  rw [hnum, stR_eq]

theorem stR_nonpos (L a j : ℕ) (h : j + stB L ≤ a * stM L) : stR L a j ≤ 0 := by
  have h1 : ((j : ℝ) + (stB L : ℝ)) ≤ ((a * stM L : ℕ) : ℝ) := by exact_mod_cast h
  have h2 : ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) ≤ 0 := by linarith
  rw [stR_eq]
  exact div_nonpos_of_nonpos_of_nonneg h2 (two_stB_nonneg L)

theorem stR_one_le (L a j : ℕ) (h : a * stM L + 2 * stB L ≤ j + stB L) :
    (1:ℝ) ≤ stR L a j := by
  have h1 : ((a * stM L : ℕ) : ℝ) + 2 * (stB L : ℝ) ≤ ((j : ℝ) + (stB L : ℝ)) := by
    exact_mod_cast h
  have h2 : (2 * (stB L : ℝ)) ≤ ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) := by
    linarith
  rw [stR_eq, le_div_iff₀ (two_stB_pos L)]
  linarith

theorem stR_pos (L a j : ℕ) (h : a * stM L < j + stB L) : 0 < stR L a j := by
  have h1 : ((a * stM L : ℕ) : ℝ) < ((j : ℝ) + (stB L : ℝ)) := by exact_mod_cast h
  have h2 : (0:ℝ) < ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) := by linarith
  rw [stR_eq]
  exact div_pos h2 (two_stB_pos L)

theorem stR_lt_one (L a j : ℕ) (h : j + stB L < a * stM L + 2 * stB L) :
    stR L a j < 1 := by
  have h1 : ((j : ℝ) + (stB L : ℝ)) < ((a * stM L : ℕ) : ℝ) + 2 * (stB L : ℝ) := by
    exact_mod_cast h
  have h2 : ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) < 2 * (stB L : ℝ) := by
    linarith
  rw [stR_eq, div_lt_iff₀ (two_stB_pos L)]
  linarith

theorem stH_eq_zero (L a j : ℕ) (ha : a ≠ 0) (hq : a < stQ L)
    (h : j + stB L ≤ a * stM L) : stH L a j = 0 := by
  rw [stH_clamp L a j ha hq]
  have h1 : stR L a j ≤ 0 := stR_nonpos L a j h
  have h2 : min (1:ℝ) (stR L a j) ≤ 0 :=
    le_trans (min_le_right 1 (stR L a j)) h1
  exact max_eq_left h2

theorem stH_eq_one (L a j : ℕ) (ha : a ≠ 0) (hq : a < stQ L)
    (h : a * stM L + 2 * stB L ≤ j + stB L) : stH L a j = 1 := by
  rw [stH_clamp L a j ha hq]
  have h1 : (1:ℝ) ≤ stR L a j := stR_one_le L a j h
  have h2 : min (1:ℝ) (stR L a j) = 1 := min_eq_left h1
  rw [h2]
  exact max_eq_right (by norm_num : (0:ℝ) ≤ 1)

noncomputable def dmT (L : ℕ) (t : ℕ → ℝ) :
    Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ :=
  ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), (((t j : ℝ) : ℂ)) • dmW L j

theorem re_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

theorem ofReal_mul_re (x : ℝ) (z : ℂ) : (((x : ℝ) : ℂ) * z).re = x * z.re := by
  simp [Complex.mul_re]

theorem trace_two_sum {m : Type} [Fintype m] [DecidableEq m] {S : Finset ℕ}
    {u v : ℕ → Matrix m m ℂ} {B C : Matrix m m ℂ} :
    ((∑ j ∈ S, u j) * B * (∑ k ∈ S, v k) * C).trace
      = ∑ j ∈ S, ∑ k ∈ S, (u j * B * v k * C).trace := by
  have h1 : (∑ j ∈ S, u j) * B * (∑ k ∈ S, v k) * C
      = (∑ j ∈ S, u j) * (B * ((∑ k ∈ S, v k) * C)) := by
    simp only [mul_assoc]
  have h2 : (∑ j ∈ S, u j) * (B * ((∑ k ∈ S, v k) * C))
      = ∑ j ∈ S, u j * (B * ((∑ k ∈ S, v k) * C)) := by
    rw [Finset.sum_mul]
  have h3 : ∀ j : ℕ, u j * (B * ((∑ k ∈ S, v k) * C))
      = ∑ k ∈ S, u j * (B * (v k * C)) := by
    intro j
    have e1 : (∑ k ∈ S, v k) * C = ∑ k ∈ S, v k * C := by rw [Finset.sum_mul]
    have e2 : B * ((∑ k ∈ S, v k) * C) = ∑ k ∈ S, B * (v k * C) := by
      rw [e1, Finset.mul_sum]
    rw [e2, Finset.mul_sum]
  rw [h1, h2]
  simp only [h3]
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mul_assoc]


theorem trace_expand (Ω : Set (ℝ × ℝ)) (L : ℕ) (t s : ℕ → ℝ) :
    (dmT L t * SphereLib.Slepian.regionGram Ωᶜ L * dmT L s * SphereLib.Slepian.regionGram Ω L).trace
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ((((t j * s k : ℝ) : ℂ))) *
              ((dmW L j * SphereLib.Slepian.regionGram Ωᶜ L * dmW L k *
                SphereLib.Slepian.regionGram Ω L)).trace := by
  have h := trace_two_sum (S := Finset.range (SphereLib.Slepian.shellCount L))
    (u := fun j : ℕ => ((((t j : ℝ) : ℂ))) • dmW L j)
    (v := fun k : ℕ => ((((s k : ℝ) : ℂ))) • dmW L k)
    (B := SphereLib.Slepian.regionGram Ωᶜ L) (C := SphereLib.Slepian.regionGram Ω L)
  have hL : ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ((((t j : ℝ) : ℂ))) • dmW L j) *
        SphereLib.Slepian.regionGram Ωᶜ L *
        (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), ((((s k : ℝ) : ℂ))) • dmW L k) *
        SphereLib.Slepian.regionGram Ω L).trace
      = (dmT L t * SphereLib.Slepian.regionGram Ωᶜ L * dmT L s *
          SphereLib.Slepian.regionGram Ω L).trace :=
    rfl
  rw [← hL, h]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hs : (((((t j : ℝ) : ℂ))) • dmW L j) * SphereLib.Slepian.regionGram Ωᶜ L *
        (((((s k : ℝ) : ℂ))) • dmW L k) * SphereLib.Slepian.regionGram Ω L
      = ((((t j * s k : ℝ) : ℂ))) • (dmW L j * SphereLib.Slepian.regionGram Ωᶜ L *
          dmW L k * SphereLib.Slepian.regionGram Ω L) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [mul_comm (((s k : ℝ) : ℂ)) (((t j : ℝ) : ℂ))]
    rw [← Complex.ofReal_mul]
  rw [hs, Matrix.trace_smul, smul_eq_mul]

theorem trace_expand_re (Ω : Set (ℝ × ℝ)) (L : ℕ) (t s : ℕ → ℝ) :
    (dmT L t * SphereLib.Slepian.regionGram Ωᶜ L * dmT L s *
        SphereLib.Slepian.regionGram Ω L).trace.re
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (t j * s k) * kap Ω L j k := by
  have h := congrArg Complex.re (trace_expand Ω L t s)
  simp only [re_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [ofReal_mul_re]
  rfl

theorem kap_eq (Ω : Set (ℝ × ℝ)) (L j k : ℕ) :
    kap Ω L j k = (SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L j) *
        SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L k) *
        SphereLib.Slepian.regionGram Ω L).trace.re :=
  rfl

noncomputable def tval (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) : ℝ :=
  (dmT L u * SphereLib.Slepian.regionGram Ωᶜ L * dmT L v *
    SphereLib.Slepian.regionGram Ω L).trace.re

theorem dmT_add (L : ℕ) (u v : ℕ → ℝ) :
    dmT L (fun j => u j + v j) = dmT L u + dmT L v := by
  unfold dmT
  simp only [Complex.ofReal_add, add_smul]
  rw [Finset.sum_add_distrib]

theorem dmT_smul (L : ℕ) (c : ℝ) (u : ℕ → ℝ) :
    dmT L (fun j => c * u j) = ((c : ℝ) : ℂ) • dmT L u := by
  unfold dmT
  simp only [Complex.ofReal_mul, mul_smul]
  rw [← Finset.smul_sum]

theorem tval_add_left (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v w : ℕ → ℝ) :
    tval Ω L (fun j => u j + v j) w = tval Ω L u w + tval Ω L v w := by
  unfold tval
  rw [dmT_add]
  simp only [add_mul, Matrix.trace_add, Complex.add_re]

theorem tval_add_right (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v w : ℕ → ℝ) :
    tval Ω L u (fun j => v j + w j) = tval Ω L u v + tval Ω L u w := by
  unfold tval
  rw [dmT_add]
  simp only [mul_add, add_mul, Matrix.trace_add, Complex.add_re]

theorem tval_smul_left (Ω : Set (ℝ × ℝ)) (L : ℕ) (c : ℝ) (u v : ℕ → ℝ) :
    tval Ω L (fun j => c * u j) v = c * tval Ω L u v := by
  unfold tval
  rw [dmT_smul]
  simp only [smul_mul_assoc, Matrix.trace_smul]
  rw [smul_eq_mul]
  exact ofReal_mul_re c _

theorem tval_smul_right (Ω : Set (ℝ × ℝ)) (L : ℕ) (c : ℝ) (u v : ℕ → ℝ) :
    tval Ω L u (fun j => c * v j) = c * tval Ω L u v := by
  unfold tval
  rw [dmT_smul]
  simp only [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul]
  rw [smul_eq_mul]
  exact ofReal_mul_re c _

theorem dmW_herm (L j : ℕ) : (dmW L j)ᴴ = dmW L j :=
  SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.sc_star_dmul L
    (SphereLib.Slepian.shellWeight L j)

theorem gram_herm (Ω : Set (ℝ × ℝ)) (L : ℕ) :
    (SphereLib.Slepian.regionGram Ω L)ᴴ = SphereLib.Slepian.regionGram Ω L :=
  SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.sc_gram_herm Ω L

theorem re_star (z : ℂ) : Complex.re (star z) = Complex.re z := by simp

theorem kap_symm (Ω : Set (ℝ × ℝ)) (L j k : ℕ) : kap Ω L j k = kap Ω L k j := by
  have hcyc : (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j *
      SphereLib.Slepian.regionGram Ω L).trace
      = (SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ωᶜ L *
        dmW L j).trace := by
    have e1 : (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j *
        SphereLib.Slepian.regionGram Ω L)
        = (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j) *
          SphereLib.Slepian.regionGram Ω L := by
      simp only [mul_assoc]
    have e2 : (SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ωᶜ L *
        dmW L j)
        = SphereLib.Slepian.regionGram Ω L *
          (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j) := by
      simp only [mul_assoc]
    rw [e1, e2]
    exact Matrix.trace_mul_comm _ _
  have hA : (dmW L j * SphereLib.Slepian.regionGram Ωᶜ L * dmW L k *
      SphereLib.Slepian.regionGram Ω L)ᴴ
      = (SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ωᶜ L *
        dmW L j) := by
    simp only [Matrix.conjTranspose_mul, gram_herm, dmW_herm, mul_assoc]
  have htr := congrArg Matrix.trace hA
  rw [Matrix.trace_conjTranspose] at htr
  have hre := congrArg Complex.re htr
  simp only [re_star] at hre
  have key : (dmW L j * SphereLib.Slepian.regionGram Ωᶜ L * dmW L k *
      SphereLib.Slepian.regionGram Ω L).trace.re
      = (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j *
        SphereLib.Slepian.regionGram Ω L).trace.re := by
    rw [hre, hcyc]
  rw [kap_eq, kap_eq]
  exact key

theorem tval_symm (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) :
    tval Ω L u v = tval Ω L v u := by
  have e1 : tval Ω L u v = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), (u j * v k) * kap Ω L j k :=
    trace_expand_re Ω L u v
  have e2 : tval Ω L v u = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), (v j * u k) * kap Ω L j k :=
    trace_expand_re Ω L v u
  rw [e1, e2]
  have hswap : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), (v j * u k) * kap Ω L j k)
      = (∑ a ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ b ∈ Finset.range (SphereLib.Slepian.shellCount L), (v b * u a) * kap Ω L b a) :=
    Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [mul_comm (v b) (u a), kap_symm Ω L b a]

theorem dmT_eq (L : ℕ) (u : ℕ → ℝ) :
    dmT L u = SphereLib.Slepian.degreeMultiplier L
      (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        u j * SphereLib.Slepian.shellWeight L j l) := by
  rw [SphereLib.Internal.Crossing.SubshellMomentMassBound.dm_sum L
      (Finset.range (SphereLib.Slepian.shellCount L))
      (fun j l => u j * SphereLib.Slepian.shellWeight L j l)]
  simp only [SphereLib.Internal.Crossing.SubshellMomentMassBound.dm_scale]
  rfl

theorem tval_eq_trace (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) :
    tval Ω L u v = (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
      (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        u j * SphereLib.Slepian.shellWeight L j l)
      (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        v j * SphereLib.Slepian.shellWeight L j l)).re := by
  unfold tval
  rw [dmT_eq, dmT_eq]
  rfl

theorem tval_mixed (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    2 * tval Ω L u v ≤ tval Ω L u u + tval Ω L v v := by
  rw [tval_eq_trace, tval_eq_trace, tval_eq_trace]
  exact SphereLib.Internal.Crossing.SubshellMomentMassBound.submass_mixed Ω L
    (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      u j * SphereLib.Slepian.shellWeight L j l)
    (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      v j * SphereLib.Slepian.shellWeight L j l) hΩ

theorem tval_self_nonneg (Ω : Set (ℝ × ℝ)) (L : ℕ) (u : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    0 ≤ tval Ω L u u := by
  have h1 := tval_mixed Ω L u (fun j => - u j) hΩ
  have h2 : tval Ω L u (fun j => - u j) = - tval Ω L u u := by
    have h := tval_smul_right Ω L (-1) u u
    rw [neg_one_mul] at h
    have h' : (fun j => (-1 : ℝ) * u j) = (fun j => - u j) := by funext j; ring
    rw [h'] at h
    exact h
  have h3 : tval Ω L (fun j => - u j) (fun j => - u j) = tval Ω L u u := by
    have h := tval_smul_left Ω L (-1) (fun j => - u j) u
    have h' : tval Ω L (fun j => (-1 : ℝ) * - u j) u = tval Ω L u u := by
      have h'' : (fun j => (-1 : ℝ) * - u j) = u := by funext j; ring
      rw [h'']
    rw [← h']
    have h4 := tval_smul_right Ω L (-1) (fun j => - u j) u
    rw [neg_one_mul] at h4
    have h5 : (fun j => (-1 : ℝ) * u j) = (fun j => - u j) := by funext j; ring
    rw [h5] at h4
    rw [h, h4]
    ring
  rw [h2, h3] at h1
  linarith

theorem tval_abs_le (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    |tval Ω L u v| ≤ Real.sqrt (tval Ω L u u) * Real.sqrt (tval Ω L v v) := by
  have hau : 0 ≤ tval Ω L u u := tval_self_nonneg Ω L u hΩ
  have hav : 0 ≤ tval Ω L v v := tval_self_nonneg Ω L v hΩ
  have hquad : ∀ t : ℝ, 0 ≤ tval Ω L (fun j => t * u j + v j) (fun j => t * u j + v j) := by
    intro t
    exact tval_self_nonneg Ω L (fun j => t * u j + v j) hΩ
  have hexp : ∀ t : ℝ, tval Ω L (fun j => t * u j + v j) (fun j => t * u j + v j)
      = t * t * tval Ω L u u + 2 * t * tval Ω L u v + tval Ω L v v := by
    intro t
    have h1 : tval Ω L (fun j => t * u j + v j) (fun j => t * u j + v j)
        = tval Ω L (fun j => t * u j) (fun j => t * u j)
          + tval Ω L (fun j => t * u j) v
          + tval Ω L v (fun j => t * u j)
          + tval Ω L v v := by
      rw [tval_add_left, tval_add_right, tval_add_right]
      ring
    have h2 : tval Ω L (fun j => t * u j) (fun j => t * u j) = t * t * tval Ω L u u := by
      rw [tval_smul_left, tval_smul_right]
      ring
    have h3 : tval Ω L (fun j => t * u j) v = t * tval Ω L u v := tval_smul_left Ω L t u v
    have h4 : tval Ω L v (fun j => t * u j) = t * tval Ω L u v := by
      rw [tval_smul_right, tval_symm]
    rw [h1, h2, h3, h4]
    ring
  by_cases haz : tval Ω L u u = 0
  · by_contra hn
    set c := tval Ω L u v
    set b := tval Ω L v v
    by_cases hcz : c = 0
    · rw [haz, hcz, Real.sqrt_zero, zero_mul, abs_zero] at hn
      exact absurd hn (by norm_num)
    · have hb1 := hquad (-(b + 1) / c)
      rw [hexp, haz, mul_zero, zero_add] at hb1
      have hcalc : (2 * (-(b + 1) / c) * c + b) = -(2 * (b + 1)) + b := by
        field_simp [hcz]
        try ring
      rw [hcalc] at hb1
      exact absurd hb1 (by nlinarith [hav])
  · have hpos : 0 < tval Ω L u u := lt_of_not_ge (fun h => haz (le_antisymm h hau))
    have hdisc : (tval Ω L u v) ^ 2 ≤ tval Ω L u u * tval Ω L v v := by
      set a := tval Ω L u u
      set b := tval Ω L v v
      set c := tval Ω L u v
      have hpoly : ∀ t : ℝ, 0 ≤ t * t * a + 2 * t * c + b := by
        intro t
        have := hquad t
        rw [hexp t] at this
        exact this
      have h1 := hpoly (- c / a)
      have h2 : (- c / a) * (- c / a) * a + 2 * (- c / a) * c + b = b - c * c / a := by
        field_simp [hpos.ne']
        try ring
      rw [h2] at h1
      have h3 : c ^ 2 ≤ a * b := by
        have : c * c / a ≤ b := by linarith
        have ha : 0 < a := hpos
        rw [div_le_iff₀ ha] at this
        nlinarith
      exact h3
    have hsq := Real.sqrt_le_sqrt hdisc
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hau] at hsq
    exact hsq

theorem dmT_eq' (L : ℕ) (u : ℕ → ℝ) (S : Finset ℕ) (t : ℕ → ℝ)
    (hsub : S ⊆ Finset.range (SphereLib.Slepian.shellCount L))
    (heq : ∀ j ∈ S, u j = t j) (hz : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      j ∉ S → u j = 0) :
    dmT L u = SphereLib.Slepian.degreeMultiplier L
      (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) := by
  rw [dmT_eq]
  congr 1
  funext l
  have hsum : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      u j * SphereLib.Slepian.shellWeight L j l)
      = ∑ j ∈ S, u j * SphereLib.Slepian.shellWeight L j l := by
    have hz' : ∀ x ∈ Finset.range (SphereLib.Slepian.shellCount L), x ∉ S →
        u x * SphereLib.Slepian.shellWeight L x l = 0 := by
      intro x hx hxs
      rw [hz x hx hxs, zero_mul]
    exact (Finset.sum_subset hsub hz').symm
  rw [hsum]
  exact Finset.sum_congr rfl (fun j hj => by rw [heq j hj])

theorem tval_self_le : ∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ) (S : Finset ℕ)
    (t : ℕ → ℝ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    S ⊆ Finset.range (SphereLib.Slepian.shellCount L) →
    (∀ j ∈ S, 0 ≤ t j ∧ t j ≤ 1) →
    tval Ω L (fun j => if j ∈ S then t j else 0)
        (fun j => if j ∈ S then t j else 0)
      ≤ C * P * ((L : ℝ) + 1) * S.card := by
  obtain ⟨C, hC⟩ := SphereLib.Internal.Crossing.SubshellMomentMassBound.main
  refine ⟨C, ?_⟩
  intro Ω P L S t hΩ hP hcb hsub hbd
  classical
  have h1 := hC Ω P L S t hΩ hP hcb hbd
  have hdm : dmT L (fun j => if j ∈ S then t j else 0)
      = SphereLib.Slepian.degreeMultiplier L
        (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) := by
    refine dmT_eq' L (fun j => if j ∈ S then t j else 0) S t hsub (fun j hj => ?_)
      (fun j hj hns => ?_)
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hns]
  unfold tval
  rw [hdm]
  exact h1
/-! ### increment 8: top-shell set, supports, and counts
Reworked (2026-12-04): all `omega` calls avoid variable-times-variable products by
eliminating the products with explicit `Nat` rewrites before the final step. -/

theorem shellmass_kap : ∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    kap Ω L j j ≤ C * P * ((L : ℝ) + 1) :=
  SphereLib.Internal.Crossing.ShellMomentMassBound.main

/-- SHELLMASS + mixed Cauchy-Schwarz: every shell-pair coupling is `O(P (L+1))`. -/
theorem shellmass_kap_abs : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) := by
  obtain ⟨C, hC⟩ := shellmass_kap
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro Ω P L j k hΩ hP hcb
  have h1 : kap Ω L j j ≤ C * P * ((L : ℝ) + 1) := hC Ω P L j hΩ hP hcb
  have h2 : kap Ω L k k ≤ C * P * ((L : ℝ) + 1) := hC Ω P L k hΩ hP hcb
  have hmK : 2 * kap Ω L j k ≤ kap Ω L j j + kap Ω L k k :=
    SphereLib.Internal.Crossing.SubshellMomentMassBound.submass_mixed Ω L
      (SphereLib.Slepian.shellWeight L j) (SphereLib.Slepian.shellWeight L k) hΩ
  have hmK' : 2 * (-kap Ω L j k) ≤ kap Ω L j j + kap Ω L k k := by
    have h := SphereLib.Internal.Crossing.SubshellMomentMassBound.submass_mixed Ω L
      (SphereLib.Slepian.shellWeight L j) (fun l => -SphereLib.Slepian.shellWeight L k l) hΩ
    have hneg : (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
          (fun l => -SphereLib.Slepian.shellWeight L k l)
          (fun l => -SphereLib.Slepian.shellWeight L k l)).re = kap Ω L k k := by
      have hts := SphereLib.Internal.Crossing.SubshellMomentMassBound.tval_scale L (-1) (-1)
          (SphereLib.Slepian.shellWeight L k) (SphereLib.Slepian.shellWeight L k) Ω
      have heq : (fun l => (-1 : ℝ) * SphereLib.Slepian.shellWeight L k l)
          = (fun l => -SphereLib.Slepian.shellWeight L k l) := by
        funext l
        ring
      rw [heq] at hts
      have hkey : ((-1 : ℝ) * -1) = 1 := by ring
      rw [hkey, one_mul] at hts
      exact hts
    have hcross : (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
          (SphereLib.Slepian.shellWeight L j)
          (fun l => -SphereLib.Slepian.shellWeight L k l)).re = -kap Ω L j k := by
      have hts := SphereLib.Internal.Crossing.SubshellMomentMassBound.tval_scale L 1 (-1)
          (SphereLib.Slepian.shellWeight L j) (SphereLib.Slepian.shellWeight L k) Ω
      have heq1 : (fun l => (1 : ℝ) * SphereLib.Slepian.shellWeight L j l)
          = SphereLib.Slepian.shellWeight L j := by
        funext l
        ring
      have heq2 : (fun l => (-1 : ℝ) * SphereLib.Slepian.shellWeight L k l)
          = (fun l => -SphereLib.Slepian.shellWeight L k l) := by
        funext l
        ring
      rw [heq1, heq2] at hts
      have hkey : ((1 : ℝ) * -1) = -1 := by ring
      rw [hkey, neg_one_mul] at hts
      exact hts
    rw [hcross, hneg] at h
    exact h
  have hCle : C ≤ max C 0 := le_max_left _ _
  have hp : (0 : ℝ) ≤ P * ((L : ℝ) + 1) := by positivity
  have hmul1 : C * P * ((L : ℝ) + 1) ≤ (max C 0) * P * ((L : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_right hCle hp
    have h1a : C * P * ((L : ℝ) + 1) = C * (P * ((L : ℝ) + 1)) := by ring
    have h2a : (max C 0) * P * ((L : ℝ) + 1) = (max C 0) * (P * ((L : ℝ) + 1)) := by ring
    rw [h1a, h2a]
    exact h
  have hmul2 : -((max C 0) * P * ((L : ℝ) + 1)) ≤ -(C * P * ((L : ℝ) + 1)) := neg_le_neg hmul1
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith
/-! ### increment 2: exact cross-term identity (n = 1) and the reduction `main_of_est` -/

theorem shellCount_le_stQ_mul (L : ℕ) :
    SphereLib.Slepian.shellCount L ≤ stQ L * stM L := by
  have hM : 0 < stM L := stM_pos L
  have hM1 : 1 ≤ stM L := Nat.succ_le_of_lt hM
  have hq : stQ L = (SphereLib.Slepian.shellCount L + stM L - 1) / stM L := rfl
  rw [hq]
  have hsub : SphereLib.Slepian.shellCount L + stM L - 1
      = SphereLib.Slepian.shellCount L + (stM L - 1) := by omega
  rw [hsub]
  have hlt : SphereLib.Slepian.shellCount L + stM L - 1
      < stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L + 1) :=
    Nat.lt_mul_div_succ (SphereLib.Slepian.shellCount L + stM L - 1) hM
  have hmul : stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L + 1)
      = stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L) + stM L := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hmul] at hlt
  have hadd : stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L) + stM L
      = stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L) + (stM L - 1) + 1 := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hM1]
  rw [hadd, hsub] at hlt
  have hle : SphereLib.Slepian.shellCount L + (stM L - 1)
      ≤ stM L * ((SphereLib.Slepian.shellCount L + (stM L - 1)) / stM L) + (stM L - 1) :=
    Nat.le_of_lt_add_one hlt
  have hfin : SphereLib.Slepian.shellCount L
      ≤ stM L * ((SphereLib.Slepian.shellCount L + (stM L - 1)) / stM L) :=
    Nat.add_le_add_iff_right.1 hle
  rw [Nat.mul_comm]
  exact hfin

theorem tOf_eq_zero_of_left (L a j : ℕ) (h : j + stB L ≤ a * stM L) : tOf L a j = 0 := by
  unfold tOf
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul] at h
    have hb := stB_pos' L
    omega
  · have ha' : a + 1 ≠ 0 := by omega
    have hstep : a * stM L ≤ (a + 1) * stM L := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right _ _
    have h2 : j + stB L ≤ (a + 1) * stM L := le_trans h hstep
    by_cases hq : a < stQ L
    · by_cases hq' : a + 1 < stQ L
      · rw [stH_eq_zero L a j ha hq h, stH_eq_zero L (a + 1) j ha' hq' h2, sub_self]
      · rw [stH_eq_zero L a j ha hq h, h02 L (a + 1) j (Nat.not_lt.mp hq'), sub_zero]
    · rw [h02 L a j (Nat.not_lt.mp hq)]
      by_cases hq' : a + 1 < stQ L
      · rw [stH_eq_zero L (a + 1) j ha' hq' h2, sub_zero]
      · rw [h02 L (a + 1) j (Nat.not_lt.mp hq'), sub_zero]

theorem tOf_eq_zero_of_right (L a j : ℕ) (h : a + 1 < stQ L)
    (h2 : (a + 1) * stM L + 2 * stB L ≤ j + stB L) : tOf L a j = 0 := by
  unfold tOf
  have ha' : a + 1 ≠ 0 := by omega
  have hsa : stH L (a + 1) j = 1 := stH_eq_one L (a + 1) j ha' h h2
  by_cases ha : a = 0
  · subst ha
    rw [hsa, h01 L j, sub_self]
  · have hq : a < stQ L := by omega
    have hstep : a * stM L ≤ (a + 1) * stM L := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right _ _
    have h1 : a * stM L + 2 * stB L ≤ j + stB L :=
      le_trans (Nat.add_le_add_right hstep (2 * stB L)) h2
    rw [hsa, stH_eq_one L a j ha hq h1, sub_self]

theorem tOf_supp_left (L a j : ℕ) (h : 0 < tOf L a j) : a * stM L < j + stB L := by
  by_contra hn
  have hle : j + stB L ≤ a * stM L := le_of_not_gt hn
  have := tOf_eq_zero_of_left L a j hle
  exact absurd this (ne_of_gt h)

theorem tOf_supp_right (L a j : ℕ) (hj : j < SphereLib.Slepian.shellCount L) (ha : a < stQ L)
    (h : 0 < tOf L a j) : j + stB L < (a + 1) * stM L + 2 * stB L := by
  by_contra hn
  have hle : (a + 1) * stM L + 2 * stB L ≤ j + stB L := le_of_not_gt hn
  by_cases hq : a + 1 < stQ L
  · have := tOf_eq_zero_of_right L a j hq hle
    exact absurd this (ne_of_gt h)
  · have heq : a + 1 = stQ L := by omega
    have h2 : stQ L * stM L + 2 * stB L ≤ j + stB L := by
      rw [← heq]
      exact hle
    have h2b : (2 : ℕ) * stB L = stB L + stB L := Nat.two_mul _
    rw [h2b, ← Nat.add_assoc] at h2
    have h3 : stQ L * stM L + stB L ≤ j := Nat.add_le_add_iff_right.1 h2
    have h4 : stQ L * stM L ≤ j := le_trans (Nat.le_add_right _ _) h3
    have hcount := shellCount_le_stQ_mul L
    have h5 : SphereLib.Slepian.shellCount L ≤ j := le_trans hcount h4
    exact absurd hj (not_lt.mpr h5)


theorem stTopSet_mem (L j : ℕ) (h : j ∈ stTopSet L) :
    j < SphereLib.Slepian.shellCount L ∧ ¬ (2:ℝ) ^ j ≤ ((L:ℝ) + 1) / 4 := by
  simpa [stTopSet] using h

theorem stTopSet_card (L : ℕ) : (stTopSet L).card ≤ 2 := by
  have hss : stTopSet L ⊆ Finset.Ico (SphereLib.Slepian.shellCount L - 2)
      (SphereLib.Slepian.shellCount L) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := stTopSet_mem L j hj
    have hcast : ((L:ℝ) + 1) < (2:ℝ) ^ j * 4 := by
      have : ((L:ℝ) + 1) / 4 < (2:ℝ) ^ j := lt_of_not_ge hj2
      rw [div_lt_iff₀ (by norm_num)] at this
      simpa using this
    have hcast2 : ((2:ℝ) ^ (j + 2)) = (2:ℝ) ^ j * 4 := by
      rw [pow_add, pow_two]
      norm_num
    have h3 : (L:ℝ) + 1 < (2:ℝ) ^ (j + 2) := by
      rw [hcast2]
      exact hcast
    have hnat : L + 1 < 2 ^ (j + 2) := by exact_mod_cast h3
    have hlog : Nat.log 2 (L + 1) < j + 2 :=
      Nat.log_lt_of_lt_pow (by omega : L + 1 ≠ 0) hnat
    have hcount : SphereLib.Slepian.shellCount L = 1 + Nat.log 2 (L + 1) :=
      SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_val L
    simp only [Finset.mem_Ico]
    omega
  have hIco : (Finset.Ico (SphereLib.Slepian.shellCount L - 2)
      (SphereLib.Slepian.shellCount L)).card ≤ 2 := by
    rw [Nat.card_Ico]
    omega
  exact le_trans (Finset.card_le_card hss) hIco

theorem tOf_supp_card (L a : ℕ) :
    ((Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0)).card
      ≤ stM L + 2 * stB L + 2 := by
  classical
  by_cases ha : a < stQ L
  · have hss : ((Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0))
      ⊆ Finset.Ico (a * stM L + 1 - stB L) ((a + 1) * stM L + stB L) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hpos : 0 < tOf L a j := lt_of_not_ge (fun h => hj2 (le_antisymm h (tOf_nonneg L a j)))
      have h1 : a * stM L < j + stB L := tOf_supp_left L a j hpos
      have h2 : j + stB L < (a + 1) * stM L + 2 * stB L :=
        tOf_supp_right L a j hj1 ha hpos
      simp only [Finset.mem_Ico]
      constructor
      · omega
      · omega
    have hIco : (Finset.Ico (a * stM L + 1 - stB L) ((a + 1) * stM L + stB L)).card
        = ((a + 1) * stM L + stB L) - (a * stM L + 1 - stB L) := Nat.card_Ico _ _
    have hstep : a * stM L ≤ (a + 1) * stM L := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right _ _
    have hIco2 : ((a + 1) * stM L + stB L) - (a * stM L + 1 - stB L) ≤ stM L + 2 * stB L + 2 := by
      generalize hg : a * stM L = u
      have hy : (a + 1) * stM L = u + stM L := by
        rw [Nat.add_mul, Nat.one_mul, hg]
      rw [hy]
      omega
    have := Finset.card_le_card hss
    rw [hIco] at this
    omega
  · have hz : ∀ j : ℕ, tOf L a j = 0 := by
      intro j
      unfold tOf
      have h1 : stH L a j = 0 := h02 L a j (Nat.not_lt.mp ha)
      have h2 : stH L (a + 1) j = 0 := by
        have : stQ L ≤ a + 1 := le_trans (Nat.not_lt.mp ha) (Nat.le_succ a)
        exact h02 L (a + 1) j this
      rw [h1, h2, sub_zero]
    have hempty : ((Finset.range (SphereLib.Slepian.shellCount L)).filter
        (fun j => tOf L a j ≠ 0)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro j hj
      simp only [Finset.mem_filter] at hj
      exact absurd (hz j) hj.2
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

theorem ramp_cross (L j k : ℕ) :
    1 - ∑ a ∈ Finset.range (stQ L), tOf L a j * tOf L a k
      = ∑ a ∈ Finset.range (stQ L), ∑ c ∈ Finset.range (stQ L),
          if a = c then (0 : ℝ) else tOf L a j * tOf L c k := by
  have hj := tOf_sum_one L j
  have hk := tOf_sum_one L k
  have hprod : (∑ a ∈ Finset.range (stQ L), tOf L a j) * (∑ c ∈ Finset.range (stQ L), tOf L c k)
      = ∑ a ∈ Finset.range (stQ L), ∑ c ∈ Finset.range (stQ L), tOf L a j * tOf L c k :=
    Finset.sum_mul_sum _ _ _ _
  rw [hj, hk] at hprod
  have hprod' : (1 : ℝ) = ∑ a ∈ Finset.range (stQ L), ∑ c ∈ Finset.range (stQ L),
      tOf L a j * tOf L c k := by
    rw [← hprod]
    ring
  rw [hprod', ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hB : (∑ c ∈ Finset.range (stQ L), (if a = c then tOf L a j * tOf L a k else 0))
      = tOf L a j * tOf L a k := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      have hne : a ≠ b := Ne.symm hba
      simp [hne]
    · intro ha'
      exact absurd ha ha'
  have hkey : (∑ c ∈ Finset.range (stQ L), tOf L a j * tOf L c k)
        - (∑ c ∈ Finset.range (stQ L), if a = c then tOf L a j * tOf L a k else 0)
      = ∑ c ∈ Finset.range (stQ L),
          (tOf L a j * tOf L c k - (if a = c then tOf L a j * tOf L a k else 0)) := by
    rw [Finset.sum_sub_distrib]
  have hA : (∑ c ∈ Finset.range (stQ L), tOf L a j * tOf L c k) - tOf L a j * tOf L a k
      = ∑ c ∈ Finset.range (stQ L), if a = c then (0 : ℝ) else tOf L a j * tOf L c k := by
    rw [← hB, hkey]
    apply Finset.sum_congr rfl
    intro c hc
    by_cases hac : a = c
    · subst hac
      simp
    · have h1 : (if a = c then (0 : ℝ) else tOf L a j * tOf L c k) = tOf L a j * tOf L c k := by
        simp [hac]
      have h2 : (tOf L a j * tOf L c k - if a = c then tOf L a j * tOf L a k else 0)
          = tOf L a j * tOf L c k := by
        simp [hac]
      rw [h1, h2]
  rw [hA]


theorem Ff_eq_cross (L j k : ℕ) :
    Ff L j k = ∑ a ∈ Finset.range (stQ L), ∑ c ∈ Finset.range (stQ L),
        (if a = c then (0:ℝ) else tOf L a j * tOf L c k) := by
  unfold Ff
  exact ramp_cross L j k

theorem Ff_nonneg (L j k : ℕ) : 0 ≤ Ff L j k := by
  rw [Ff_eq_cross]
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun c _ => by
    by_cases hac : a = c
    · simp [hac]
    · simp [hac]
      exact mul_nonneg (tOf_nonneg L a j) (tOf_nonneg L c k)))

theorem Ff_le_one (L j k : ℕ) : Ff L j k ≤ 1 := by
  unfold Ff
  have hnn : (0:ℝ) ≤ ∑ a ∈ Finset.range (stQ L), tOf L a j * tOf L a k :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (tOf_nonneg L a j) (tOf_nonneg L a k))
  linarith

/-! ### finset helpers -/

theorem sum_ite_const {ι : Type} (s : Finset ι) (p : Prop) [Decidable p] (f : ι → ℝ) :
    ∑ i ∈ s, (if p then f i else 0) = if p then ∑ i ∈ s, f i else 0 := by
  by_cases hp : p <;> simp [hp]

theorem ite_or_split (p q : Prop) [Decidable p] [Decidable q] (x : ℝ) :
    (if p ∨ q then x else 0) = (if p then x else 0) + (if p then (0:ℝ) else (if q then x else 0)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem abs_ite_zero (p : Prop) [Decidable p] (y : ℝ) :
    |(if p then y else 0)| = if p then |y| else 0 := by
  by_cases hp : p <;> simp [hp]

theorem sum_ite_mem {ι : Type} [DecidableEq ι] (s S : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (if i ∈ S then f i else 0) = ∑ i ∈ s ∩ S, f i := by
  classical
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

theorem sum_sub_ite {ι : Type} (s : Finset ι) (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) :
    ∑ i ∈ s, (if P i then (0:ℝ) else f i) = ∑ i ∈ s, f i - ∑ i ∈ s, (if P i then f i else 0) := by
  have h : ∑ i ∈ s, f i - ∑ i ∈ s, (if P i then f i else 0)
      = ∑ i ∈ s, (f i - (if P i then f i else 0)) := (Finset.sum_sub_distrib _ _).symm
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hPi : P i <;> simp [hPi]

theorem abs_one_sub_le_one {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) : |1 - x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

theorem sum_const_mul_real {ι : Type} (s : Finset ι) (B : ℝ) :
    ∑ _i ∈ s, B = B * (s.card : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### a block's support in the shell index has at most `(b+2)^2` elements -/

theorem tOf_supp_real (L c : ℕ) :
    (((Finset.range (SphereLib.Slepian.shellCount L)).filter (fun k => tOf L c k ≠ 0)).card : ℝ)
      ≤ ((stB L : ℝ) + 2) ^ 2 := by
  have h1 : ((Finset.range (SphereLib.Slepian.shellCount L)).filter (fun k => tOf L c k ≠ 0)).card
      ≤ stM L + 2 * stB L + 2 := tOf_supp_card L c
  have hM : (stM L : ℕ) = stB L ^ 2 := rfl
  have e1 : ((stM L + 2 * stB L + 2 : ℕ) : ℝ) = (stB L : ℝ) ^ 2 + 2 * (stB L : ℝ) + 2 := by
    rw [hM]
    push_cast
    ring
  have h2 : ((stM L + 2 * stB L + 2 : ℕ) : ℝ) ≤ ((stB L : ℝ) + 2) ^ 2 := by
    rw [e1]
    have hb : (0:ℝ) ≤ stB L := by exact_mod_cast Nat.zero_le _
    rw [add_sq]
    nlinarith
  exact le_trans (Nat.cast_le.2 h1) h2

/-! ### the SUBMASS self bound with a nonnegative constant -/

theorem tval_self_le0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ) (S : Finset ℕ)
    (t : ℕ → ℝ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    S ⊆ Finset.range (SphereLib.Slepian.shellCount L) → (∀ j ∈ S, 0 ≤ t j ∧ t j ≤ 1) →
    tval Ω L (fun j => if j ∈ S then t j else 0) (fun j => if j ∈ S then t j else 0)
      ≤ C * P * ((L : ℝ) + 1) * S.card := by
  obtain ⟨C, hC⟩ := tval_self_le
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro Ω P L S t hΩ hP hcb hsub hbd
  have h1 := hC Ω P L S t hΩ hP hcb hsub hbd
  have hnn : (0:ℝ) ≤ P * ((L : ℝ) + 1) * (S.card : ℝ) := by positivity
  have hle : C * (P * ((L : ℝ) + 1) * (S.card : ℝ))
      ≤ (max C 0) * (P * ((L : ℝ) + 1) * (S.card : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) hnn
  have h1a : C * P * ((L : ℝ) + 1) * S.card = C * (P * ((L : ℝ) + 1) * (S.card : ℝ)) := by ring
  have h2a : (max C 0) * P * ((L : ℝ) + 1) * S.card
      = (max C 0) * (P * ((L : ℝ) + 1) * (S.card : ℝ)) := by ring
  rw [h1a] at h1
  rw [h2a]
  exact le_trans h1 hle

theorem dmT_congr (L : ℕ) (u v : ℕ → ℝ)
    (h : ∀ j, j < SphereLib.Slepian.shellCount L → u j = v j) :
    dmT L u = dmT L v := by
  rw [dmT_eq, dmT_eq]
  refine congrArg (SphereLib.Slepian.degreeMultiplier L) ?_
  funext l
  exact Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.1 hj)])

theorem tval_congr (Ω : Set (ℝ × ℝ)) (L : ℕ) (u u' v v' : ℕ → ℝ)
    (hu : ∀ j, j < SphereLib.Slepian.shellCount L → u j = u' j)
    (hv : ∀ j, j < SphereLib.Slepian.shellCount L → v j = v' j) :
    tval Ω L u v = tval Ω L u' v' := by
  unfold tval
  rw [dmT_congr L u u' hu, dmT_congr L v v' hv]

/-! ### a one-shell vector -/

theorem tval_delta (Ω : Set (ℝ × ℝ)) (L j : ℕ) (v : ℕ → ℝ) (hj : j < SphereLib.Slepian.shellCount L) :
    tval Ω L (fun i => if i = j then (1:ℝ) else 0) v
      = ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), v k * kap Ω L j k := by
  unfold tval
  rw [trace_expand_re]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single j]
  · simp
  · intro b hb hbj
    simp [hbj]
  · intro hj'
    exact absurd (Finset.mem_range.2 hj) hj'

theorem tval_tOf_congr (Ω : Set (ℝ × ℝ)) (L c : ℕ) :
    tval Ω L (tOf L c) (tOf L c)
      = tval Ω L (fun k => if k ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun x => tOf L c x ≠ 0) then tOf L c k else 0)
          (fun k => if k ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun x => tOf L c x ≠ 0) then tOf L c k else 0) := by
  have h : ∀ k : ℕ, k < SphereLib.Slepian.shellCount L →
      tOf L c k = (if k ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun x => tOf L c x ≠ 0) then tOf L c k else 0) := by
    intro k hk
    by_cases hz : tOf L c k = 0
    · simp [hz]
    · have hmem : k ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun x => tOf L c x ≠ 0) := by
        simp [hk, hz]
      simp [hmem]
  exact tval_congr Ω L (tOf L c) _ (tOf L c) _ (fun j hj => h j hj) (fun j hj => h j hj)


theorem tval_pair_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j c : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    j < SphereLib.Slepian.shellCount L →
    |tval Ω L (fun i => if i = j then (1:ℝ) else 0) (tOf L c)|
      ≤ C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) := by
  obtain ⟨C, hC0, hC⟩ := tval_self_le0
  refine ⟨C, hC0, ?_⟩
  intro Ω P L j c hΩ hP hcb hj
  classical
  have hu : tval Ω L (fun i => if i = j then (1:ℝ) else 0) (fun i => if i = j then (1:ℝ) else 0)
      ≤ C * P * ((L:ℝ) + 1) := by
    have h := hC Ω P L ({j} : Finset ℕ) (fun _ => 1) hΩ hP hcb
      (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hj))
      (fun x hx => by norm_num)
    have heq : (fun i => if i ∈ ({j} : Finset ℕ) then (1:ℝ) else 0)
        = (fun i => if i = j then (1:ℝ) else 0) := by
      funext i
      simp
    rw [heq] at h
    have h1 : (((({j} : Finset ℕ).card : ℕ)) : ℝ) = 1 := by simp
    rw [h1] at h
    rw [mul_one] at h
    exact h
  set S : Finset ℕ := (Finset.range (SphereLib.Slepian.shellCount L)).filter
      (fun x => tOf L c x ≠ 0) with hS
  have hv0 : tval Ω L (fun k => if k ∈ S then tOf L c k else 0)
        (fun k => if k ∈ S then tOf L c k else 0)
      ≤ C * P * ((L:ℝ) + 1) * S.card := by
    apply hC Ω P L S (tOf L c) hΩ hP hcb
    · intro x hx
      simp [hS] at hx
      exact Finset.mem_range.2 hx.1
    · intro x hx
      simp [hS] at hx
      constructor
      · exact tOf_nonneg L c x
      · exact tOf_le_one L c x
  have hv : tval Ω L (tOf L c) (tOf L c) ≤ C * P * ((L:ℝ) + 1) * ((stB L : ℝ) + 2) ^ 2 := by
    rw [← tval_tOf_congr Ω L c] at hv0
    have h2 : C * P * ((L:ℝ) + 1) * S.card = (C * P * ((L:ℝ) + 1)) * (S.card : ℝ) := by ring
    rw [h2] at hv0
    have h1 : (C * P * ((L:ℝ) + 1)) * (S.card : ℝ)
        ≤ (C * P * ((L:ℝ) + 1)) * (((stB L : ℝ) + 2) ^ 2) := by
      apply mul_le_mul_of_nonneg_left
      · exact tOf_supp_real L c
      · positivity
    have h3 : C * P * ((L:ℝ) + 1) * ((stB L : ℝ) + 2) ^ 2
        = (C * P * ((L:ℝ) + 1)) * (((stB L : ℝ) + 2) ^ 2) := by ring
    rw [h3]
    exact le_trans hv0 h1
  have hX0 : (0:ℝ) ≤ C * P * ((L:ℝ) + 1) := by positivity
  have hcs := tval_abs_le Ω L (fun i => if i = j then (1:ℝ) else 0) (tOf L c) hΩ
  have hs1 : Real.sqrt (tval Ω L (fun i => if i = j then (1:ℝ) else 0)
      (fun i => if i = j then (1:ℝ) else 0)) ≤ Real.sqrt (C * P * ((L:ℝ) + 1)) :=
    Real.sqrt_le_sqrt hu
  have hs2 : Real.sqrt (tval Ω L (tOf L c) (tOf L c))
      ≤ Real.sqrt (C * P * ((L:ℝ) + 1) * ((stB L : ℝ) + 2) ^ 2) :=
    Real.sqrt_le_sqrt hv
  have hsq : Real.sqrt (C * P * ((L:ℝ) + 1) * ((stB L : ℝ) + 2) ^ 2)
      = Real.sqrt (C * P * ((L:ℝ) + 1)) * ((stB L : ℝ) + 2) := by
    rw [Real.sqrt_mul hX0]
    have hb : (0:ℝ) ≤ (stB L : ℝ) + 2 := by positivity
    rw [Real.sqrt_sq hb]
  have hboth : Real.sqrt (tval Ω L (fun i => if i = j then (1:ℝ) else 0)
        (fun i => if i = j then (1:ℝ) else 0)) * Real.sqrt (tval Ω L (tOf L c) (tOf L c))
      ≤ Real.sqrt (C * P * ((L:ℝ) + 1)) *
          Real.sqrt (C * P * ((L:ℝ) + 1) * ((stB L : ℝ) + 2) ^ 2) :=
    mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hsq] at hboth
  have hfin : Real.sqrt (C * P * ((L:ℝ) + 1)) *
      (Real.sqrt (C * P * ((L:ℝ) + 1)) * ((stB L : ℝ) + 2))
      = C * P * ((L:ℝ) + 1) * ((stB L : ℝ) + 2) := by
    rw [← mul_assoc, Real.mul_self_sqrt hX0]
  exact le_trans hcs (le_trans hboth (le_of_eq hfin))

theorem Ff_symm (L j k : ℕ) : Ff L j k = Ff L k j := by
  unfold Ff
  have h : (∑ a ∈ Finset.range (stQ L), tOf L a j * tOf L a k)
      = (∑ a ∈ Finset.range (stQ L), tOf L a k * tOf L a j) :=
    Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  rw [h]

theorem row_identity (Ω : Set (ℝ × ℝ)) (L j : ℕ) :
    ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k
      = ∑ c ∈ Finset.range (stQ L), (1 - tOf L c j) *
          (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), tOf L c k * kap Ω L j k) := by
  classical
  set J : ℕ := SphereLib.Slepian.shellCount L
  set q : ℕ := stQ L
  have hF : ∀ k : ℕ, Ff L j k = 1 - ∑ a ∈ Finset.range q, tOf L a j * tOf L a k := fun k => rfl
  have hsumA : (∑ k ∈ Finset.range J, (∑ a ∈ Finset.range q, tOf L a j * tOf L a k) * kap Ω L j k)
      = ∑ a ∈ Finset.range q, tOf L a j * (∑ k ∈ Finset.range J, tOf L a k * kap Ω L j k) := by
    have h1 : ∑ k ∈ Finset.range J, (∑ a ∈ Finset.range q, tOf L a j * tOf L a k) * kap Ω L j k
        = ∑ k ∈ Finset.range J, ∑ a ∈ Finset.range q, (tOf L a j * tOf L a k) * kap Ω L j k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Finset.sum_mul (Finset.range q) (fun a => tOf L a j * tOf L a k) (kap Ω L j k)
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hkap : (∑ k ∈ Finset.range J, kap Ω L j k)
      = ∑ c ∈ Finset.range q, (∑ k ∈ Finset.range J, tOf L c k * kap Ω L j k) := by
    have h1 : (∑ c ∈ Finset.range q, (∑ k ∈ Finset.range J, tOf L c k * kap Ω L j k))
        = ∑ k ∈ Finset.range J, (∑ c ∈ Finset.range q, tOf L c k) * kap Ω L j k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      exact (Finset.sum_mul (Finset.range q) (fun c => tOf L c k) (kap Ω L j k)).symm
    rw [h1]
    apply Finset.sum_congr rfl
    intro k hk
    rw [tOf_sum_one, one_mul]
  have hmain : ∑ k ∈ Finset.range J, Ff L j k * kap Ω L j k
      = (∑ c ∈ Finset.range q, (∑ k ∈ Finset.range J, tOf L c k * kap Ω L j k))
        - (∑ a ∈ Finset.range q, tOf L a j * (∑ k ∈ Finset.range J, tOf L a k * kap Ω L j k)) := by
    have h1 : ∑ k ∈ Finset.range J, Ff L j k * kap Ω L j k
        = ∑ k ∈ Finset.range J, (kap Ω L j k
            - (∑ a ∈ Finset.range q, tOf L a j * tOf L a k) * kap Ω L j k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hF k]
      ring
    rw [h1, Finset.sum_sub_distrib, hsumA]
    rw [hkap]
  rw [hmain]
  have hterm : ∀ c ∈ Finset.range q,
      (1 - tOf L c j) * (∑ k ∈ Finset.range J, tOf L c k * kap Ω L j k)
        = (∑ k ∈ Finset.range J, tOf L c k * kap Ω L j k)
          - tOf L c j * (∑ k ∈ Finset.range J, tOf L c k * kap Ω L j k) := by
    intro c hc
    ring
  rw [Finset.sum_congr rfl hterm]
  exact (Finset.sum_sub_distrib _ _).symm


theorem col_eq_row (Ω : Set (ℝ × ℝ)) (L k : ℕ) :
    ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L k j * kap Ω L k j := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [Ff_symm L j k, kap_symm Ω L j k]

theorem row_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    j < SphereLib.Slepian.shellCount L →
    |∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k|
      ≤ C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := tval_pair_bound
  refine ⟨C, hC0, ?_⟩
  intro Ω P L j hΩ hP hcb hj
  classical
  rw [row_identity Ω L j]
  have hA : ∀ c : ℕ, c ∈ Finset.range (stQ L) →
      |∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), tOf L c k * kap Ω L j k|
        ≤ C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) := by
    intro c hc
    have hkey : (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), tOf L c k * kap Ω L j k)
        = tval Ω L (fun i => if i = j then (1:ℝ) else 0) (tOf L c) :=
      (tval_delta Ω L j (tOf L c) hj).symm
    rw [hkey]
    exact hC Ω P L j c hΩ hP hcb hj
  have h1 : |∑ c ∈ Finset.range (stQ L), (1 - tOf L c j) *
        (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), tOf L c k * kap Ω L j k)|
      ≤ ∑ c ∈ Finset.range (stQ L),
          |(1 - tOf L c j) * (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), tOf L c k * kap Ω L j k)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ c ∈ Finset.range (stQ L),
        |(1 - tOf L c j) * (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), tOf L c k * kap Ω L j k)|)
      ≤ ∑ c ∈ Finset.range (stQ L), (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2)) := by
    apply Finset.sum_le_sum
    intro c hc
    rw [abs_mul]
    have hle : |1 - tOf L c j| ≤ 1 := abs_one_sub_le_one (tOf_nonneg L c j) (tOf_le_one L c j)
    have hB := hA c hc
    have hnn : (0:ℝ) ≤ C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) := by positivity
    have h4 : |1 - tOf L c j| *
        |∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), tOf L c k * kap Ω L j k|
        ≤ (1:ℝ) * (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2)) :=
      mul_le_mul hle hB (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    rw [one_mul] at h4
    exact h4
  have h3 : (∑ c ∈ Finset.range (stQ L), (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2)))
      = (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2)) * (stQ L : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [h3] at h2
  exact le_trans h1 h2

theorem top_row_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L k : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|
      ≤ C * P * ((L : ℝ) + 1) * (2:ℝ) := by
  obtain ⟨C, hC0, hC⟩ := shellmass_kap_abs
  refine ⟨C, hC0, ?_⟩
  intro Ω P L k hΩ hP hcb
  classical
  have hterm : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      |Ff L j k * kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) := by
    intro j hj
    rw [abs_mul]
    have hF : |Ff L j k| ≤ (1:ℝ) := abs_le.mpr ⟨by linarith [Ff_nonneg L j k], Ff_le_one L j k⟩
    have hK : |kap Ω L j k| ≤ C * P * ((L:ℝ)+1) := hC Ω P L j k hΩ hP hcb
    have hnn : (0:ℝ) ≤ C * P * ((L : ℝ) + 1) := by positivity
    have h1 : |Ff L j k| * |kap Ω L j k| ≤ (1:ℝ) * (C * P * ((L : ℝ) + 1)) :=
      mul_le_mul hF hK (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    rw [one_mul] at h1
    exact h1
  have h1 : |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|
      ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          |(if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        |(if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|)
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j ∈ stTopSet L then |Ff L j k * kap Ω L j k| else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact abs_ite_zero (j ∈ stTopSet L) _
  have h3 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j ∈ stTopSet L then |Ff L j k * kap Ω L j k| else 0))
      ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j ∈ stTopSet L then C * P * ((L : ℝ) + 1) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases hh : j ∈ stTopSet L
    · simp [hh]
      rw [← abs_mul]
      exact hterm j hj
    · simp [hh]
  have h4 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j ∈ stTopSet L then C * P * ((L : ℝ) + 1) else 0))
      = (C * P * ((L : ℝ) + 1)) * ((Finset.range (SphereLib.Slepian.shellCount L)
          ∩ stTopSet L).card : ℝ) := by
    rw [sum_ite_mem, sum_const_mul_real]
  have h5 : (Finset.range (SphereLib.Slepian.shellCount L) ∩ stTopSet L) = stTopSet L := by
    apply Finset.inter_eq_right.2
    exact Finset.filter_subset _ _
  rw [h5] at h4
  have h6 : ((stTopSet L).card : ℝ) ≤ 2 := by exact_mod_cast stTopSet_card L
  have hnn : (0:ℝ) ≤ C * P * ((L : ℝ) + 1) := by positivity
  have h7 : (C * P * ((L : ℝ) + 1)) * ((stTopSet L).card : ℝ)
      ≤ (C * P * ((L : ℝ) + 1)) * (2:ℝ) :=
    mul_le_mul_of_nonneg_left h6 hnn
  rw [h4] at h3
  exact le_trans (le_trans h1 (le_trans (le_of_eq h2) h3)) h7


theorem abs_sub_le_abs_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  have h := abs_add_le x (-y)
  rw [abs_neg] at h
  have h2 : x + -y = x - y := by ring
  rw [← h2]
  exact h

theorem abs_sum_ite_le {ι : Type} [DecidableEq ι] (s S : Finset ι) (y : ι → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hy : ∀ i ∈ s, |y i| ≤ B) :
    |∑ i ∈ s, (if i ∈ S then y i else 0)| ≤ B * ((s ∩ S).card : ℝ) := by
  classical
  have h1 : |∑ i ∈ s, (if i ∈ S then y i else 0)| ≤ ∑ i ∈ s, |(if i ∈ S then y i else 0)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ i ∈ s, |(if i ∈ S then y i else 0)|) = ∑ i ∈ s, (if i ∈ S then |y i| else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact abs_ite_zero (i ∈ S) (y i)
  have h3 : (∑ i ∈ s, (if i ∈ S then |y i| else 0)) = ∑ i ∈ s ∩ S, |y i| := sum_ite_mem s S _
  have h4 : (∑ i ∈ s ∩ S, |y i|) ≤ ∑ i ∈ s ∩ S, B :=
    Finset.sum_le_sum (fun i hi => hy i (Finset.mem_inter.mp hi).1)
  have h5 : (∑ i ∈ s ∩ S, B) = B * ((s ∩ S).card : ℝ) := sum_const_mul_real _ _
  rw [h2, h3] at h1
  rw [h5] at h4
  exact le_trans h1 h4

theorem double_sum_split (Ω : Set (ℝ × ℝ)) (L : ℕ) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0))
      = (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j ∈ stTopSet L then
            ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k else 0))
        + (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if k ∈ stTopSet L then
            ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
              - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
                  (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0))) else 0)) := by
  classical
  set Jf : Finset ℕ := Finset.range (SphereLib.Slepian.shellCount L) with hJf
  set T : Finset ℕ := stTopSet L with hT
  have hsplit : ∀ (j k : ℕ), (if j ∈ T ∨ k ∈ T then Ff L j k * kap Ω L j k else 0)
      = (if j ∈ T then Ff L j k * kap Ω L j k else 0)
        + (if j ∈ T then (0:ℝ) else (if k ∈ T then Ff L j k * kap Ω L j k else 0)) := by
    intro j k
    exact ite_or_split (j ∈ T) (k ∈ T) (Ff L j k * kap Ω L j k)
  have h1 : (∑ j ∈ Jf, ∑ k ∈ Jf, (if j ∈ T ∨ k ∈ T then Ff L j k * kap Ω L j k else 0))
      = (∑ j ∈ Jf, ∑ k ∈ Jf, (if j ∈ T then Ff L j k * kap Ω L j k else 0))
        + (∑ j ∈ Jf, ∑ k ∈ Jf, (if j ∈ T then (0:ℝ) else (if k ∈ T then Ff L j k * kap Ω L j k else 0))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact hsplit j k
  have hp1 : (∑ j ∈ Jf, ∑ k ∈ Jf, (if j ∈ T then Ff L j k * kap Ω L j k else 0))
      = ∑ j ∈ Jf, (if j ∈ T then ∑ k ∈ Jf, Ff L j k * kap Ω L j k else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_ite_const Jf (j ∈ T) (fun k => Ff L j k * kap Ω L j k)
  have hp2 : (∑ j ∈ Jf, ∑ k ∈ Jf, (if j ∈ T then (0:ℝ) else (if k ∈ T then Ff L j k * kap Ω L j k else 0)))
      = ∑ k ∈ Jf, (if k ∈ T then
          ((∑ j ∈ Jf, Ff L j k * kap Ω L j k)
            - (∑ j ∈ Jf, (if j ∈ T then Ff L j k * kap Ω L j k else 0))) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkk : k ∈ T
    · rw [if_pos hkk]
      have hinner : ∀ j ∈ Jf, (if j ∈ T then (0:ℝ) else (if k ∈ T then Ff L j k * kap Ω L j k else 0))
          = (if j ∈ T then (0:ℝ) else Ff L j k * kap Ω L j k) := by
        intro j hj
        simp [hkk]
      rw [Finset.sum_congr rfl hinner]
      exact sum_sub_ite Jf (fun j => j ∈ T) (fun j => Ff L j k * kap Ω L j k)
    · rw [if_neg hkk]
      have hinner : ∀ j ∈ Jf, (if j ∈ T then (0:ℝ) else (if k ∈ T then Ff L j k * kap Ω L j k else 0)) = (0:ℝ) := by
        intro j hj
        simp [hkk]
      rw [Finset.sum_congr rfl hinner]
      exact Finset.sum_const_zero
  rw [h1, hp1, hp2]

theorem main : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P →
    |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|
      ≤ K * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2)) := by
  obtain ⟨C, hC0, hC⟩ := row_bound
  obtain ⟨C1, hC10, hC1⟩ := top_row_bound
  refine ⟨4 * C + 4 * C1, by positivity, ?_⟩
  intro Ω P L hΩ hP hcb
  classical
  have hrow : ∀ j : ℕ, j < SphereLib.Slepian.shellCount L →
      |∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k|
        ≤ C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ) :=
    fun j hj => hC Ω P L j hΩ hP hcb hj
  have hcol : ∀ k : ℕ, k < SphereLib.Slepian.shellCount L →
      |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k|
        ≤ C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ) := by
    intro k hk
    rw [col_eq_row Ω L k]
    exact hrow k hk
  have htop : ∀ k : ℕ, k < SphereLib.Slepian.shellCount L →
      |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|
        ≤ C1 * P * ((L : ℝ) + 1) * (2:ℝ) :=
    fun k hk => hC1 Ω P L k hΩ hP hcb
  have hc2 : ((Finset.range (SphereLib.Slepian.shellCount L) ∩ stTopSet L).card : ℝ) ≤ (2:ℝ) := by
    have h5 : (Finset.range (SphereLib.Slepian.shellCount L) ∩ stTopSet L) = stTopSet L := by
      apply Finset.inter_eq_right.2
      exact Finset.filter_subset _ _
    rw [h5]
    exact_mod_cast stTopSet_card L
  have hT1 : |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j ∈ stTopSet L then
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k else 0)|
      ≤ (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ)) * (2:ℝ) := by
    have h := abs_sum_ite_le (Finset.range (SphereLib.Slepian.shellCount L)) (stTopSet L)
      (fun j => ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
      (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ))
      (by positivity)
      (fun i hi => hrow i (Finset.mem_range.1 hi))
    have hnn : (0:ℝ) ≤ C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ) := by positivity
    exact le_trans h (mul_le_mul_of_nonneg_left hc2 hnn)
  have hT2 : |∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if k ∈ stTopSet L then
          ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
            - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
                (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0))) else 0)|
      ≤ ((C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ))
          + (C1 * P * ((L : ℝ) + 1) * (2:ℝ))) * (2:ℝ) := by
    have hy : ∀ k : ℕ, k < SphereLib.Slepian.shellCount L →
        |(∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
          - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
              (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0))|
        ≤ (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ)) + (C1 * P * ((L : ℝ) + 1) * (2:ℝ)) := by
      intro k hk
      exact le_trans (abs_sub_le_abs_add _ _) (add_le_add (hcol k hk) (htop k hk))
    have h := abs_sum_ite_le (Finset.range (SphereLib.Slepian.shellCount L)) (stTopSet L)
      (fun k => (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
          - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
              (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)))
      ((C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ)) + (C1 * P * ((L : ℝ) + 1) * (2:ℝ)))
      (by positivity)
      (fun i hi => hy i (Finset.mem_range.1 hi))
    have hnn : (0:ℝ) ≤ (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ))
        + (C1 * P * ((L : ℝ) + 1) * (2:ℝ)) := by positivity
    exact le_trans h (mul_le_mul_of_nonneg_left hc2 hnn)
  rw [double_sum_split Ω L]
  have hadd : |(∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j ∈ stTopSet L then ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k else 0))
      + (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if k ∈ stTopSet L then
          ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
            - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
                (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0))) else 0))|
      ≤ |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j ∈ stTopSet L then ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k else 0)|
        + |∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if k ∈ stTopSet L then
            ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
              - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
                  (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0))) else 0)| :=
    abs_add_le _ _
  have hB2 : 2 * (C1 * P * ((L : ℝ) + 1) * (2:ℝ))
      ≤ 4 * (C1 * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))) := by
    have heq : 2 * (C1 * P * ((L : ℝ) + 1) * (2:ℝ)) = 4 * (C1 * P * ((L : ℝ) + 1)) := by ring
    have heq2 : 4 * (C1 * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2)))
        = (4 * (C1 * P * ((L : ℝ) + 1))) * ((stQ L : ℝ) * ((stB L : ℝ) + 2)) := by ring
    have hqb : (1:ℝ) ≤ (stQ L : ℝ) * ((stB L : ℝ) + 2) := by
      have h1 : (1:ℝ) ≤ (stQ L : ℝ) := by exact_mod_cast stQ_pos L
      have h2 : (1:ℝ) ≤ (stB L : ℝ) + 2 := by
        have h3 : (1:ℝ) ≤ (stB L : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (stB_pos' L))
        linarith
      have h4 : (1:ℝ) * (1:ℝ) ≤ (stQ L : ℝ) * ((stB L : ℝ) + 2) :=
        mul_le_mul h1 h2 (by norm_num) (by positivity)
      rw [one_mul] at h4
      exact h4
    have hnn : (0:ℝ) ≤ 4 * (C1 * P * ((L : ℝ) + 1)) := by positivity
    have hstep : (4 * (C1 * P * ((L : ℝ) + 1))) * (1:ℝ)
        ≤ (4 * (C1 * P * ((L : ℝ) + 1))) * ((stQ L : ℝ) * ((stB L : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left hqb hnn
    rw [mul_one] at hstep
    rw [heq, heq2]
    exact hstep
  have hsum' : |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j ∈ stTopSet L then ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k else 0)|
        + |∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if k ∈ stTopSet L then
            ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
              - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
                  (if j ∈ stTopSet L then Ff L j k * kap Ω L j k else 0))) else 0)|
      ≤ 4 * (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ))
        + 2 * (C1 * P * ((L : ℝ) + 1) * (2:ℝ)) := by
    have hstep := add_le_add hT1 hT2
    have heq : (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ)) * (2:ℝ)
          + ((C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ))
              + (C1 * P * ((L : ℝ) + 1) * (2:ℝ))) * (2:ℝ)
        = 4 * (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ))
          + 2 * (C1 * P * ((L : ℝ) + 1) * (2:ℝ)) := by ring
    rw [heq] at hstep
    exact hstep
  have hsum2 : 4 * (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ))
        + 2 * (C1 * P * ((L : ℝ) + 1) * (2:ℝ))
      ≤ 4 * (C * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2)))
        + 4 * (C1 * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))) := by
    have ha : 4 * (C * P * ((L : ℝ) + 1) * ((stB L : ℝ) + 2) * (stQ L : ℝ))
        = 4 * (C * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))) := by ring
    rw [ha]
    exact add_le_add le_rfl hB2
  have hgoal : (4 * C + 4 * C1) * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))
      = 4 * (C * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2)))
        + 4 * (C1 * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))) := by
    ring
  have hall := le_trans hadd (le_trans hsum' hsum2)
  rw [← hgoal] at hall
  exact hall


end SphereLib.Internal.Region.RegionMomentShellTransfer.HighestShellInteractionBound
