import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Crossing.ShellWeightPartition
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Crossing.DisjointMultiplierTraceBound
import SphereLib.Internal.Region.MaskedTraceMomentBound
import SphereLib.Internal.CapMoments.RegionGramProperties
import SphereLib.Internal.Crossing.SubshellMomentMassBound
import SphereLib.Internal.CapMoments.RegionVarianceLaw
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-! leaf SHELLTRANS3_st_excluded of blueprint SHELLTRANS3 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.ExcludedCellMomentLimit


theorem ex_psd_factor {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hB : @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _ B) :
    ∃ U : Matrix ι ι ℂ, star U = U ∧ U * U = B := by
  letI := RCLike.toPartialOrder (K := ℂ)
  letI := Matrix.instPartialOrder (n := ι) (𝕜 := ℂ)
  letI := Matrix.instStarOrderedRing (n := ι) (𝕜 := ℂ)
  letI := Matrix.instNonnegSpectrumClass (n := ι) (𝕜 := ℂ)
  let U := CFC.sqrt B
  exact ⟨U, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)).star_eq,
    CFC.sqrt_mul_sqrt_self B hB.nonneg⟩


theorem ex_trace_pow_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (k : ℕ) :
    (H ^ k).trace = ∑ i : ι, (((hH.eigenvalues i : ℝ) : ℂ) ^ k) := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hUe
  set Dl : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) with hDle
  have hu1 : star U * U = 1 := by
    rw [hUe]; exact Unitary.coe_star_mul_self _
  have hu2 : U * star U = 1 := by
    rw [hUe]; exact Unitary.coe_mul_star_self _
  have hspec : H = U * Dl * star U := by
    rw [hUe, hDle]
    exact hH.spectral_theorem
  have hpow : (H ^ k).trace = ((U * Dl * star U) ^ k).trace := by
    rw [hspec]
  rw [hpow,
    SphereLib.Slepian.Internal.KernelForm.Proof.kform_trace_conj_pow ι U Dl hu1 hu2 k,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl (fun i _ => rfl)


theorem ex_re_star_dot_self {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    0 < RCLike.re (star v ⬝ᵥ v) := by
  letI := RCLike.toPartialOrder (K := ℂ)
  letI := RCLike.toStarOrderedRing (K := ℂ)
  have h : (0 : ℂ) < star v ⬝ᵥ v :=
    (Matrix.dotProduct_star_self_pos_iff (v := v)).mpr hv
  exact (RCLike.pos_iff.mp h).1


theorem ex_eig_le_one {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hH1 : @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _ (1 - H))
    (i : ι) : hH.eigenvalues i ≤ 1 := by
  letI := RCLike.toPartialOrder (K := ℂ)
  set v : ι → ℂ := ⇑(hH.eigenvectorBasis i) with hvdef
  have hv : H *ᵥ v = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
    rw [hvdef]; exact hH.mulVec_eigenvectorBasis i
  have hvne : v ≠ 0 := by
    rw [hvdef]
    exact (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have hcalc : (1 - H) *ᵥ v = (((1 : ℝ) - hH.eigenvalues i : ℝ) : ℂ) • v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv]
    rw [show v - ((hH.eigenvalues i : ℝ) : ℂ) • v
        = (1 : ℂ) • v - ((hH.eigenvalues i : ℝ) : ℂ) • v by rw [one_smul]]
    rw [← sub_smul]
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  have hform : (0 : ℂ) ≤ star v ⬝ᵥ ((1 - H) *ᵥ v) := hH1.dotProduct_mulVec_nonneg v
  rw [hcalc] at hform
  have hdp : star v ⬝ᵥ ((((1 : ℝ) - hH.eigenvalues i : ℝ) : ℂ) • v)
      = (((1 : ℝ) - hH.eigenvalues i : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
    classical
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hdp] at hform
  have hre : (0 : ℝ) ≤ RCLike.re ((((1 : ℝ) - hH.eigenvalues i : ℝ) : ℂ) * (star v ⬝ᵥ v)) :=
    (RCLike.nonneg_iff.mp hform).1
  have hs := ex_re_star_dot_self hvne
  have hmul : RCLike.re ((((1 : ℝ) - hH.eigenvalues i : ℝ) : ℂ) * (star v ⬝ᵥ v))
      = (1 - hH.eigenvalues i) * RCLike.re (star v ⬝ᵥ v) := by
    show Complex.re ((((1 : ℝ) - hH.eigenvalues i : ℝ) : ℂ) * (star v ⬝ᵥ v)) = _
    rw [Complex.mul_re]
    simp
  rw [hmul] at hre
  by_contra hc
  have hgt : 1 < hH.eigenvalues i := lt_of_not_ge hc
  have hneg : 1 - hH.eigenvalues i < 0 := by linarith
  have hprod : (1 - hH.eigenvalues i) * RCLike.re (star v ⬝ᵥ v) < 0 :=
    mul_neg_of_neg_of_pos hneg hs
  linarith


theorem ex_conj_pow {ι : Type} [Fintype ι] [DecidableEq ι] (U A : Matrix ι ι ℂ) (k : ℕ) :
    (U * A * U) ^ (k + 1) = U * (A * (U * U)) ^ k * A * U := by
  induction k with
  | zero => noncomm_ring
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    noncomm_ring


theorem ex_trace_shift {ι : Type} [Fintype ι] [DecidableEq ι] (U A : Matrix ι ι ℂ) (k : ℕ) :
    ((U * A * U) ^ (k + 1)).trace = ((A * (U * U)) ^ (k + 1)).trace := by
  rw [ex_conj_pow U A k, pow_succ]
  have h1 : (U * (A * (U * U)) ^ k * A * U).trace
      = (((U * U) * (A * (U * U)) ^ k) * A).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1]
  rw [Matrix.trace_mul_comm]
  conv_lhs => rw [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]


theorem ex_moment_le_first {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (k : ℕ) (hk : 1 ≤ k)
    (hA : @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _ A)
    (hA1 : @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _ (1 - A))
    (hB : @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _ B)
    (hB1 : @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _ (1 - B)) :
    0 ≤ ((A * B) ^ k).trace.re ∧ ((A * B) ^ k).trace.re ≤ (A * B).trace.re := by
  letI := RCLike.toPartialOrder (K := ℂ)
  letI := RCLike.toIsOrderedAddMonoid (K := ℂ)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨U, hUs, hUU⟩ := ex_psd_factor hB
  set H : Matrix ι ι ℂ := U * A * U
  have hsA : star A = A := hA.isHermitian
  have hHherm : H.IsHermitian := by
    show star (U * A * U) = U * A * U
    simp only [star_mul, hUs, hsA]
    rw [← Matrix.mul_assoc]
  have hHpsd : @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _ H := by
    have h2 : (U * A * star U).PosSemidef := hA.mul_mul_conjTranspose_same U
    rw [hUs] at h2
    exact h2
  have hH1psd : @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _ (1 - H) := by
    have h2 : (U * (1 - A) * star U).PosSemidef := hA1.mul_mul_conjTranspose_same U
    rw [hUs] at h2
    have h3 : (1 : Matrix ι ι ℂ) - H = (1 - B) + U * (1 - A) * U := by
      rw [← hUU]
      show (1 : Matrix ι ι ℂ) - U * A * U = (1 - U * U) + U * (1 - A) * U
      noncomm_ring
    rw [h3]
    exact hB1.add h2
  have htr : ((A * B) ^ (m + 1)).trace = (H ^ (m + 1)).trace := by
    rw [show (A * B) ^ (m + 1) = (A * (U * U)) ^ (m + 1) by rw [hUU]]
    exact (ex_trace_shift U A m).symm
  have hsum1 : (H ^ (m + 1)).trace.re = ∑ i : ι, (hHherm.eigenvalues i) ^ (m + 1) := by
    rw [ex_trace_pow_eq_sum H hHherm (m + 1), Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re])
  have hsum0 : H.trace.re = ∑ i : ι, hHherm.eigenvalues i := by
    rw [Matrix.IsHermitian.trace_eq_sum_eigenvalues hHherm, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      show Complex.re ((hHherm.eigenvalues i : ℝ) : ℂ) = _
      rw [Complex.ofReal_re])
  have hEig : ∀ i, 0 ≤ hHherm.eigenvalues i := fun i =>
    Matrix.PosSemidef.eigenvalues_nonneg hHpsd i
  have hEig1 : ∀ i, hHherm.eigenvalues i ≤ 1 := fun i => ex_eig_le_one hHherm hH1psd i
  have hstep : ∀ i, (hHherm.eigenvalues i) ^ (m + 1) ≤ hHherm.eigenvalues i := by
    intro i
    have h0 := hEig i
    have h1 := hEig1 i
    have hp := pow_le_pow_of_le_one h0 h1 (Nat.le_add_left 1 m)
    rw [pow_one] at hp
    exact hp
  refine ⟨?_, ?_⟩
  · rw [htr, hsum1]
    exact Finset.sum_nonneg (fun i _ => pow_nonneg (hEig i) _)
  · rw [htr, hsum1]
    have htr1 : (A * B).trace = H.trace := by
      rw [show (A * B) = (A * (U * U)) by rw [hUU]]
      show (A * (U * U)).trace = (U * A * U).trace
      simpa using (ex_trace_shift U A 0).symm
    rw [htr1, hsum0]
    exact Finset.sum_le_sum (fun i _ => hstep i)



theorem ex_stB_ge_one (L : ℕ) : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L :=
  le_max_left 1 _


theorem ex_stH_mem (L a j : ℕ) :
    0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j ∧
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j ≤ 1 := by
  by_cases ha : a = 0
  · subst ha
    simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH, if_pos rfl]
    norm_num
  · by_cases hq : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a
    · simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH, if_neg ha, if_pos hq]
      exact ⟨le_refl 0, by norm_num⟩
    · simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH, if_neg ha, if_neg hq]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩


theorem ex_stH_mono (L a j : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j ≤
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j := by
  have hmem := ex_stH_mem L (a + 1) j
  by_cases ha : a = 0
  · subst ha
    simpa [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH] using hmem.2
  · have hne : a + 1 ≠ 0 := by omega
    by_cases hqa : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a
    · have hqa' : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a + 1 := by omega
      simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH, if_neg ha, if_neg hne,
        if_pos hqa, if_pos hqa']
      exact le_refl 0
    · by_cases hqa' : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a + 1
      · simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH, if_neg ha, if_neg hne,
          if_pos hqa', if_neg hqa]
        exact le_max_left _ _
      · have hmul : (a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) ≤
          (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
          Nat.mul_le_mul_right _ (Nat.le_add_right a 1)
        have hb : (0 : ℝ) < 2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) := by
          have := ex_stB_ge_one L
          positivity
        have hx : (((j : ℝ) - (((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
                (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) ≤
            (((j : ℝ) - ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
                (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hb)
          have hcast : ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) : ℝ) ≤
              (((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) : ℝ) :=
            Nat.cast_le.mpr hmul
          linarith
        simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH, if_neg ha, if_neg hne,
          if_neg hqa, if_neg hqa']
        exact max_le_max (le_refl 0) (min_le_min (le_refl 1) hx)



theorem ex_stRamp_term_nonneg (L a l : ℕ) (j : ℕ) :
    0 ≤ (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j) *
      SphereLib.Slepian.shellWeight L j l := by
  have h1 : (0 : ℝ) ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j := by
    have hmono := ex_stH_mono L a j
    have hmem := ex_stH_mem L a j
    linarith
  apply mul_nonneg h1
  by_cases hl : l ≤ L
  · exact (SphereLib.Internal.Crossing.ShellWeightPartition.whole L l hl).2 j |>.1
  · rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L j l (by omega)]


theorem ex_stRamp_nonneg (L a l : ℕ) :
    0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l := by
  unfold SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp
  exact Finset.sum_nonneg (fun j _ => ex_stRamp_term_nonneg L a l j)


theorem ex_stRamp_le_one (L a l : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l ≤ 1 := by
  unfold SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp
  by_cases hl : l ≤ L
  · have hsum := (SphereLib.Internal.Crossing.ShellWeightPartition.whole L l hl).1
    have hmem : ∀ j, 0 ≤ SphereLib.Slepian.shellWeight L j l ∧
        SphereLib.Slepian.shellWeight L j l ≤ 1 :=
      (SphereLib.Internal.Crossing.ShellWeightPartition.whole L l hl).2
    calc (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
            SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j) *
            SphereLib.Slepian.shellWeight L j l) ≤
        ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (1 : ℝ) * SphereLib.Slepian.shellWeight L j l := by
          apply Finset.sum_le_sum
          intro j hj
          have hmono := ex_stH_mono L a j
          have hm := ex_stH_mem L a j
          have hm' := ex_stH_mem L (a + 1) j
          have h1 : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
              SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j) ≤ 1 := by linarith
          exact mul_le_mul_of_nonneg_right h1 (hmem j).1
      _ = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          SphereLib.Slepian.shellWeight L j l := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
      _ = 1 := hsum
  · have hz : ∀ j, SphereLib.Slepian.shellWeight L j l = 0 := by
      intro j
      exact SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L j l (by omega)
    calc (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
            SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j) *
            SphereLib.Slepian.shellWeight L j l)
        = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), (0 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hz j, mul_zero]
      _ = 0 := by simp
      _ ≤ 1 := by norm_num


theorem ex_J_le_qM (L : ℕ) : SphereLib.Slepian.shellCount L ≤
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L *
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  have hM : 0 < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
    have h1 : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := ex_stB_ge_one L
    have h2 : 0 < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := by omega
    unfold SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM
    exact pow_pos h2 2
  by_contra hc
  have hlt : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L *
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L <
      SphereLib.Slepian.shellCount L := Nat.lt_of_not_ge hc
  have hle : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L *
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L ≤
      SphereLib.Slepian.shellCount L +
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1 := by
    have h := Nat.mul_div_le (SphereLib.Slepian.shellCount L +
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1)
      (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L)
    rw [mul_comm] at h
    exact h
  have hexp : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L + 1) *
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L =
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L *
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
    ring
  have hstep : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L + 1) *
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L ≤
      SphereLib.Slepian.shellCount L +
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1 := by
    rw [hexp]
    omega
  have hq : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L + 1 ≤
      (SphereLib.Slepian.shellCount L +
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1) /
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
    (Nat.le_div_iff_mul_le hM).mpr hstep
  have hq' : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L + 1 ≤
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L := hq
  omega





theorem ex_term_pos (L a j : ℕ)
    (h : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j ≠ 0) :
    0 < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j ∧
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j < 1 := by
  have hmono := ex_stH_mono L a j
  have hm := ex_stH_mem L a j
  have hm' := ex_stH_mem L (a + 1) j
  constructor
  · by_contra hc
    have hle0 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j ≤ 0 := not_lt.mp hc
    have h1 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j = 0 := by linarith
    have h2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j = 0 := by linarith
    exact h (by linarith)
  · by_contra hc
    have hge0 : (1 : ℝ) ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j := not_lt.mp hc
    have h1 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j = 1 := by linarith
    have h2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j = 1 := by linarith
    exact h (by linarith)

theorem ex_support_le (L a j : ℕ) (hj : j < SphereLib.Slepian.shellCount L)
    (h : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j ≠ 0) :
    a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L -
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤ j ∧
      j ≤ (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := by
  have hpos := ex_term_pos L a j h
  have hb : (0 : ℝ) < 2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) := by
    have := ex_stB_ge_one L
    positivity
  have hb1 : (0 : ℝ) < (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) := by
    have := ex_stB_ge_one L
    positivity
  constructor
  · by_cases ha : a = 0
    · subst ha
      omega
    · by_cases hqa : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a
      · simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH, if_neg ha, if_pos hqa] at hpos
        exact absurd hpos.1 (by norm_num)
      · simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH, if_neg ha, if_neg hqa] at hpos
        have hmin : (0 : ℝ) <
            min 1 (((j : ℝ) - ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
              (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) := by
          by_contra hc
          have hle : min 1 (((j : ℝ) - ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
              (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) ≤ 0 := not_lt.mp hc
          have hmax : max 0
              (min 1 (((j : ℝ) - ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
                (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
                (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L))) = 0 :=
            max_eq_left hle
          linarith
        have hx : (0 : ℝ) <
            (((j : ℝ) - ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
              (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) :=
          lt_of_lt_of_le hmin (min_le_right _ _)
        have hnum : (0 : ℝ) <
            ((j : ℝ) - ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) := by
          have h2 := mul_pos hx hb
          rw [div_mul_cancel₀ _ (ne_of_gt hb)] at h2
          exact h2
        by_cases hbm : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤
            a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
        · have hcast : ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L -
              SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ) : ℝ) =
              ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) : ℝ) -
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) :=
            Nat.cast_sub hbm
          have hlt : ((a * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L -
              SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ) : ℝ) < (j : ℝ) := by
            rw [hcast]
            linarith
          exact Nat.cast_lt.mp hlt |>.le
        · omega
  · by_cases hqa' : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L ≤ a + 1
    · have hq := ex_J_le_qM L
      have hqmul : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L *
          SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L ≤
          (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
        Nat.mul_le_mul_right _ hqa'
      omega
    · by_cases ha' : a + 1 = 0
      · omega
      · simp only [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH, if_neg ha',
          if_neg hqa'] at hpos
        have hx' : (((j : ℝ) - (((a + 1) *
            SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
            (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
            (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) < 1 := by
          by_contra hc
          have hge : (1 : ℝ) ≤ (((j : ℝ) - (((a + 1) *
              SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
              (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) := not_lt.mp hc
          have hmin : min 1 (((j : ℝ) - (((a + 1) *
              SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
              (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L)) = 1 :=
            min_eq_left hge
          have hmax : max 0
              (min 1 (((j : ℝ) - (((a + 1) *
                SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
                (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) /
                (2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L))) = 1 := by
            rw [hmin]
            norm_num
          linarith
        have hnum' : ((j : ℝ) - (((a + 1) *
            SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) -
            (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) <
            2 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) :=
          (div_lt_one hb).mp hx'
        have hlt : (j : ℝ) <
            (((a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
              SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ) : ℝ) := by
          rw [Nat.cast_add]
          linarith
        exact Nat.cast_lt.mp hlt |>.le




theorem ex_psd_diagonal_ofReal {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _
      (Matrix.diagonal fun i => ((g i : ℝ) : ℂ)) := by
  letI := RCLike.toPartialOrder (K := ℂ)
  letI := RCLike.toStarOrderedRing (K := ℂ)
  refine Matrix.PosSemidef.diagonal ?_
  exact fun i => RCLike.ofReal_nonneg.mpr (hg i)


theorem ex_one_sub_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    (1 : Matrix ι ι ℂ) - Matrix.diagonal d
      = Matrix.diagonal (fun i => (1 : ℂ) - d i) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]


theorem ex_diagonal_sub_mul {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) :
    Matrix.diagonal (fun i => ((g i : ℝ) : ℂ)) -
        Matrix.diagonal (fun i => ((g i : ℝ) : ℂ)) * Matrix.diagonal (fun i => ((g i : ℝ) : ℂ))
      = Matrix.diagonal (fun i => (((g i : ℝ) : ℂ) - ((g i : ℝ) : ℂ) * ((g i : ℝ) : ℂ))) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]


theorem ex_stMom_le_first {Ω : Set (ℝ × ℝ)} {L n : ℕ} {f : ℕ → ℝ}
    (hΩ : MeasurableSet Ω) (hn : 1 ≤ n) (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n f ∧
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n f ≤
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L 1 f := by
  letI := RCLike.toPartialOrder (K := ℂ)
  letI := RCLike.toIsOrderedAddMonoid (K := ℂ)
  set F : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ :=
    SphereLib.Slepian.degreeMultiplier L f with hFdef
  set G : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ :=
    SphereLib.Slepian.regionGram Ω L with hGdef
  set Gc : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ :=
    SphereLib.Slepian.regionGram Ωᶜ L with hGcdef
  have hFstar : star F = F := by
    rw [hFdef]
    exact SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.sc_star_dmul L f
  have hGpsd : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _ G := by
    rw [hGdef]
    exact SphereLib.Internal.Region.MaskedTraceMomentBound.mt_psd_gram Ω L hΩ
  have hGcpsd : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _ Gc := by
    rw [hGcdef]
    exact SphereLib.Internal.Region.MaskedTraceMomentBound.mt_psd_gram Ωᶜ L (MeasurableSet.compl hΩ)
  have hsum : G + Gc = 1 := by
    rw [hGdef, hGcdef]
    exact SphereLib.Internal.CapMoments.RegionGramProperties.gram_add_compl Ω L hΩ
  have hG1 : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _
      (1 - G) := by
    have heq : (1 : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ) - G
        = Gc := sub_eq_iff_eq_add.mpr (hsum.symm.trans (add_comm G Gc))
    rw [heq]
    exact hGcpsd
  have hFpsd : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _ F := by
    rw [hFdef, SphereLib.Slepian.degreeMultiplier]
    exact ex_psd_diagonal_ofReal (fun a : SphereLib.Slepian.HarmonicIndex L => f (a.1 : ℕ))
      (fun a => (hf (a.1 : ℕ)).1)
  have hF1psd : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _
      (1 - F) := by
    have h1 : (1 : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ) - F
        = Matrix.diagonal (fun a : SphereLib.Slepian.HarmonicIndex L =>
          (1 : ℂ) - ((f (a.1 : ℕ) : ℝ) : ℂ)) := by
      rw [hFdef, SphereLib.Slepian.degreeMultiplier]
      exact ex_one_sub_diagonal _
    rw [h1]
    have h2 : (fun a : SphereLib.Slepian.HarmonicIndex L => (((1 - f (a.1 : ℕ) : ℝ) : ℝ) : ℂ))
        = (fun a : SphereLib.Slepian.HarmonicIndex L => (1 : ℂ) - ((f (a.1 : ℕ) : ℝ) : ℂ)) := by
      funext a
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [← h2]
    exact ex_psd_diagonal_ofReal (fun a : SphereLib.Slepian.HarmonicIndex L => 1 - f (a.1 : ℕ))
      (fun a => by have := (hf (a.1 : ℕ)).2; linarith)
  have hFsub : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _
      (F - F * F) := by
    have h1 : F - F * F
        = Matrix.diagonal (fun a : SphereLib.Slepian.HarmonicIndex L =>
          (((f (a.1 : ℕ) : ℝ) : ℂ) - ((f (a.1 : ℕ) : ℝ) : ℂ) * ((f (a.1 : ℕ) : ℝ) : ℂ))) := by
      rw [hFdef, SphereLib.Slepian.degreeMultiplier]
      exact ex_diagonal_sub_mul _
    rw [h1]
    have h2 : (fun a : SphereLib.Slepian.HarmonicIndex L =>
          (((f (a.1 : ℕ) * (1 - f (a.1 : ℕ)) : ℝ) : ℝ) : ℂ))
        = (fun a : SphereLib.Slepian.HarmonicIndex L =>
          (((f (a.1 : ℕ) : ℝ) : ℂ) - ((f (a.1 : ℕ) : ℝ) : ℂ) * ((f (a.1 : ℕ) : ℝ) : ℂ))) := by
      funext a
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [← h2]
    exact ex_psd_diagonal_ofReal
      (fun a : SphereLib.Slepian.HarmonicIndex L => f (a.1 : ℕ) * (1 - f (a.1 : ℕ)))
      (fun a => mul_nonneg (hf (a.1 : ℕ)).1 (by have := (hf (a.1 : ℕ)).2; linarith))
  have hApsd : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _
      (F * Gc * F) := by
    have h1 : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _
        (F * Gc * star F) := hGcpsd.mul_mul_conjTranspose_same F
    rw [hFstar] at h1
    exact h1
  have hA1psd : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _
      (1 - F * Gc * F) := by
    have hkey : (1 : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ)
        - F * Gc * F = (1 - F) + (F - F * F) + F * G * F := by
      have hGcE : Gc = 1 - G :=
        (sub_eq_iff_eq_add.mpr (hsum.symm.trans (add_comm G Gc))).symm
      rw [hGcE]
      noncomm_ring
    rw [hkey]
    refine (hF1psd.add hFsub).add ?_
    have h1 : @Matrix.PosSemidef (SphereLib.Slepian.HarmonicIndex L) ℂ _ RCLike.toPartialOrder _
        (F * G * star F) := hGpsd.mul_mul_conjTranspose_same F
    rw [hFstar] at h1
    exact h1
  have hmain : 0 ≤ ((F * Gc * F * G) ^ n).trace.re ∧
      ((F * Gc * F * G) ^ n).trace.re ≤ (F * Gc * F * G).trace.re :=
    ex_moment_le_first (F * Gc * F) G n hn hApsd hA1psd hGpsd hG1
  have hst (m : ℕ) : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L m f
      = ((F * Gc * F * G) ^ m).trace.re := by
    rw [hFdef, hGdef, hGcdef]
    rfl
  rw [hst n, hst 1]
  refine ⟨hmain.1, ?_⟩
  have hpow1 : ((F * Gc * F * G) ^ 1).trace.re = (F * Gc * F * G).trace.re := by rw [pow_one]
  rw [hpow1]
  exact hmain.2


noncomputable def exS (L a : ℕ) : Finset ℕ :=
  (Finset.range (SphereLib.Slepian.shellCount L)).filter
    (fun j => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j ≠ 0)

noncomputable def exT (L a : ℕ) : ℕ → ℝ :=
  fun j => SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j

noncomputable def exEX (L : ℕ) : Finset ℕ :=
  (Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).filter
    (fun a => ¬ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a)


theorem ex_T_mem (L a j : ℕ) : 0 ≤ exT L a j ∧ exT L a j ≤ 1 := by
  have hmono := ex_stH_mono L a j
  have hm := ex_stH_mem L a j
  have hm' := ex_stH_mem L (a + 1) j
  unfold exT
  constructor <;> linarith


theorem ex_stRamp_eq (L a l : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a l
      = ∑ j ∈ exS L a, exT L a j * SphereLib.Slepian.shellWeight L j l := by
  unfold SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro j hj hjn
  simp only [exS, Finset.mem_filter, Finset.mem_range] at hjn
  simp only [exT]
  push_neg at hjn
  have hjr : j < SphereLib.Slepian.shellCount L := Finset.mem_range.mp hj
  rw [hjn hjr, zero_mul]


theorem ex_stRamp_eq_fun (L a : ℕ) :
    (fun l : ℕ => ∑ j ∈ exS L a, exT L a j * SphereLib.Slepian.shellWeight L j l)
      = SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a := by
  funext l
  exact (ex_stRamp_eq L a l).symm


theorem ex_stMom_one_le (C : ℝ) {Ω : Set (ℝ × ℝ)} {P : ℝ} {L a : ℕ}
    (hC : ∀ (Ω' : Set (ℝ × ℝ)) (P' : ℝ) (L' : ℕ) (S : Finset ℕ) (t : ℕ → ℝ),
      MeasurableSet Ω' → 0 ≤ P' → SphereLib.Slepian.crossingBound Ω' P' →
      (∀ j ∈ S, 0 ≤ t j ∧ t j ≤ 1) →
      (SphereLib.Slepian.degreeMultiplier L'
          (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L' j l) *
        SphereLib.Slepian.regionGram Ω'ᶜ L' *
        SphereLib.Slepian.degreeMultiplier L'
          (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L' j l) *
        SphereLib.Slepian.regionGram Ω' L').trace.re ≤
        C * P' * ((L' : ℝ) + 1) * S.card)
    (hΩ : MeasurableSet Ω) (hP : 0 ≤ P) (hcb : SphereLib.Slepian.crossingBound Ω P) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L 1
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a) ≤
      C * P * ((L : ℝ) + 1) * (exS L a).card := by
  have hT : ∀ j ∈ exS L a, 0 ≤ exT L a j ∧ exT L a j ≤ 1 := fun j _ => ex_T_mem L a j
  have hbound := hC Ω P L (exS L a) (exT L a) hΩ hP hcb hT
  rw [ex_stRamp_eq_fun L a] at hbound
  have h1 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L 1
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)
      = (SphereLib.Slepian.degreeMultiplier L
            (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a) *
          SphereLib.Slepian.regionGram Ωᶜ L *
          SphereLib.Slepian.degreeMultiplier L
            (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a) *
          SphereLib.Slepian.regionGram Ω L).trace.re := by
    unfold SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom
    rw [pow_one]
  rw [h1]
  exact hbound


theorem ex_card_S (L a : ℕ) :
    (exS L a).card ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
      2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1 := by
  set M : ℕ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
  set b : ℕ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
  have hsub : exS L a ⊆ Finset.Icc (a * M - b) ((a + 1) * M + b) := by
    intro j hj
    simp only [Finset.mem_Icc]
    have h1 : j < SphereLib.Slepian.shellCount L ∧
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L a j -
          SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stH L (a + 1) j) ≠ 0 := by
      simpa only [exS, Finset.mem_filter, Finset.mem_range] using hj
    have h2 := ex_support_le L a j h1.1 h1.2
    exact ⟨h2.1, h2.2⟩
  have hcard : (exS L a).card ≤ ((a + 1) * M + b + 1) - (a * M - b) := by
    have h2 := Finset.card_le_card hsub
    rwa [Nat.card_Icc] at h2
  have hMeq : M = SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := rfl
  have hbeq : b = SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := rfl
  have hdist : (a + 1) * M = a * M + M := by ring
  by_cases h : b ≤ a * M <;> omega


theorem ex_key1 (L a : ℕ) (ha : a < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L) :
    (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L ≤
      SphereLib.Slepian.shellCount L + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1 := by
  have hstep1 : (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L ≤
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L *
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L :=
    Nat.mul_le_mul_right _ (by omega)
  have hstep2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L *
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L ≤
      SphereLib.Slepian.shellCount L + SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1 := by
    have h := Nat.mul_div_le (SphereLib.Slepian.shellCount L +
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L - 1)
      (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L)
    rw [mul_comm] at h
    exact h
  exact le_trans hstep1 hstep2


theorem ex_key2 (L a : ℕ) (hns : ¬ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a)
    (h5 : 5 ≤ a) :
    SphereLib.Slepian.shellCount L ≤
      (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 2 := by
  set J : ℕ := SphereLib.Slepian.shellCount L
  set M : ℕ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
  set b : ℕ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
  have hgt : ((L : ℝ) + 1) / 4 < (2 : ℝ) ^ ((a + 1) * M + b) := by
    have h : ¬ (5 ≤ a ∧ (2 : ℝ) ^ ((a + 1) * M + b) ≤ ((L : ℝ) + 1) / 4) := by
      simpa [SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet] using hns
    exact lt_of_not_ge (fun hc => h ⟨h5, hc⟩)
  by_cases hJ : J ≤ 2
  · omega
  · push_neg at hJ
    have hgtN : ((L : ℝ) + 1) / 4 < (2 : ℝ) ^ (((a + 1) * M + b : ℕ) : ℝ) := by
      exact_mod_cast hgt
    rw [Real.rpow_natCast] at hgtN
    have hlog : (2 : ℝ) ^ ((J - 1 : ℕ)) ≤ ((L : ℝ) + 1) := by
      have h1 : 2 ^ Nat.log 2 (L + 1) ≤ L + 1 :=
        Nat.pow_log_le_self 2 (by omega : L + 1 ≠ 0)
      have h2 : J - 1 = Nat.log 2 (L + 1) := by
        show SphereLib.Slepian.shellCount L - 1 = _
        unfold SphereLib.Slepian.shellCount
        omega
      rw [h2]
      have h3 : ((2 ^ Nat.log 2 (L + 1) : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_pow] at h3
      simpa using h3
    have hpow2 : (2 : ℝ) ^ ((J - 3 : ℕ)) = (2 : ℝ) ^ ((J - 1 : ℕ)) / 4 := by
      have h1 : J - 1 = (J - 3) + 2 := by omega
      rw [h1, pow_add]
      norm_num
    have hcmp : (2 : ℝ) ^ ((J - 3 : ℕ)) < (2 : ℝ) ^ ((a + 1) * M + b) := by
      rw [hpow2]
      have h1 : (2 : ℝ) ^ ((J - 1 : ℕ)) / 4 ≤ ((L : ℝ) + 1) / 4 :=
        div_le_div_of_nonneg_right hlog (by norm_num)
      exact lt_of_le_of_lt h1 hgtN
    have hnat : J - 3 < (a + 1) * M + b :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hcmp
    omega


theorem ex_stM_ge_one (L : ℕ) :
    1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  have h1 := ex_stB_ge_one L
  show 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ^ 2
  rw [pow_two]
  simpa using Nat.mul_le_mul h1 h1


theorem ex_card_T (L : ℕ) :
    ((exEX L).filter (fun a => 5 ≤ a)).card ≤
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 2 := by
  set T : Finset ℕ := (exEX L).filter (fun a => 5 ≤ a) with hTdef
  by_cases hne : T.Nonempty
  · have h0mem : T.min' hne ∈ T := Finset.min'_mem T hne
    have h0le : ∀ a ∈ T, T.min' hne ≤ a := fun a ha => Finset.min'_le T a ha
    have hsub : T ⊆ Finset.Icc (T.min' hne)
        (T.min' hne + (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
          SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1)) := by
      intro a ha
      simp only [Finset.mem_Icc]
      have haEX : a ∈ exEX L := (Finset.mem_filter.mp ha).1
      have ha5 : 5 ≤ a := (Finset.mem_filter.mp ha).2
      have h0EX : T.min' hne ∈ exEX L := (Finset.mem_filter.mp h0mem).1
      have h05 : 5 ≤ T.min' hne := (Finset.mem_filter.mp h0mem).2
      have har : a < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L :=
        Finset.mem_range.mp (Finset.mem_filter.mp haEX).1
      have h0r : T.min' hne < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L :=
        Finset.mem_range.mp (Finset.mem_filter.mp h0EX).1
      have hk1a := ex_key1 L a har
      have hk2a := ex_key2 L a (Finset.mem_filter.mp haEX).2 ha5
      have hk20 := ex_key2 L (T.min' hne) (Finset.mem_filter.mp h0EX).2 h05
      refine ⟨h0le a ha, ?_⟩
      have h0 : T.min' hne ≤ a := h0le a ha
      have hM1 : 1 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := ex_stM_ge_one L
      have hdist : (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
          = (T.min' hne + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
              (a - T.min' hne) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
        have ha : T.min' hne + 1 + (a - T.min' hne) = a + 1 := by omega
        calc (a + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
            = (T.min' hne + 1 + (a - T.min' hne)) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by rw [ha]
          _ = (T.min' hne + 1) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
                + (a - T.min' hne) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
              rw [Nat.add_mul]
      have hsmall : (a - T.min' hne) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L ≤
          SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
            SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1 := by omega
      have hdiff : a - T.min' hne ≤
          (a - T.min' hne) * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
        have h := Nat.mul_le_mul_left (a - T.min' hne) hM1
        simpa using h
      omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  · have hemp : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp]
    simp


theorem ex_card_EX (L : ℕ) :
    (exEX L).card ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 7 := by
  have hR : ((exEX L).filter (fun a => a < 5)).card ≤ 5 := by
    have h : (exEX L).filter (fun a => a < 5) ⊆ Finset.range 5 := by
      intro a ha
      simp only [Finset.mem_filter, exEX, Finset.mem_range] at ha
      simp only [Finset.mem_range]
      omega
    have h2 := Finset.card_le_card h
    rwa [Finset.card_range] at h2
  have hT := ex_card_T L
  have hle : (exEX L).card ≤ ((exEX L).filter (fun a => a < 5)).card +
      ((exEX L).filter (fun a => 5 ≤ a)).card := by
    have h1 : (exEX L).filter (fun a => a < 5) ∪ (exEX L).filter (fun a => 5 ≤ a) = exEX L := by
      refine Finset.ext (fun a => ?_)
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        cases h with
        | inl h => exact h.1
        | inr h => exact h.1
      · intro h
        have hcmp : a < 5 ∨ 5 ≤ a := by omega
        cases hcmp with
        | inl hlt => exact Or.inl ⟨h, hlt⟩
        | inr hge => exact Or.inr ⟨h, hge⟩
    calc (exEX L).card
        = ((exEX L).filter (fun a => a < 5) ∪ (exEX L).filter (fun a => 5 ≤ a)).card := by rw [h1]
      _ ≤ ((exEX L).filter (fun a => a < 5)).card +
            ((exEX L).filter (fun a => 5 ≤ a)).card := Finset.card_union_le _ _
  omega


noncomputable def exK : ℝ := 8 * (16:ℝ) ^ 8 * ((Real.log 2)⁻¹) ^ 8 + 8


theorem ex_log_le_rpow (x : ℝ) (hx : 0 ≤ x) : Real.log x ≤ 16 * x ^ ((1:ℝ)/16) := by
  have h := Real.log_le_rpow_div hx (by norm_num : (0:ℝ) < 1/16)
  have h2 : x ^ ((1:ℝ)/16) / (1/16 : ℝ) = 16 * x ^ ((1:ℝ)/16) := by field_simp
  rw [h2] at h
  exact h


theorem ex_pow4 (t : ℝ) (ht : 0 ≤ t) : (t + 1) ^ (4:ℕ) ≤ 8 * (t ^ (4:ℕ) + 1) := by
  have e1 : (t + 1) ^ (2:ℕ) = t ^ (2:ℕ) + 2 * t + 1 := by ring
  have e3 : (t + 1) ^ (2:ℕ) ≤ 2 * (t ^ (2:ℕ) + 1) := by
    rw [e1]
    nlinarith [sq_nonneg (t - 1)]
  have e5 : ((t + 1) ^ (2:ℕ)) ^ (2:ℕ) ≤ (2 * (t ^ (2:ℕ) + 1)) ^ (2:ℕ) :=
    pow_le_pow_left₀ (sq_nonneg _) e3 2
  have e8 : 2 * t ^ (2:ℕ) ≤ t ^ (4:ℕ) + 1 := by nlinarith [sq_nonneg (t ^ (2:ℕ) - 1)]
  have e9 : t ^ (4:ℕ) + 2 * t ^ (2:ℕ) + 1 ≤ 2 * (t ^ (4:ℕ) + 1) := by
    nlinarith [sq_nonneg (t ^ (2:ℕ) - 1)]
  have e7 : (t ^ (2:ℕ) + 1) ^ (2:ℕ) = t ^ (4:ℕ) + 2 * t ^ (2:ℕ) + 1 := by ring
  calc (t + 1) ^ (4:ℕ) = ((t + 1) ^ (2:ℕ)) ^ (2:ℕ) := by rw [← pow_mul]
    _ ≤ (2 * (t ^ (2:ℕ) + 1)) ^ (2:ℕ) := e5
    _ = 4 * (t ^ (2:ℕ) + 1) ^ (2:ℕ) := by ring
    _ = 4 * (t ^ (4:ℕ) + 2 * t ^ (2:ℕ) + 1) := by rw [e7]
    _ ≤ 4 * (2 * (t ^ (4:ℕ) + 1)) := by gcongr
    _ = 8 * (t ^ (4:ℕ) + 1) := by ring


theorem ex_log_log_pow (x : ℝ) (hx : 1 ≤ Real.log x) :
    (Real.log (Real.log x)) ^ (8:ℕ) ≤ (16:ℝ) ^ (8:ℕ) * (Real.log x) ^ ((1:ℝ)/2) := by
  have hy : 0 ≤ Real.log x := by linarith
  have h1 : Real.log (Real.log x) ≤ 16 * (Real.log x) ^ ((1:ℝ)/16) :=
    ex_log_le_rpow (Real.log x) hy
  have h1' : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hx
  have h2 : (Real.log (Real.log x)) ^ (8:ℕ) ≤ (16 * (Real.log x) ^ ((1:ℝ)/16)) ^ (8:ℕ) :=
    pow_le_pow_left₀ h1' h1 8
  have h3 : (16 * (Real.log x) ^ ((1:ℝ)/16)) ^ (8:ℕ)
      = (16:ℝ) ^ (8:ℕ) * ((Real.log x) ^ ((1:ℝ)/16)) ^ (8:ℕ) := mul_pow 16 _ 8
  have h4 : ((Real.log x) ^ ((1:ℝ)/16)) ^ (8:ℕ) = (Real.log x) ^ ((1:ℝ)/2) := by
    rw [← Real.rpow_natCast]
    have h4a : (Real.log x) ^ (((1:ℝ)/16) * ((8:ℕ):ℝ))
        = ((Real.log x) ^ ((1:ℝ)/16)) ^ (((8:ℕ):ℝ)) :=
      Real.rpow_mul hy ((1:ℝ)/16) (((8:ℕ):ℝ))
    rw [← h4a]
    congr 1
    norm_num
  calc (Real.log (Real.log x)) ^ (8:ℕ) ≤ (16 * (Real.log x) ^ ((1:ℝ)/16)) ^ (8:ℕ) := h2
    _ = (16:ℝ) ^ (8:ℕ) * ((Real.log x) ^ ((1:ℝ)/16)) ^ (8:ℕ) := h3
    _ = (16:ℝ) ^ (8:ℕ) * (Real.log x) ^ ((1:ℝ)/2) := by rw [h4]


noncomputable def exY (L : ℕ) : ℝ := Real.logb 2 (Real.log (L:ℝ))


theorem ex_stB_bound (L : ℕ) :
    (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) ≤
      (Real.logb 2 (Real.log (L:ℝ))) ^ 2 + 1 := by
  have hy : 0 ≤ (Real.logb 2 (Real.log (L:ℝ))) ^ 2 := sq_nonneg _
  have h1 : (⌈((Real.logb 2 (Real.log (L:ℝ))) ^ 2 : ℝ)⌉₊ : ℝ)
      < (Real.logb 2 (Real.log (L:ℝ))) ^ 2 + 1 := Nat.ceil_lt_add_one hy
  have h2 : (1:ℝ) ≤ (Real.logb 2 (Real.log (L:ℝ))) ^ 2 + 1 := by
    nlinarith [sq_nonneg (Real.logb 2 (Real.log (L:ℝ)))]
  have hkey : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ)
      = max 1 ⌈((Real.logb 2 (Real.log (L:ℝ))) ^ 2 : ℝ)⌉₊ := rfl
  rw [hkey, Nat.cast_max, Nat.cast_one]
  exact max_le h2 (le_of_lt h1)


theorem ex_stM_sq_le (L : ℕ) :
    ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) ≤
      8 * ((exY L) ^ (8:ℕ) + 1) := by
  have hb := ex_stB_bound L
  have hM : ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℕ) : ℝ)
      = ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℕ) : ℝ) ^ (2:ℕ) := by
    show ((((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) ^ 2 : ℕ)) : ℝ) = _
    rw [Nat.cast_pow]
  have hB0 : (0:ℝ) ≤ (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) :=
    Nat.cast_nonneg _
  have h4 : ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)) ^ (4:ℕ) ≤
      (exY L ^ 2 + 1) ^ (4:ℕ) := pow_le_pow_left₀ hB0 hb 4
  have hp := ex_pow4 (exY L ^ 2) (sq_nonneg _)
  have hyy : (exY L ^ 2) ^ (4:ℕ) = exY L ^ (8:ℕ) := by
    rw [(pow_mul (exY L) 2 4).symm]
  calc ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))
      = (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) ^ (2:ℕ)) ^ (2:ℕ)) := by rw [hM]
    _ = ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)) ^ (4:ℕ) := by rw [← pow_mul]
    _ ≤ (exY L ^ 2 + 1) ^ (4:ℕ) := h4
    _ ≤ 8 * ((exY L ^ 2) ^ (4:ℕ) + 1) := hp
    _ = 8 * (exY L ^ (8:ℕ) + 1) := by rw [hyy]


theorem ex_logb_pow (L : ℕ) :
    exY L ^ (8:ℕ) = (Real.log (Real.log (L:ℝ))) ^ (8:ℕ) / (Real.log 2) ^ (8:ℕ) := by
  have h : exY L = Real.log (Real.log (L:ℝ)) / Real.log 2 := (Real.log_div_log (b := 2)).symm
  rw [h, div_pow]


theorem ex_M2_div_log_bound (L : ℕ) (hL : 3 ≤ L) :
    ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) / Real.log (L : ℝ) ≤
      exK / (Real.log (L : ℝ)) ^ ((1:ℝ)/2) := by
  have h3le : (1:ℝ) ≤ Real.log 3 :=
    le_of_lt (lt_trans (by norm_num : (1:ℝ) < 1.0986122885) Real.log_three_gt_d9)
  have hmono : Real.log 3 ≤ Real.log (L:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hL)
  have hlog1 : (1:ℝ) ≤ Real.log (L:ℝ) := le_trans h3le hmono
  have hlogpos : 0 < Real.log (L:ℝ) := by linarith
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 := ex_log_log_pow (L:ℝ) hlog1
  have hy8 : exY L ^ (8:ℕ) ≤ ((16:ℝ) ^ (8:ℕ) * (Real.log (L:ℝ)) ^ ((1:ℝ)/2)) / (Real.log 2) ^ (8:ℕ) := by
    rw [ex_logb_pow]
    exact div_le_div_of_nonneg_right h8 (pow_nonneg (le_of_lt h2pos) 8)
  have hM3 : ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) ≤
      exK * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) := by
    have hM := ex_stM_sq_le L
    have ha : 8 * ((exY L) ^ (8:ℕ) + 1) = 8 * (exY L) ^ (8:ℕ) + 8 := by ring
    have hb : 8 * (exY L) ^ (8:ℕ) + 8 ≤
        8 * (((16:ℝ) ^ (8:ℕ) * (Real.log (L:ℝ)) ^ ((1:ℝ)/2)) / (Real.log 2) ^ (8:ℕ)) + 8 := by
      linarith [hy8]
    have hc : (1:ℝ) ≤ (Real.log (L:ℝ)) ^ ((1:ℝ)/2) := Real.one_le_rpow hlog1 (by norm_num)
    have hd : (8:ℝ) ≤ 8 * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) := by linarith [hc]
    have he : 8 * (((16:ℝ) ^ (8:ℕ) * (Real.log (L:ℝ)) ^ ((1:ℝ)/2)) / (Real.log 2) ^ (8:ℕ)) + 8 ≤
        8 * (((16:ℝ) ^ (8:ℕ) * (Real.log (L:ℝ)) ^ ((1:ℝ)/2)) / (Real.log 2) ^ (8:ℕ)) +
          8 * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) := by linarith [hd]
    have hf : 8 * (((16:ℝ) ^ (8:ℕ) * (Real.log (L:ℝ)) ^ ((1:ℝ)/2)) / (Real.log 2) ^ (8:ℕ)) +
          8 * (Real.log (L:ℝ)) ^ ((1:ℝ)/2)
        = (8 * (16:ℝ) ^ (8:ℕ) / (Real.log 2) ^ (8:ℕ) + 8) * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) := by
      field_simp
    have hg : 8 * (16:ℝ) ^ (8:ℕ) / (Real.log 2) ^ (8:ℕ) + 8 = exK := by
      unfold exK
      rw [div_eq_mul_inv, inv_pow]
    calc ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) ≤
          8 * ((exY L) ^ (8:ℕ) + 1) := hM
      _ = 8 * (exY L) ^ (8:ℕ) + 8 := ha
      _ ≤ 8 * (((16:ℝ) ^ (8:ℕ) * (Real.log (L:ℝ)) ^ ((1:ℝ)/2)) / (Real.log 2) ^ (8:ℕ)) + 8 := hb
      _ ≤ 8 * (((16:ℝ) ^ (8:ℕ) * (Real.log (L:ℝ)) ^ ((1:ℝ)/2)) / (Real.log 2) ^ (8:ℕ)) +
            8 * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) := he
      _ = (8 * (16:ℝ) ^ (8:ℕ) / (Real.log 2) ^ (8:ℕ) + 8) * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) := hf
      _ = exK * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) := by rw [hg]
  have hhalf : (Real.log (L:ℝ)) ^ ((1:ℝ)/2) / Real.log (L:ℝ) = (Real.log (L:ℝ)) ^ (-(1/2:ℝ)) := by
    have h1 : (Real.log (L:ℝ)) ^ ((1:ℝ)/2) / Real.log (L:ℝ)
        = (Real.log (L:ℝ)) ^ ((1:ℝ)/2) * ((Real.log (L:ℝ)) ^ (-(1:ℝ))) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    have h2 : (Real.log (L:ℝ)) ^ ((1:ℝ)/2) * ((Real.log (L:ℝ)) ^ (-(1:ℝ)))
        = (Real.log (L:ℝ)) ^ (((1:ℝ)/2) + (-(1:ℝ))) := (Real.rpow_add hlogpos _ _).symm
    rw [h1, h2]
    congr 1
    norm_num
  have hdiv : ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) / Real.log (L:ℝ)
      ≤ exK * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) / Real.log (L:ℝ) :=
    div_le_div_of_nonneg_right hM3 (le_of_lt hlogpos)
  have hfinal : exK * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) / Real.log (L:ℝ)
      = exK / (Real.log (L:ℝ)) ^ ((1:ℝ)/2) := by
    have hA : exK * (Real.log (L:ℝ)) ^ ((1:ℝ)/2) / Real.log (L:ℝ)
        = exK * ((Real.log (L:ℝ)) ^ ((1:ℝ)/2) / Real.log (L:ℝ)) :=
      mul_div_assoc exK ((Real.log (L:ℝ)) ^ ((1:ℝ)/2)) (Real.log (L:ℝ))
    have hB : exK / (Real.log (L:ℝ)) ^ ((1:ℝ)/2)
        = exK * ((Real.log (L:ℝ)) ^ ((1:ℝ)/2))⁻¹ :=
      div_eq_mul_inv exK ((Real.log (L:ℝ)) ^ ((1:ℝ)/2))
    rw [hA, hhalf, hB, ← Real.rpow_neg (le_of_lt hlogpos) ((1:ℝ)/2)]
  exact le_trans hdiv (le_of_eq hfinal)


theorem ex_log_nat_nonneg (L : ℕ) : 0 ≤ Real.log (L:ℝ) := by
  by_cases h : 1 ≤ L
  · exact Real.log_nonneg (by exact_mod_cast h)
  · have : L = 0 := by omega
    rw [this, Nat.cast_zero, Real.log_zero]


theorem ex_log_nat_tendsto :
    Filter.Tendsto (fun L : ℕ => Real.log (L:ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop)


theorem ex_M2_tendsto :
    Filter.Tendsto (fun L : ℕ =>
      ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) / Real.log (L:ℝ))
      Filter.atTop (nhds 0) := by
  have hcore : Filter.Tendsto (fun L : ℕ => (Real.log (L:ℝ)) ^ (-(1/2:ℝ)))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < (1/2:ℝ))).comp ex_log_nat_tendsto
  have hup : Filter.Tendsto (fun L : ℕ => exK / (Real.log (L:ℝ)) ^ ((1:ℝ)/2))
      Filter.atTop (nhds 0) := by
    have h2 : (fun L : ℕ => exK / (Real.log (L:ℝ)) ^ ((1:ℝ)/2))
        = fun L : ℕ => exK * (Real.log (L:ℝ)) ^ (-(1/2:ℝ)) := by
      funext L
      have hA : exK / (Real.log (L:ℝ)) ^ ((1:ℝ)/2)
          = exK * ((Real.log (L:ℝ)) ^ ((1:ℝ)/2))⁻¹ :=
        div_eq_mul_inv exK ((Real.log (L:ℝ)) ^ ((1:ℝ)/2))
      rw [hA, ← Real.rpow_neg (ex_log_nat_nonneg L) ((1:ℝ)/2)]
    rw [h2]
    have h3 : Filter.Tendsto (fun L : ℕ => exK * (Real.log (L:ℝ)) ^ (-(1/2:ℝ)))
        Filter.atTop (nhds (exK * 0)) :=
      Filter.Tendsto.mul tendsto_const_nhds hcore
    rw [mul_zero] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Filter.Eventually.of_forall (fun L =>
      div_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (ex_log_nat_nonneg L))
  · refine Filter.eventually_atTop.2 ⟨(3:ℕ), fun L hL => ?_⟩
    exact ex_M2_div_log_bound L hL


theorem ex_main_bd_tendsto :
    Filter.Tendsto (fun L : ℕ =>
      (((L:ℝ) + 1) * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) /
        ((L:ℝ) * Real.log (L:ℝ))) Filter.atTop (nhds 0) := by
  have hup : Filter.Tendsto (fun L : ℕ => (2:ℝ) *
      (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) / Real.log (L:ℝ)))
      Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto (fun L : ℕ => (2:ℝ) *
        (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) / Real.log (L:ℝ)))
        Filter.atTop (nhds (2 * 0)) :=
      Filter.Tendsto.mul tendsto_const_nhds ex_M2_tendsto
    rw [mul_zero] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Filter.Eventually.of_forall (fun L => by
      have h1 : 0 ≤ ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) :=
        pow_nonneg (Nat.cast_nonneg _) 2
      have h2 : 0 ≤ Real.log (L:ℝ) := ex_log_nat_nonneg L
      have h3 : (0:ℝ) ≤ (L:ℝ) * Real.log (L:ℝ) := mul_nonneg (Nat.cast_nonneg _) h2
      exact div_nonneg (mul_nonneg (by positivity) h1) h3)
  · refine Filter.eventually_atTop.2 ⟨(2:ℕ), fun L hL => ?_⟩
    have h2L : (2:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
    have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogpos : 0 < Real.log (L:ℝ) :=
      lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) h2L)
    have hL1 : (1:ℝ) ≤ (L:ℝ) := by linarith
    have hM2 : 0 ≤ ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) :=
      pow_nonneg (Nat.cast_nonneg _) 2
    have hdiv : (((L:ℝ) + 1) * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) /
          ((L:ℝ) * Real.log (L:ℝ))
        = (((L:ℝ) + 1) / (L:ℝ)) *
          (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) / Real.log (L:ℝ)) := by
      field_simp
    rw [hdiv]
    have hrat : ((L:ℝ) + 1) / (L:ℝ) ≤ 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hL1)]
      have : (L:ℝ) + 1 ≤ 2 * (L:ℝ) := by linarith
      exact this
    have hnn : 0 ≤ ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) /
        Real.log (L:ℝ) := div_nonneg hM2 (le_of_lt hlogpos)
    exact mul_le_mul_of_nonneg_right hrat hnn


theorem ex_stB_le_stM (L : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  have h1 := ex_stB_ge_one L
  have h2 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L ≤
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L *
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := by
    have h3 := Nat.mul_le_mul_left
      (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L) h1
    simpa using h3
  have h4 : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L *
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L =
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
    unfold SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM
    rw [pow_two]
  rw [← h4]
  exact h2


theorem ex_prod_card_le (L : ℕ) :
    (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 7) *
      (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
        2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1) ≤
    36 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L) ^ 2 := by
  set M : ℕ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L
  set b : ℕ := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L
  have hMeq : M = SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := rfl
  have hbeq : b = SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := rfl
  have hbM : b ≤ M := by rw [hMeq, hbeq]; exact ex_stB_le_stM L
  have hM1 : 1 ≤ M := by rw [hMeq]; exact ex_stM_ge_one L
  have ha1 : M + b + 7 ≤ 2 * M + 7 := by omega
  have ha2 : 2 * M + 7 ≤ 9 * M := by omega
  have hb1 : M + 2 * b + 1 ≤ 3 * M + 1 := by omega
  have hb2 : 3 * M + 1 ≤ 4 * M := by omega
  have hchain : (M + b + 7) * (M + 2 * b + 1) ≤ (9 * M) * (4 * M) :=
    Nat.mul_le_mul (le_trans ha1 ha2) (le_trans hb1 hb2)
  have hcalc : (9 * M) * (4 * M) = 36 * M ^ 2 := by rw [pow_two]; ring
  have h1 : (M + b + 7) * (M + 2 * b + 1) ≤ 36 * M ^ 2 := by rw [← hcalc]; exact hchain
  rwa [hMeq, hbeq] at h1


theorem main (Ω : Set (ℝ × ℝ)) (P : ℝ) (n : ℕ) (hΩ : MeasurableSet Ω) (hP : 0 ≤ P)
    (hcb : SphereLib.Slepian.crossingBound Ω P) (hn : 1 ≤ n) :
    Filter.Tendsto (fun L : ℕ =>
      (∑ a ∈ (Finset.range (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stQ L)).filter
          (fun a => ¬ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRet L a),
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)) /
        (L * Real.log L)) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := SphereLib.Internal.Crossing.SubshellMomentMassBound.main
  have hC' : ∀ (Ω' : Set (ℝ × ℝ)) (P' : ℝ) (L' : ℕ) (S : Finset ℕ) (t : ℕ → ℝ),
      MeasurableSet Ω' → 0 ≤ P' → SphereLib.Slepian.crossingBound Ω' P' →
      (∀ j ∈ S, 0 ≤ t j ∧ t j ≤ 1) →
      (SphereLib.Slepian.degreeMultiplier L'
          (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L' j l) *
        SphereLib.Slepian.regionGram Ω'ᶜ L' *
        SphereLib.Slepian.degreeMultiplier L'
          (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L' j l) *
        SphereLib.Slepian.regionGram Ω' L').trace.re ≤
        C * P' * ((L' : ℝ) + 1) * S.card := by
    intro Ω' P' L' S t h1 h2 h3 h4
    exact hC Ω' P' L' S t h1 h2 h3 h4
  have hterm (L a : ℕ) :
      0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a) ∧
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a) ≤
        SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L 1
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a) :=
    ex_stMom_le_first (f := SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a) hΩ hn
      (fun l => ⟨ex_stRamp_nonneg L a l, ex_stRamp_le_one L a l⟩)
  have hfirst (L a : ℕ) :
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L 1
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a) ≤
        |C| * P * ((L:ℝ) + 1) * ((exS L a).card : ℝ) := by
    have h := ex_stMom_one_le C hC' hΩ hP hcb (L := L) (a := a)
    refine le_trans h ?_
    have hnn : (0:ℝ) ≤ P * (((L:ℝ) + 1) * ((exS L a).card : ℝ)) := by positivity
    calc C * P * ((L:ℝ) + 1) * ((exS L a).card : ℝ)
        = C * (P * (((L:ℝ) + 1) * ((exS L a).card : ℝ))) := by ring
      _ ≤ |C| * (P * (((L:ℝ) + 1) * ((exS L a).card : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hnn
      _ = |C| * P * ((L:ℝ) + 1) * ((exS L a).card : ℝ) := by ring
  have hsum (L : ℕ) :
      (∑ a ∈ exEX L, SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)) ≤
      |C| * P * ((L:ℝ) + 1) * (36 * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) := by
    have h1 : (∑ a ∈ exEX L, SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)) ≤
        ∑ a ∈ exEX L, |C| * P * ((L:ℝ) + 1) * ((exS L a).card : ℝ) :=
      Finset.sum_le_sum (fun a _ => le_trans (hterm L a).2 (hfirst L a))
    have h2 : (∑ a ∈ exEX L, |C| * P * ((L:ℝ) + 1) * ((exS L a).card : ℝ))
        = |C| * P * ((L:ℝ) + 1) * (∑ a ∈ exEX L, ((exS L a).card : ℝ)) := by
      rw [Finset.mul_sum]
    have hX : (∑ a ∈ exEX L, ((exS L a).card : ℝ)) ≤
        36 * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) := by
      have p1 : (∑ a ∈ exEX L, ((exS L a).card : ℝ)) ≤
          ∑ a ∈ exEX L, (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
            2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1 : ℕ)) : ℝ) :=
        Finset.sum_le_sum (fun a _ => Nat.cast_le.mpr (ex_card_S L a))
      have p2 : (∑ a ∈ exEX L, (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
              2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1 : ℕ)) : ℝ))
          = (((exEX L).card : ℝ)) *
            (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
              2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1 : ℕ)) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have p3 : ((((exEX L).card : ℝ)) *
            (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
              2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1 : ℕ)) : ℝ)) ≤
          ((((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
              SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 7 : ℕ)) : ℝ)) *
            (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
              2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1 : ℕ)) : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ex_card_EX L)) (Nat.cast_nonneg _)
      have q1 : ((((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
              SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 7 : ℕ)) : ℝ)) *
            (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
              2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1 : ℕ)) : ℝ)
          = (((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
                SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 7) *
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
                2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1) : ℕ) : ℝ) :=
        (Nat.cast_mul _ _).symm
      have q2 : ((((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
                SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 7) *
              (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L +
                2 * SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L + 1) : ℕ) : ℝ)) ≤
          (((36 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L) ^ 2 : ℕ)) : ℝ) :=
        Nat.cast_le.mpr (ex_prod_card_le L)
      have q3 : (((36 * (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L) ^ 2 : ℕ)) : ℝ)
          = 36 * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)) := by
        rw [Nat.cast_mul, Nat.cast_pow]
        norm_num
      exact le_trans p1 (le_trans (le_of_eq p2) (le_trans p3
        (le_trans (le_of_eq q1) (le_trans q2 (le_of_eq q3)))))
    calc (∑ a ∈ exEX L, SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a))
          ≤ ∑ a ∈ exEX L, |C| * P * ((L:ℝ) + 1) * ((exS L a).card : ℝ) := h1
      _ = |C| * P * ((L:ℝ) + 1) * (∑ a ∈ exEX L, ((exS L a).card : ℝ)) := h2
      _ ≤ |C| * P * ((L:ℝ) + 1) * (36 *
            ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
  have hbound (L : ℕ) :
      |(∑ a ∈ exEX L, SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)) /
        ((L:ℝ) * Real.log (L:ℝ))| ≤
      (|C| * P * 36) *
        ((((L:ℝ) + 1) *
          ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) /
          ((L:ℝ) * Real.log (L:ℝ))) := by
    by_cases h : 2 ≤ L
    · have hD : 0 < (L:ℝ) * Real.log (L:ℝ) := by
        have h2L : (2:ℝ) ≤ (L:ℝ) := by exact_mod_cast h
        have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hlogpos : 0 < Real.log (L:ℝ) :=
          lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) h2L)
        exact mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) h2L) hlogpos
      have hsum0 : 0 ≤ (∑ a ∈ exEX L, SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
          (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)) :=
        Finset.sum_nonneg (fun a _ => (hterm L a).1)
      rw [abs_div, abs_of_nonneg hsum0, abs_of_nonneg (le_of_lt hD)]
      have hnum : (∑ a ∈ exEX L, SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
            (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)) ≤
          |C| * P * ((L:ℝ) + 1) * (36 *
            ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) := hsum L
      have hdiv : (|C| * P * ((L:ℝ) + 1) * (36 *
            ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ)))) /
            ((L:ℝ) * Real.log (L:ℝ))
          = (|C| * P * 36) *
            ((((L:ℝ) + 1) *
              ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) /
              ((L:ℝ) * Real.log (L:ℝ))) := by
        field_simp
      rw [← hdiv]
      exact div_le_div_of_nonneg_right hnum (le_of_lt hD)
    · have hL : L = 0 ∨ L = 1 := by omega
      rcases hL with rfl | rfl
      · simp [div_zero]
      · simp [div_zero]
  have hBfun : Filter.Tendsto (fun L : ℕ => (|C| * P * 36) *
        ((((L:ℝ) + 1) *
          ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) /
          ((L:ℝ) * Real.log (L:ℝ)))) Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto (fun L : ℕ => (|C| * P * 36) *
          ((((L:ℝ) + 1) *
            ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) /
            ((L:ℝ) * Real.log (L:ℝ)))) Filter.atTop (nhds ((|C| * P * 36) * 0)) :=
      Filter.Tendsto.mul tendsto_const_nhds ex_main_bd_tendsto
    rw [mul_zero] at h3
    exact h3
  exact SphereLib.Internal.CapMoments.RegionVarianceLaw.my_squeeze
    (fun L : ℕ => (∑ a ∈ exEX L, SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n
        (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stRamp L a)) /
      ((L:ℝ) * Real.log (L:ℝ)))
    (fun L : ℕ => (|C| * P * 36) *
      ((((L:ℝ) + 1) *
        ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ) ^ (2:ℕ))) /
        ((L:ℝ) * Real.log (L:ℝ)))) hbound hBfun


end SphereLib.Internal.Region.RegionMomentShellTransfer.ExcludedCellMomentLimit
