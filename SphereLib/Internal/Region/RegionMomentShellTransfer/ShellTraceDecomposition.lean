import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.ComplementMomentIdentity
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_traces of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.ShellTraceDecomposition

-- SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_traces : helper lemmas (stage 1)
-- weights and their basic properties

/-- The seam weight of shell `j`: `1 − Σ_a (trim window of a at j) · tOf L a j`. -/
noncomputable def sfW (L j : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (stQ L),
    (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (0 : ℝ) else tOf L a j)

/-- The seam support of `sfW` inside the shell range. -/
noncomputable def sfS (L : ℕ) : Finset ℕ :=
  (Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => sfW L j ≠ 0)

theorem sfW_eq (L j : ℕ) :
    sfW L j = (1 : ℝ) - ∑ a ∈ Finset.range (stQ L),
      (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j := by
  have h1 : ∑ a ∈ Finset.range (stQ L), tOf L a j = (1 : ℝ) :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tOf_sum_one L j
  have h2 : ∀ a : ℕ,
      (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (0 : ℝ) else tOf L a j)
        = tOf L a j
          - (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j := by
    intro a
    by_cases h : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
    · simp [h]
    · simp [h]
  unfold sfW
  rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_sub_distrib, h1]

theorem sfW_nonneg (L j : ℕ) : 0 ≤ sfW L j := by
  unfold sfW
  exact Finset.sum_nonneg (fun a _ => by
    by_cases h : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
    · simp [h]
    · simp [h, SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tOf_nonneg])

theorem sfW_le_one (L j : ℕ) : sfW L j ≤ 1 := by
  have h : ∀ a ∈ Finset.range (stQ L),
      (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (0 : ℝ) else tOf L a j)
        ≤ tOf L a j := by
    intro a _
    by_cases h : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
    · simp [h, SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tOf_nonneg]
    · simp [h]
  unfold sfW
  have := Finset.sum_le_sum h
  rw [show (∑ a ∈ Finset.range (stQ L), tOf L a j) = (1 : ℝ) from
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tOf_sum_one L j] at this
  exact this

theorem sfW_supp (L j : ℕ) (_hj : j < SphereLib.Slepian.shellCount L) (hne : sfW L j ≠ 0) :
    ∃ a, a < stQ L ∧ 0 < tOf L a j ∧
      (j < a * stM L + stB L ∨ (a + 1) * stM L - stB L < j) := by
  have hex : ∃ a ∈ Finset.range (stQ L),
      (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (0 : ℝ) else tOf L a j) ≠ 0 := by
    by_contra h
    apply hne
    unfold sfW
    apply Finset.sum_eq_zero
    intro a ha
    by_contra hne2
    exact h ⟨a, ha, hne2⟩
  obtain ⟨a, ha, hne2⟩ := hex
  have ha' : a < stQ L := Finset.mem_range.1 ha
  by_cases hc : a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L
  · simp [hc] at hne2
  · simp [hc] at hne2
    refine ⟨a, ha', lt_of_le_of_ne
      (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tOf_nonneg L a j)
      (Ne.symm hne2), ?_⟩
    by_cases hp : a * stM L + stB L ≤ j
    · right
      exact lt_of_not_ge (fun hh => hc ⟨hp, hh⟩)
    · left
      exact lt_of_not_ge hp

theorem sf_card (L : ℕ) : (sfS L).card ≤ 4 * stB L * stQ L := by
  classical
  have hex : ∀ j ∈ sfS L, ∃ a ∈ Finset.range (stQ L),
      (0 < tOf L a j ∧ (j < a * stM L + stB L ∨ (a + 1) * stM L - stB L < j)) := by
    intro j hj
    have hj' : j < SphereLib.Slepian.shellCount L := by
      have := Finset.mem_filter.1 hj
      exact Finset.mem_range.1 this.1
    have hne : sfW L j ≠ 0 := (Finset.mem_filter.1 hj).2
    obtain ⟨a, ha, hlt, hwd⟩ := sfW_supp L j hj' hne
    exact ⟨a, Finset.mem_range.2 ha, hlt, hwd⟩
  have hper : ∀ a : ℕ, ((sfS L).filter (fun j =>
      0 < tOf L a j ∧ (j < a * stM L + stB L ∨ (a + 1) * stM L - stB L < j))).card ≤ 4 * stB L := by
    intro a
    by_cases ha : a < stQ L
    · have hsub : (sfS L).filter (fun j =>
            0 < tOf L a j ∧ (j < a * stM L + stB L ∨ (a + 1) * stM L - stB L < j))
          ⊆ Finset.Ico ((a * stM L + stB L) - 2 * stB L) (a * stM L + stB L)
            ∪ Finset.Ico ((a + 1) * stM L - stB L) ((a + 1) * stM L + stB L) := by
        intro j hj
        have hjt := (Finset.mem_filter.1 hj).2
        rcases hjt with ⟨htof, hwd | hwd⟩
        · refine Finset.mem_union.2 (Or.inl ?_)
          have hlo : a * stM L < j + stB L :=
            SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tOf_supp_left L a j htof
          exact Finset.mem_Ico.2 ⟨by omega, hwd⟩
        · refine Finset.mem_union.2 (Or.inr ?_)
          have hjn : j < SphereLib.Slepian.shellCount L := by
            have := (Finset.mem_filter.1 ((Finset.mem_filter.1 hj).1)).1
            exact Finset.mem_range.1 this
          have hhi : j + stB L < (a + 1) * stM L + 2 * stB L :=
            SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tOf_supp_right L a j hjn ha htof
          exact Finset.mem_Ico.2 ⟨le_of_lt hwd, by omega⟩
      have hc1 : (Finset.Ico ((a * stM L + stB L) - 2 * stB L) (a * stM L + stB L)).card ≤ 2 * stB L := by
        rw [Nat.card_Ico]
        omega
      have hc2 : (Finset.Ico ((a + 1) * stM L - stB L) ((a + 1) * stM L + stB L)).card ≤ 2 * stB L := by
        rw [Nat.card_Ico]
        omega
      refine le_trans (Finset.card_le_card hsub) ?_
      refine le_trans (Finset.card_union_le _ _) ?_
      have h2b : ((2 * stB L + 2 * stB L) : ℕ) = 4 * stB L := by ring
      omega
    · have hz : ∀ j : ℕ, ¬ (0 < tOf L a j ∧ (j < a * stM L + stB L ∨ (a + 1) * stM L - stB L < j)) := by
        intro j ⟨htof, _⟩
        have h0 : stQ L ≤ a := by omega
        have h1 : stH L a j = 0 := SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.h02 L a j h0
        have h2 : stH L (a + 1) j = 0 := by
          apply SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.h02
          omega
        have : tOf L a j = 0 := by
          unfold tOf
          rw [h1, h2]
          ring
        linarith
      have : (sfS L).filter (fun j =>
          0 < tOf L a j ∧ (j < a * stM L + stB L ∨ (a + 1) * stM L - stB L < j)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        exact hz j
      rw [this, Finset.card_empty]
      omega
  have hcover : sfS L ⊆ (Finset.range (stQ L)).biUnion (fun a => (sfS L).filter (fun j =>
      0 < tOf L a j ∧ (j < a * stM L + stB L ∨ (a + 1) * stM L - stB L < j))) := by
    intro j hj
    obtain ⟨a, ha, ht⟩ := hex j hj
    exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨hj, ht⟩⟩
  refine le_trans (Finset.card_le_card hcover) ?_
  refine le_trans Finset.card_biUnion_le ?_
  have hsum : (∑ a ∈ Finset.range (stQ L), ((sfS L).filter (fun j =>
        0 < tOf L a j ∧ (j < a * stM L + stB L ∨ (a + 1) * stM L - stB L < j))).card)
      ≤ ∑ a ∈ Finset.range (stQ L), 4 * stB L :=
    Finset.sum_le_sum (fun a _ => hper a)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_range]
  have hsmul : (stQ L) • (4 * stB L) = (stQ L) * (4 * stB L) := rfl
  rw [hsmul, Nat.mul_comm]


-- SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_traces : stage 2
-- decomposition, geometric tails, row sums

theorem sf_decomp (L l : ℕ) (hl : l ≤ L) :
    (1 : ℝ) - ∑ a ∈ Finset.range (stQ L), stTrim L a l
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          sfW L j * SphereLib.Slepian.shellWeight L j l := by
  classical
  have htrim : ∀ a : ℕ, stTrim L a l
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0)
            * tOf L a j * SphereLib.Slepian.shellWeight L j l := fun a => rfl
  have hone : (1 : ℝ) = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      SphereLib.Slepian.shellWeight L j l :=
    (SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.main L l hl).1.symm
  have hsum : ∑ a ∈ Finset.range (stQ L), stTrim L a l
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (∑ a ∈ Finset.range (stQ L),
            (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j)
            * SphereLib.Slepian.shellWeight L j l := by
    rw [Finset.sum_congr rfl (fun a _ => htrim a), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul]
  rw [hone, hsum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [sfW_eq]
  ring

theorem sf_tailR (N j : ℕ) :
    (∑ k ∈ Finset.range N, (if 2 ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0)) ≤ 2 := by
  classical
  have hsum : (∑ k ∈ Finset.range N, (if 2 ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      = ∑ k ∈ (Finset.range N).filter (fun k => 2 ≤ k - j), ((2:ℝ) ^ (k - j))⁻¹ :=
    (Finset.sum_filter _ _).symm
  rw [hsum]
  have hinj : Set.InjOn (fun k => k - j)
      ((Finset.range N).filter (fun k => 2 ≤ k - j) : Finset ℕ) := by
    intro a ha b hb h
    have ha' : a ∈ (Finset.range N).filter (fun k => 2 ≤ k - j) := by simpa using ha
    have hb' : b ∈ (Finset.range N).filter (fun k => 2 ≤ k - j) := by simpa using hb
    simp only [Finset.mem_filter, Finset.mem_range] at ha' hb'
    have h' : a - j = b - j := h
    omega
  have himg : (∑ k ∈ (Finset.range N).filter (fun k => 2 ≤ k - j), ((2:ℝ) ^ (k - j))⁻¹)
      = ∑ d ∈ Finset.image (fun k => k - j) ((Finset.range N).filter (fun k => 2 ≤ k - j)),
          ((2:ℝ) ^ d)⁻¹ :=
    (Finset.sum_image (f := fun d => ((2:ℝ) ^ d)⁻¹) hinj).symm
  rw [himg]
  have hsub : Finset.image (fun k => k - j) ((Finset.range N).filter (fun k => 2 ≤ k - j))
      ⊆ Finset.range N := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_range.2 (by omega)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)) ?_
  exact SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.geom_sum_inv_two N

theorem sf_tailL (N j : ℕ) :
    (∑ k ∈ Finset.range N, (if 2 ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0)) ≤ 2 := by
  classical
  have hsum : (∑ k ∈ Finset.range N, (if 2 ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0))
      = ∑ k ∈ (Finset.range N).filter (fun k => 2 ≤ j - k), ((2:ℝ) ^ (j - k))⁻¹ :=
    (Finset.sum_filter _ _).symm
  rw [hsum]
  have hinj : Set.InjOn (fun k => j - k)
      ((Finset.range N).filter (fun k => 2 ≤ j - k) : Finset ℕ) := by
    intro a ha b hb h
    have ha' : a ∈ (Finset.range N).filter (fun k => 2 ≤ j - k) := by simpa using ha
    have hb' : b ∈ (Finset.range N).filter (fun k => 2 ≤ j - k) := by simpa using hb
    simp only [Finset.mem_filter, Finset.mem_range] at ha' hb'
    have h' : j - a = j - b := h
    omega
  have himg : (∑ k ∈ (Finset.range N).filter (fun k => 2 ≤ j - k), ((2:ℝ) ^ (j - k))⁻¹)
      = ∑ d ∈ Finset.image (fun k => j - k) ((Finset.range N).filter (fun k => 2 ≤ j - k)),
          ((2:ℝ) ^ d)⁻¹ :=
    (Finset.sum_image (f := fun d => ((2:ℝ) ^ d)⁻¹) hinj).symm
  rw [himg]
  have hsub : Finset.image (fun k => j - k) ((Finset.range N).filter (fun k => 2 ≤ j - k))
      ⊆ Finset.range (j + 1) := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_range.2 (by omega)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)) ?_
  exact SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.geom_sum_inv_two (j + 1)

theorem sf_sumw (L : ℕ) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j)
      ≤ 4 * (stB L : ℝ) * (stQ L : ℝ) := by
  classical
  have h1 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j)
      = ∑ j ∈ sfS L, sfW L j := by
    have heq : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j)
        = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if sfW L j ≠ 0 then sfW L j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : sfW L j = 0 <;> simp [h]
    rw [heq]
    exact (Finset.sum_filter (fun j => sfW L j ≠ 0) (fun j => sfW L j)).symm
  have h2 : (∑ j ∈ sfS L, sfW L j) ≤ ∑ j ∈ sfS L, (1:ℝ) :=
    Finset.sum_le_sum (fun j _ => sfW_le_one L j)
  have h3 : (∑ j ∈ sfS L, (1:ℝ)) = ((sfS L).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h4 : ((sfS L).card : ℝ) ≤ 4 * (stB L : ℝ) * (stQ L : ℝ) := by
    exact_mod_cast sf_card L
  linarith


-- ---------- geometric tails in division form ----------

/-- `2 ^ j / 2 ^ k = (2 ^ (k - j))⁻¹` for `j ≤ k`. -/
theorem sf_pow_div {j k : ℕ} (h : j ≤ k) : (2:ℝ) ^ j / (2:ℝ) ^ k = ((2:ℝ) ^ (k - j))⁻¹ := by
  have hk : k = j + (k - j) := (Nat.add_sub_of_le h).symm
  have hpow : (2:ℝ) ^ k = (2:ℝ) ^ j * (2:ℝ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have hz : (2:ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  rw [hpow, ← div_div, div_self hz, one_div]

/-- The right-tail summand in the shape used by `sf_tailR`. -/
theorem sf_tailR_eq (j k : ℕ) :
    (if j + 2 ≤ k then (2:ℝ) ^ j / (2:ℝ) ^ k else (0:ℝ))
      = (if 2 ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else (0:ℝ)) := by
  by_cases h : j + 2 ≤ k
  · have h2 : 2 ≤ k - j := by omega
    have hle : j ≤ k := by omega
    simp [h, h2, sf_pow_div hle]
  · have h2 : ¬ 2 ≤ k - j := by omega
    simp [h, h2]

/-- The left-tail summand in the shape used by `sf_tailL`. -/
theorem sf_tailL_eq (j k : ℕ) :
    (if k + 2 ≤ j then (2:ℝ) ^ k / (2:ℝ) ^ j else (0:ℝ))
      = (if 2 ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else (0:ℝ)) := by
  by_cases h : k + 2 ≤ j
  · have h2 : 2 ≤ j - k := by omega
    have hle : k ≤ j := by omega
    simp [h, h2, sf_pow_div hle]
  · have h2 : ¬ 2 ≤ j - k := by omega
    simp [h, h2]

/-- Weighted right tail: `∑_k (if j+2 ≤ k then X₁·2^j/2^k else 0) ≤ 2 X₁`. -/
theorem sf_tailR_sum (N j : ℕ) (X1 : ℝ) (hX1 : 0 ≤ X1) :
    (∑ k ∈ Finset.range N, (if j + 2 ≤ k then X1 * (2:ℝ) ^ j / (2:ℝ) ^ k else (0:ℝ))) ≤ 2 * X1 := by
  classical
  have hp : ∀ k ∈ Finset.range N,
      (if j + 2 ≤ k then X1 * (2:ℝ) ^ j / (2:ℝ) ^ k else (0:ℝ))
        = X1 * (if 2 ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else (0:ℝ)) := by
    intro k _
    by_cases h : j + 2 ≤ k
    · have h2 : 2 ≤ k - j := by omega
      have hle : j ≤ k := by omega
      simp [h, h2, mul_div_assoc, sf_pow_div hle]
    · have h2 : ¬ 2 ≤ k - j := by omega
      simp [h, h2]
  rw [Finset.sum_congr rfl hp, ← Finset.mul_sum]
  have h2 := sf_tailR N j
  have h3 := mul_le_mul_of_nonneg_left h2 hX1
  linarith

/-- Weighted left tail: `∑_k (if k+2 ≤ j then X₁·2^k/2^j else 0) ≤ 2 X₁`. -/
theorem sf_tailL_sum (N j : ℕ) (X1 : ℝ) (hX1 : 0 ≤ X1) :
    (∑ k ∈ Finset.range N, (if k + 2 ≤ j then X1 * (2:ℝ) ^ k / (2:ℝ) ^ j else (0:ℝ))) ≤ 2 * X1 := by
  classical
  have hp : ∀ k ∈ Finset.range N,
      (if k + 2 ≤ j then X1 * (2:ℝ) ^ k / (2:ℝ) ^ j else (0:ℝ))
        = X1 * (if 2 ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else (0:ℝ)) := by
    intro k _
    by_cases h : k + 2 ≤ j
    · have h2 : 2 ≤ j - k := by omega
      have hle : k ≤ j := by omega
      simp [h, h2, mul_div_assoc, sf_pow_div hle]
    · have h2 : ¬ 2 ≤ j - k := by omega
      simp [h, h2]
  rw [Finset.sum_congr rfl hp, ← Finset.mul_sum]
  have h2 := sf_tailL N j
  have h3 := mul_le_mul_of_nonneg_left h2 hX1
  linarith

/-- A single point mass of a sum is at most the mass. -/
theorem sf_sum_ite_le (N a : ℕ) (X : ℝ) (hX : 0 ≤ X) :
    (∑ k ∈ Finset.range N, (if k = a then X else (0:ℝ))) ≤ X := by
  classical
  by_cases h : a < N
  · have ha : a ∈ Finset.range N := Finset.mem_range.2 h
    have heq : (∑ k ∈ Finset.range N, (if k = a then X else (0:ℝ))) = X := by
      rw [Finset.sum_ite_eq']
      simp [ha]
    rw [heq]
  · have hz : ∀ k ∈ Finset.range N, (if k = a then X else (0:ℝ)) = (0:ℝ) := by
      intro k hk
      have hk' : k < N := Finset.mem_range.1 hk
      have hne : k ≠ a := by omega
      simp [hne]
    rw [Finset.sum_eq_zero hz]
    exact hX

/-- Row sum: with a uniform bound `X₀` and decay `X₁·2^{min}/2^{max}` at distance ≥ 2,
the row of absolute values is at most `3 X₀ + 4 X₁`. -/
theorem sf_row_gen (N : ℕ) (f : ℕ → ℕ → ℝ) (X0 X1 : ℝ) (hX0 : 0 ≤ X0) (hX1 : 0 ≤ X1)
    (hb : ∀ j k : ℕ, f j k ≤ X0)
    (hr : ∀ j k : ℕ, j + 2 ≤ k → f j k ≤ X1 * (2:ℝ) ^ j / (2:ℝ) ^ k)
    (hl : ∀ j k : ℕ, k + 2 ≤ j → f j k ≤ X1 * (2:ℝ) ^ k / (2:ℝ) ^ j)
    (j : ℕ) : ∑ k ∈ Finset.range N, f j k ≤ 3 * X0 + 4 * X1 := by
  classical
  have hpt : ∀ k ∈ Finset.range N, f j k
      ≤ (if k = j then X0 else (0:ℝ)) + (if k = j + 1 then X0 else (0:ℝ))
          + (if k + 1 = j then X0 else (0:ℝ))
          + (if j + 2 ≤ k then X1 * (2:ℝ) ^ j / (2:ℝ) ^ k else (0:ℝ))
          + (if k + 2 ≤ j then X1 * (2:ℝ) ^ k / (2:ℝ) ^ j else (0:ℝ)) := by
    intro k _
    split_ifs with h1 h2 h3 h4 h5
    all_goals first
      | omega
      | linarith [hb j k]
      | linarith [hr j k (by omega)]
      | linarith [hl j k (by omega)]
  have hsum := Finset.sum_le_sum hpt
  have hs : (∑ k ∈ Finset.range N,
        ((if k = j then X0 else (0:ℝ)) + (if k = j + 1 then X0 else (0:ℝ))
          + (if k + 1 = j then X0 else (0:ℝ))
          + (if j + 2 ≤ k then X1 * (2:ℝ) ^ j / (2:ℝ) ^ k else (0:ℝ))
          + (if k + 2 ≤ j then X1 * (2:ℝ) ^ k / (2:ℝ) ^ j else (0:ℝ))))
      = (∑ k ∈ Finset.range N, (if k = j then X0 else (0:ℝ)))
        + (∑ k ∈ Finset.range N, (if k = j + 1 then X0 else (0:ℝ)))
        + (∑ k ∈ Finset.range N, (if k + 1 = j then X0 else (0:ℝ)))
        + (∑ k ∈ Finset.range N, (if j + 2 ≤ k then X1 * (2:ℝ) ^ j / (2:ℝ) ^ k else (0:ℝ)))
        + (∑ k ∈ Finset.range N, (if k + 2 ≤ j then X1 * (2:ℝ) ^ k / (2:ℝ) ^ j else (0:ℝ))) := by
    simp only [Finset.sum_add_distrib]
  rw [hs] at hsum
  have i1 := sf_sum_ite_le N j X0 hX0
  have i2 := sf_sum_ite_le N (j + 1) X0 hX0
  have i3 : (∑ k ∈ Finset.range N, (if k + 1 = j then X0 else (0:ℝ))) ≤ X0 := by
    have hpt3 : ∀ k ∈ Finset.range N, (if k + 1 = j then X0 else (0:ℝ))
        ≤ (if k = j - 1 then X0 else (0:ℝ)) := by
      intro k _
      split_ifs with h1 h2
      · linarith
      · omega
      · linarith [hX0]
      · linarith
    refine le_trans (Finset.sum_le_sum hpt3) ?_
    exact sf_sum_ite_le N (j - 1) X0 hX0
  have i4 := sf_tailR_sum N j X1 hX1
  have i5 := sf_tailL_sum N j X1 hX1
  linarith

/-! ### the two traces in terms of shell couplings -/

/-- The trimmed defect multiplier is the shell expansion of `sfW`. -/
theorem sf_dmT (L : ℕ) :
    SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l)
      = SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.dmT L (sfW L) := by
  rw [SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.dmT_eq]
  exact SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.dm_congr (fun l hl => sf_decomp L l hl)

/-- First trace: `tr(D G Gᶜ) = ∑_{j,k} sfW(j) kap(j,k)`. -/
theorem sf_T1 (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω) :
    (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) *
        SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.regionGram Ωᶜ L).trace.re
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j * kap Ω L j k := by
  have hGc : SphereLib.Slepian.regionGram Ωᶜ L = 1 - SphereLib.Slepian.regionGram Ω L :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.ComplementMomentIdentity.gram_compl L Ω hΩ
  have hcross : (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.dmT L (sfW L) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.regionGram Ωᶜ L)
      = (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.dmT L (sfW L) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.regionGram Ω L) := by
    rw [hGc]
    simp [mul_sub, sub_mul, mul_one]
  have hone : (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.dmT L (sfW L) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.regionGram Ω L)
      = (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.dmT L (sfW L) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.dmT L (fun _ => (1:ℝ)) *
          SphereLib.Slepian.regionGram Ω L) := by
    rw [SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.dmT_one, mul_one]
  have hexp := SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.trace_expand_re
      Ω L (sfW L) (fun _ => (1:ℝ))
  rw [sf_dmT L, hcross, hone, hexp]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_one]

/-- Second trace: `tr(D Gᶜ D G) = ∑_{j,k} sfW(j) sfW(k) kap(j,k)`. -/
theorem sf_T2 (Ω : Set (ℝ × ℝ)) (L : ℕ) :
    (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) *
        SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) *
        SphereLib.Slepian.regionGram Ω L).trace.re
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j * sfW L k * kap Ω L j k := by
  rw [sf_dmT L]
  exact SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.trace_expand_re
    Ω L (sfW L) (sfW L)

theorem main :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P →
        SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ), MeasurableSet Ω → 0 ≤ P →
        SphereLib.Slepian.crossingBound Ω P →
        (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) *
            SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.regionGram Ωᶜ L).trace.re +
          (SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) *
            SphereLib.Slepian.regionGram Ωᶜ L *
            SphereLib.Slepian.degreeMultiplier L (fun l => 1 - ∑ a ∈ Finset.range (stQ L), stTrim L a l) *
            SphereLib.Slepian.regionGram Ω L).trace.re
          ≤ C * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ) := by
  intro hyp
  obtain ⟨C1, hC1n, hC1⟩ := hyp
  obtain ⟨C0, hC0n, hC0⟩ :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.shellmass_kap_abs
  have hconst : (0:ℝ) ≤ 8 * (3 * C0 + 4 * C1) := by nlinarith [hC0n, hC1n]
  refine ⟨8 * (3 * C0 + 4 * C1), hconst, ?_⟩
  intro Ω P L hΩ hP hcb
  have hR : (0:ℝ) ≤ (3 * C0 + 4 * C1) * P * ((L:ℝ) + 1) := by
    apply mul_nonneg
    · apply mul_nonneg
      · nlinarith [hC0n, hC1n]
      · exact hP
    · have : (0:ℝ) ≤ (L:ℝ) + 1 := by positivity
      exact this
  have hrow : ∀ j : ℕ, ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), |kap Ω L j k|
      ≤ (3 * C0 + 4 * C1) * P * ((L:ℝ) + 1) := by
    intro j
    have hgen := sf_row_gen (SphereLib.Slepian.shellCount L) (fun a b => |kap Ω L a b|)
      (C0 * P * ((L:ℝ) + 1)) (C1 * P * ((L:ℝ) + 1))
      (mul_nonneg (mul_nonneg hC0n hP) (by positivity))
      (mul_nonneg (mul_nonneg hC1n hP) (by positivity))
      (fun a b => hC0 Ω P L a b hΩ hP hcb)
      (fun a b hab => hC1 Ω P L a b hΩ hP hcb hab)
      (fun a b hba => by
        have hs2 := hC1 Ω P L b a hΩ hP hcb hba
        rw [congrArg abs (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.kap_symm Ω L a b)]
        exact hs2)
      j
    have hcalc2 : 3 * (C0 * P * ((L:ℝ) + 1)) + 4 * (C1 * P * ((L:ℝ) + 1))
        = (3 * C0 + 4 * C1) * P * ((L:ℝ) + 1) := by ring
    linarith [hgen, hcalc2]
  have hb1 : |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j * kap Ω L j k|
      ≤ ((3 * C0 + 4 * C1) * P * ((L:ℝ) + 1)) * (4 * (stB L:ℝ) * (stQ L:ℝ)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)) ?_
    have h1 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), |sfW L j * kap Ω L j k|)
        = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            |sfW L j| * (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), |kap Ω L j k|) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [abs_mul]
    rw [h1]
    refine le_trans (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hrow j) (abs_nonneg (sfW L j)))) ?_
    rw [← Finset.sum_mul]
    have h2 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), |sfW L j|)
        = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j := by
      apply Finset.sum_congr rfl
      intro j _
      exact abs_of_nonneg (sfW_nonneg L j)
    rw [h2]
    have h3 := sf_sumw L
    nlinarith [h3, hR]
  have hb2 : |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j * sfW L k * kap Ω L j k|
      ≤ ((3 * C0 + 4 * C1) * P * ((L:ℝ) + 1)) * (4 * (stB L:ℝ) * (stQ L:ℝ)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)) ?_
    have h1 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), |sfW L j * sfW L k * kap Ω L j k|)
        ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            |sfW L j| * (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), |kap Ω L j k|) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [abs_mul, abs_mul]
      have hk : |sfW L k| ≤ (1:ℝ) := by
        rw [abs_of_nonneg (sfW_nonneg L k)]
        exact sfW_le_one L k
      have hn : 0 ≤ |sfW L j| := abs_nonneg _
      have e1 : |sfW L j| * |sfW L k| * |kap Ω L j k|
          = |sfW L j| * (|sfW L k| * |kap Ω L j k|) := by ring
      have e2 : |sfW L j| * (1 * |kap Ω L j k|) = |sfW L j| * |kap Ω L j k| := by ring
      have key2 : |sfW L j| * (|sfW L k| * |kap Ω L j k|)
          ≤ |sfW L j| * (1 * |kap Ω L j k|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (abs_nonneg (kap Ω L j k)))
          (abs_nonneg (sfW L j))
      linarith [e1, e2, key2]
    refine le_trans h1 ?_
    refine le_trans (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hrow j) (abs_nonneg (sfW L j)))) ?_
    rw [← Finset.sum_mul]
    have h2 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), |sfW L j|)
        = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j := by
      apply Finset.sum_congr rfl
      intro j _
      exact abs_of_nonneg (sfW_nonneg L j)
    rw [h2]
    have h3 := sf_sumw L
    nlinarith [h3, hR]
  rw [sf_T1 Ω L hΩ, sf_T2 Ω L]
  have habs : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j * kap Ω L j k)
      + (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j * sfW L k * kap Ω L j k)
      ≤ |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j * kap Ω L j k|
      + |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), sfW L j * sfW L k * kap Ω L j k| :=
    add_le_add (le_abs_self _) (le_abs_self _)
  have hcalc : (2:ℝ) * (((3 * C0 + 4 * C1) * P * ((L:ℝ) + 1)) * (4 * (stB L:ℝ) * (stQ L:ℝ)))
      = 8 * (3 * C0 + 4 * C1) * P * ((L:ℝ) + 1) * (stB L:ℝ) * (stQ L:ℝ) := by ring
  linarith [hb1, hb2, habs, hcalc]


end SphereLib.Internal.Region.RegionMomentShellTransfer.ShellTraceDecomposition
