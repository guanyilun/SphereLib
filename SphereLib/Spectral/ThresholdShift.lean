import Mathlib

/-!
# Eigenvalue counts under a Hilbert–Schmidt perturbation (threshold shift)

For Hermitian `A` and `A + E` and `h > 0`:
`#{λ(A) > t+h} - ‖E‖_F²/h² ≤ #{λ(A+E) > t} ≤ #{λ(A) > t-h} + ‖E‖_F²/h²`.

Along the way, a min-max form missing from Mathlib (`finrank_le_card_of_pos`): if `s‖x‖² < re ⟪x, Mx⟫` for all
nonzero `x` in a subspace `V`, then `dim V ≤ #{i : s < λᵢ(M)}`; spans of eigenvector subsets (`Vs`, `finrank_vs`); the
quadratic form in the eigenbasis (`quad_form`); and the count of eigen-directions of `E` above `h` (`card_bigE_le`).

Proof by MiMo (agent job sphlean_cal, item L1, 2026-11-30), checked by `lean_judge.py`.
-/

namespace SphereLib.Spectral

-- Weyl-type eigenvalue count inequality from a min-max/dimension argument.
-- Helper lemmas first, then theorem main.

noncomputable def Vs {n : Type} [Fintype n] (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (S : Finset n) : Submodule ℂ (EuclideanSpace ℂ n) :=
  Submodule.span ℂ (⇑b '' (S : Set n))

theorem inner_eq_zero_of_mem_vs {n : Type} [Fintype n]
    {b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {S : Finset n} {x : EuclideanSpace ℂ n} (hx : x ∈ Vs b S) {i : n} (hi : i ∉ S) :
    inner ℂ (b i) x = 0 := by
  have hle : Vs b S ≤ Submodule.orthogonal (Submodule.span ℂ ({b i} : Set (EuclideanSpace ℂ n))) := by
    change Submodule.span ℂ (⇑b '' (S : Set n)) ≤ _
    rw [Submodule.span_le]
    intro y hy
    rw [Set.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have hj2 : inner ℂ (b i) (b j) = 0 := by
      apply OrthonormalBasis.inner_eq_zero b
      intro heq
      apply hi
      rw [heq]
      exact Finset.mem_coe.mp hj
    show (b j) ∈ Submodule.orthogonal (Submodule.span ℂ ({b i} : Set (EuclideanSpace ℂ n)))
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hj2
  have hx2 : x ∈ Submodule.orthogonal (Submodule.span ℂ ({b i} : Set (EuclideanSpace ℂ n))) :=
    SetLike.le_def.mp hle hx
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx2
  exact hx2

theorem finrank_vs {n : Type} [Fintype n] (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (S : Finset n) : Module.finrank ℂ (Vs b S) = S.card := by
  have hli : LinearIndependent ℂ (fun i : ↥S => b i) :=
    (OrthonormalBasis.orthonormal b).linearIndependent.comp
      (Subtype.val : ↥S → n) Subtype.val_injective
  have hrange : ⇑b '' (S : Set n) = Set.range (fun i : ↥S => b i) := by
    ext y
    simp only [Set.mem_image, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨j, hj, rfl⟩
  have hspan : Vs b S = Submodule.span ℂ (Set.range (fun i : ↥S => b i)) :=
    congrArg (Submodule.span ℂ) hrange
  rw [hspan, finrank_span_eq_card hli]
  exact Fintype.card_coe S

theorem toEuclideanLin_eigenvectorBasis {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : Matrix.IsHermitian M) (i : n) :
    Matrix.toEuclideanLin M (hM.eigenvectorBasis i)
      = ((hM.eigenvalues i : ℝ) : ℂ) • hM.eigenvectorBasis i := by
  have heq1 : hM.eigenvectorBasis i
      = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
          (finrank_euclideanSpace)
          ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) := by
    show ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
        (finrank_euclideanSpace)).reindex
          (Fintype.equivOfCardEq (Fintype.card_fin _)) i = _
    exact OrthonormalBasis.reindex_apply _ _ _
  have heq2 : hM.eigenvalues i
      = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues
          (finrank_euclideanSpace)
          ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) := rfl
  have h := LinearMap.IsSymmetric.apply_eigenvectorBasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM)
    (finrank_euclideanSpace)
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
  rw [heq1, heq2]
  exact h

theorem quad_form {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : Matrix.IsHermitian M) (x : EuclideanSpace ℂ n) :
    RCLike.re (inner ℂ x (Matrix.toEuclideanLin M x))
      = ∑ i : n, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
  have key : ∀ i : n,
      RCLike.re (inner ℂ x
        (inner ℂ (hM.eigenvectorBasis i) x • (((hM.eigenvalues i : ℝ) : ℂ) • hM.eigenvectorBasis i)))
      = hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
    intro i
    have h1 : inner ℂ x (hM.eigenvectorBasis i)
        = starRingEnd ℂ (inner ℂ (hM.eigenvectorBasis i) x) :=
      (inner_conj_symm x (hM.eigenvectorBasis i)).symm
    rw [inner_smul_right, inner_smul_right, h1]
    have hm : (inner ℂ (hM.eigenvectorBasis i) x)
        * (((hM.eigenvalues i : ℝ) : ℂ) * starRingEnd ℂ (inner ℂ (hM.eigenvectorBasis i) x))
        = ((hM.eigenvalues i : ℝ) : ℂ)
            * ((inner ℂ (hM.eigenvectorBasis i) x)
                * starRingEnd ℂ (inner ℂ (hM.eigenvectorBasis i) x)) := by
      rw [mul_left_comm]
    rw [hm]
    have hconj2 : (inner ℂ (hM.eigenvectorBasis i) x)
        * starRingEnd ℂ (inner ℂ (hM.eigenvectorBasis i) x)
        = (((‖inner ℂ (hM.eigenvectorBasis i) x‖ : ℝ) : ℂ)) ^ 2 := by
      rw [starRingEnd_apply, RCLike.star_def]
      exact RCLike.mul_conj (inner ℂ (hM.eigenvectorBasis i) x)
    rw [hconj2]
    have hre2 : RCLike.re ((((‖inner ℂ (hM.eigenvectorBasis i) x‖ : ℝ) : ℂ)) ^ 2)
        = ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
      exact RCLike.re_ofReal_pow (‖inner ℂ (hM.eigenvectorBasis i) x‖) 2
    have hfin : RCLike.re (((hM.eigenvalues i : ℝ) : ℂ)
        * (((‖inner ℂ (hM.eigenvectorBasis i) x‖ : ℝ) : ℂ)) ^ 2)
        = hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 :=
      Eq.trans
        (RCLike.re_ofReal_mul (hM.eigenvalues i)
          ((((‖inner ℂ (hM.eigenvectorBasis i) x‖ : ℝ) : ℂ)) ^ 2))
        (congrArg (fun z : ℝ => hM.eigenvalues i * z) hre2)
    exact hfin
  have hTx : Matrix.toEuclideanLin M x
      = ∑ i : n, inner ℂ (hM.eigenvectorBasis i) x
          • (((hM.eigenvalues i : ℝ) : ℂ) • hM.eigenvectorBasis i) := by
    conv_lhs => rw [← OrthonormalBasis.sum_repr' hM.eigenvectorBasis x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis hM i]
  rw [hTx, inner_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => key i

theorem vs_restrict_sums {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : Matrix.IsHermitian M) (S : Finset n) {x : EuclideanSpace ℂ n}
    (hx : x ∈ Vs hM.eigenvectorBasis S) :
    (∑ i ∈ S, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 = ‖x‖ ^ 2) ∧
    (∑ i : n, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2
      = ∑ i ∈ S, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2) := by
  have hz : ∀ i : n, i ∉ S → ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 = 0 := by
    intro i hi
    rw [inner_eq_zero_of_mem_vs hx hi]
    simp
  constructor
  · have hsub : ∑ i ∈ S, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2
        = ∑ i : n, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 :=
      Finset.sum_subset (Finset.subset_univ S) (fun i _ hi2 => hz i hi2)
    rw [hsub, OrthonormalBasis.sum_sq_norm_inner_right hM.eigenvectorBasis x]
  · symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro i _ hi2
    rw [hz i hi2, mul_zero]

theorem re_inner_gt_of_mem_vs {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : Matrix.IsHermitian M) (s : ℝ) {S : Finset n} (hS : ∀ i ∈ S, s < hM.eigenvalues i)
    {x : EuclideanSpace ℂ n} (hx : x ∈ Vs hM.eigenvectorBasis S) (hx0 : x ≠ 0) :
    s * ‖x‖ ^ 2 < RCLike.re (inner ℂ x (Matrix.toEuclideanLin M x)) := by
  rw [quad_form hM x]
  have hrest := vs_restrict_sums hM S hx
  rw [hrest.2]
  have hnorm : s * ‖x‖ ^ 2 = ∑ i ∈ S, s * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
    rw [← Finset.mul_sum, hrest.1]
  rw [hnorm]
  refine Finset.sum_lt_sum ?_ ?_
  · intro i hi
    exact mul_le_mul_of_nonneg_right (le_of_lt (hS i hi)) (sq_nonneg _)
  · have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
    rw [← hrest.1] at hpos
    obtain ⟨i, hi, hineg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
    refine ⟨i, hi, ?_⟩
    have hai : 0 < ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hineg)
    exact mul_lt_mul_of_pos_right (hS i hi) hai

theorem re_inner_le_of_mem_vs {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : Matrix.IsHermitian M) (s : ℝ) {S : Finset n} (hS : ∀ i ∈ S, hM.eigenvalues i ≤ s)
    {x : EuclideanSpace ℂ n} (hx : x ∈ Vs hM.eigenvectorBasis S) :
    RCLike.re (inner ℂ x (Matrix.toEuclideanLin M x)) ≤ s * ‖x‖ ^ 2 := by
  rw [quad_form hM x]
  have hrest := vs_restrict_sums hM S hx
  rw [hrest.2]
  have hnorm : s * ‖x‖ ^ 2 = ∑ i ∈ S, s * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
    rw [← Finset.mul_sum, hrest.1]
  rw [hnorm]
  refine Finset.sum_le_sum ?_
  intro i hi
  exact mul_le_mul_of_nonneg_right (hS i hi) (sq_nonneg _)

theorem re_inner_ge_of_mem_vs {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : Matrix.IsHermitian M) (s : ℝ) {S : Finset n} (hS : ∀ i ∈ S, s ≤ hM.eigenvalues i)
    {x : EuclideanSpace ℂ n} (hx : x ∈ Vs hM.eigenvectorBasis S) :
    s * ‖x‖ ^ 2 ≤ RCLike.re (inner ℂ x (Matrix.toEuclideanLin M x)) := by
  rw [quad_form hM x]
  have hrest := vs_restrict_sums hM S hx
  rw [hrest.2]
  have hnorm : s * ‖x‖ ^ 2 = ∑ i ∈ S, s * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
    rw [← Finset.mul_sum, hrest.1]
  rw [hnorm]
  refine Finset.sum_le_sum ?_
  intro i hi
  exact mul_le_mul_of_nonneg_right (hS i hi) (sq_nonneg _)

theorem card_filter_add_card_filter_neg {n : Type} [Fintype n] (p : n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun i => ¬ p i)).card = Fintype.card n := by
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem finrank_le_card_of_pos {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : Matrix.IsHermitian M) (s : ℝ) (V : Submodule ℂ (EuclideanSpace ℂ n))
    (hV : ∀ x ∈ V, x ≠ 0 →
      s * ‖x‖ ^ 2 < RCLike.re (inner ℂ x (Matrix.toEuclideanLin M x))) :
    (Module.finrank ℂ V : ℝ) ≤ (Finset.univ.filter (fun i => s < hM.eigenvalues i)).card := by
  set S : Finset n := Finset.univ.filter (fun i => s < hM.eigenvalues i)
  set T : Finset n := Finset.univ.filter (fun i => ¬ (s < hM.eigenvalues i))
  set WT : Submodule ℂ (EuclideanSpace ℂ n) := Vs hM.eigenvectorBasis T
  have hWT : ∀ x ∈ WT,
      RCLike.re (inner ℂ x (Matrix.toEuclideanLin M x)) ≤ s * ‖x‖ ^ 2 := by
    intro x hx
    apply re_inner_le_of_mem_vs hM s ?_ hx
    intro i hi
    exact le_of_not_gt (Finset.mem_filter.mp hi).2
  have hbot : V ⊓ WT = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    by_contra hx0
    have h1 := hV x (Submodule.mem_inf.mp hx).1 hx0
    have h2 := hWT x (Submodule.mem_inf.mp hx).2
    linarith
  have hsup0 : Module.finrank ℂ (↥(V ⊔ WT)) + Module.finrank ℂ (↥(V ⊓ WT))
      = Module.finrank ℂ V + Module.finrank ℂ WT :=
    Submodule.finrank_sup_add_finrank_inf_eq V WT
  have hsup : ((Module.finrank ℂ (↥(V ⊔ WT)) : ℕ) : ℝ)
      = ((Module.finrank ℂ V : ℕ) : ℝ) + ((Module.finrank ℂ WT : ℕ) : ℝ) := by
    have hbot2 : V ⊓ WT = ⊥ := hbot
    rw [hbot2, finrank_bot] at hsup0
    exact_mod_cast hsup0
  have hle : ((Module.finrank ℂ (↥(V ⊔ WT)) : ℕ) : ℝ) ≤ (Fintype.card n : ℝ) := by
    have h : Module.finrank ℂ (↥(V ⊔ WT)) ≤ Fintype.card n := by
      rw [← finrank_euclideanSpace (𝕜 := ℂ) (ι := n)]
      exact Submodule.finrank_le _
    exact_mod_cast h
  have hW : ((Module.finrank ℂ WT : ℕ) : ℝ) = (T.card : ℝ) :=
    by exact_mod_cast finrank_vs hM.eigenvectorBasis T
  have hST : (S.card : ℝ) + (T.card : ℝ) = (Fintype.card n : ℝ) :=
    by exact_mod_cast card_filter_add_card_filter_neg (fun i => s < hM.eigenvalues i)
  push_cast at hsup hW hST hle ⊢
  linarith

theorem sum_sq_norm_entries {n : Type} [Fintype n] [DecidableEq n] {E : Matrix n n ℂ}
    (hE : Matrix.IsHermitian E) :
    ∑ i : n, ∑ j : n, ‖E i j‖ ^ 2 = ∑ i : n, (hE.eigenvalues i) ^ 2 := by
  have hconj : ∀ i j : n, star (E i j) = E j i := by
    intro i j
    rw [← Matrix.conjTranspose_apply, hE.eq]
  have h1 : ∀ i j : n, ‖E i j‖ ^ 2 = RCLike.re (E i j * E j i) := by
    intro i j
    have hmul := RCLike.mul_conj (E i j)
    rw [← RCLike.star_def, hconj] at hmul
    have hre : RCLike.re (E i j * E j i) = RCLike.re (((‖E i j‖ : ℝ) : ℂ) ^ 2) :=
      congrArg RCLike.re hmul
    have hfinal : RCLike.re (E i j * E j i) = ‖E i j‖ ^ 2 := by
      rw [hre]
      exact RCLike.re_ofReal_pow (‖E i j‖) 2
    exact hfinal.symm
  have h2a : Matrix.trace (E * E) = ∑ i : n, ∑ j : n, E i j * E j i := rfl
  have h2 : ∑ i : n, ∑ j : n, RCLike.re (E i j * E j i)
      = RCLike.re (Matrix.trace (E * E)) := by
    rw [h2a]
    simp only [map_sum]
  have hEE : E * E
      = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hE.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues)
            * Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues)) := by
    conv_lhs => rw [hE.spectral_theorem]
    rw [map_mul (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hE.eigenvectorUnitary)
      (Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues))
      (Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues))]
  have htr : Matrix.trace (E * E) = Matrix.trace
      (Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues)
        * Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues)) := by
    rw [hEE, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul]
  have hDD : Matrix.trace
      (Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues)
        * Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues))
      = ∑ i : n, ((hE.eigenvalues i : ℝ) : ℂ) * ((hE.eigenvalues i : ℝ) : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => rfl
  calc ∑ i : n, ∑ j : n, ‖E i j‖ ^ 2
      = ∑ i : n, ∑ j : n, RCLike.re (E i j * E j i) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = RCLike.re (Matrix.trace (E * E)) := h2
    _ = RCLike.re (Matrix.trace
          (Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues)
            * Matrix.diagonal (RCLike.ofReal ∘ hE.eigenvalues))) := by rw [htr]
    _ = RCLike.re (∑ i : n, ((hE.eigenvalues i : ℝ) : ℂ) * ((hE.eigenvalues i : ℝ) : ℂ)) := by
        rw [hDD]
    _ = ∑ i : n, RCLike.re (((hE.eigenvalues i : ℝ) : ℂ) * ((hE.eigenvalues i : ℝ) : ℂ)) := by
        rw [map_sum]
    _ = ∑ i : n, (hE.eigenvalues i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hre1 : RCLike.re (((hE.eigenvalues i : ℝ) : ℂ)) = hE.eigenvalues i := by
        exact RCLike.ofReal_re _
      have ha : RCLike.re (((hE.eigenvalues i : ℝ) : ℂ) * ((hE.eigenvalues i : ℝ) : ℂ))
          = hE.eigenvalues i * hE.eigenvalues i :=
        Eq.trans
          (RCLike.re_ofReal_mul (hE.eigenvalues i) (((hE.eigenvalues i : ℝ) : ℂ)))
          (congrArg (fun z : ℝ => hE.eigenvalues i * z) hre1)
      rw [ha]
      exact (pow_two (hE.eigenvalues i)).symm

theorem card_bigE_le {n : Type} [Fintype n] [DecidableEq n] {E : Matrix n n ℂ}
    (hE : Matrix.IsHermitian E) {h : ℝ} (hpos : 0 < h) :
    ((Finset.univ.filter (fun i => h < |hE.eigenvalues i|)).card : ℝ)
      ≤ (∑ i : n, ∑ j : n, ‖E i j‖ ^ 2) / h ^ 2 := by
  have h1 : ((Finset.univ.filter (fun i => h < |hE.eigenvalues i|)).card : ℝ) * h ^ 2
      ≤ ∑ i : n, ∑ j : n, ‖E i j‖ ^ 2 := by
    rw [sum_sq_norm_entries hE]
    have hsub : ∑ i ∈ Finset.univ.filter (fun i => h < |hE.eigenvalues i|), (hE.eigenvalues i) ^ 2
        ≤ ∑ i : n, (hE.eigenvalues i) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (Finset.univ.filter (fun i => h < |hE.eigenvalues i|))) ?_
      intro i _ _
      exact sq_nonneg _
    have hterm : ∀ i ∈ Finset.univ.filter (fun i => h < |hE.eigenvalues i|),
        h ^ 2 ≤ (hE.eigenvalues i) ^ 2 := by
      intro i hi
      have hi2 : h < |hE.eigenvalues i| := (Finset.mem_filter.mp hi).2
      nlinarith [sq_abs (hE.eigenvalues i), abs_nonneg (hE.eigenvalues i)]
    have hc : ∑ _i ∈ Finset.univ.filter (fun i => h < |hE.eigenvalues i|), (h ^ 2 : ℝ)
        = ((Finset.univ.filter (fun i => h < |hE.eigenvalues i|)).card : ℝ) * h ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : ((Finset.univ.filter (fun i => h < |hE.eigenvalues i|)).card : ℝ) * h ^ 2
        ≤ ∑ i ∈ Finset.univ.filter (fun i => h < |hE.eigenvalues i|), (hE.eigenvalues i) ^ 2 := by
      rw [← hc]
      exact Finset.sum_le_sum hterm
    linarith
  exact (le_div_iff₀ (pow_pos hpos 2)).mpr h1

theorem card_eigenvalues_gt_perturb : ∀ {n : Type} [Fintype n] [DecidableEq n] (A E : Matrix n n ℂ)
    (hA : A.IsHermitian) (hAE : (A + E).IsHermitian) (t h : ℝ), 0 < h →
    (((Finset.univ.filter (fun i => t + h < hA.eigenvalues i)).card : ℝ)
        - (∑ i, ∑ j, ‖E i j‖ ^ 2) / h ^ 2
        ≤ ((Finset.univ.filter (fun i => t < hAE.eigenvalues i)).card : ℝ)) ∧
    (((Finset.univ.filter (fun i => t < hAE.eigenvalues i)).card : ℝ)
        ≤ ((Finset.univ.filter (fun i => t - h < hA.eigenvalues i)).card : ℝ)
          + (∑ i, ∑ j, ‖E i j‖ ^ 2) / h ^ 2) := by
  intro n _ _ A E hA hAE t h hpos
  have hE : Matrix.IsHermitian E := by
    have h1 : Matrix.conjTranspose (A + E) = A + E := hAE.eq
    have h2 : Matrix.conjTranspose A = A := hA.eq
    have h3 : E = A + E - A := by
      rw [add_comm A E, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    show Matrix.conjTranspose E = E
    rw [h3, Matrix.conjTranspose_sub, h1, h2]
  set SA_p : Finset n := Finset.univ.filter (fun i => t + h < hA.eigenvalues i)
  set SA_m : Finset n := Finset.univ.filter (fun i => t - h < hA.eigenvalues i)
  set SA_m' : Finset n := Finset.univ.filter (fun i => ¬ (t - h < hA.eigenvalues i))
  set SAE : Finset n := Finset.univ.filter (fun i => t < hAE.eigenvalues i)
  set SE : Finset n := Finset.univ.filter (fun i => h < |hE.eigenvalues i|)
  set SE' : Finset n := Finset.univ.filter (fun i => ¬ (h < |hE.eigenvalues i|))
  set V : Submodule ℂ (EuclideanSpace ℂ n) :=
    Vs hA.eigenvectorBasis SA_p ⊓ Vs hE.eigenvectorBasis SE'
  set W : Submodule ℂ (EuclideanSpace ℂ n) :=
    Vs hA.eigenvectorBasis SA_m' ⊓ Vs hE.eigenvectorBasis SE'
  have hadd : Matrix.toEuclideanLin (A + E)
      = Matrix.toEuclideanLin A + Matrix.toEuclideanLin E :=
    map_add Matrix.toEuclideanLin A E
  have hsum : ∀ x : EuclideanSpace ℂ n,
      RCLike.re (inner ℂ x (Matrix.toEuclideanLin (A + E) x))
      = RCLike.re (inner ℂ x (Matrix.toEuclideanLin A x))
          + RCLike.re (inner ℂ x (Matrix.toEuclideanLin E x)) := by
    intro x
    rw [hadd, LinearMap.add_apply, inner_add_right, map_add RCLike.re]
  have hVpos : ∀ x ∈ V, x ≠ 0 →
      t * ‖x‖ ^ 2 < RCLike.re (inner ℂ x (Matrix.toEuclideanLin (A + E) x)) := by
    intro x hxV hx0
    have hx1 : x ∈ Vs hA.eigenvectorBasis SA_p := (Submodule.mem_inf.mp hxV).1
    have hx2 : x ∈ Vs hE.eigenvectorBasis SE' := (Submodule.mem_inf.mp hxV).2
    have hAgt : (t + h) * ‖x‖ ^ 2 < RCLike.re (inner ℂ x (Matrix.toEuclideanLin A x)) := by
      apply re_inner_gt_of_mem_vs hA (t + h) ?_ hx1 hx0
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hEle : -h * ‖x‖ ^ 2 ≤ RCLike.re (inner ℂ x (Matrix.toEuclideanLin E x)) := by
      apply re_inner_ge_of_mem_vs hE (-h) ?_ hx2
      intro i hi
      have hi2 : ¬ (h < |hE.eigenvalues i|) := (Finset.mem_filter.mp hi).2
      have habs : |hE.eigenvalues i| ≤ h := le_of_not_gt hi2
      nlinarith [neg_abs_le (hE.eigenvalues i)]
    linarith [hsum x]
  have hcount1 : (Module.finrank ℂ V : ℝ) ≤ (SAE.card : ℝ) :=
    finrank_le_card_of_pos hAE t V hVpos
  have hdim1 : (SA_p.card : ℝ) - (SE.card : ℝ) ≤ Module.finrank ℂ V := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (Vs hA.eigenvectorBasis SA_p) (Vs hE.eigenvectorBasis SE')
    have h2 : Module.finrank ℂ
        (↥(Vs hA.eigenvectorBasis SA_p ⊔ Vs hE.eigenvectorBasis SE')) ≤ Fintype.card n := by
      rw [← finrank_euclideanSpace (𝕜 := ℂ) (ι := n)]
      exact Submodule.finrank_le _
    have h3 : Module.finrank ℂ (Vs hA.eigenvectorBasis SA_p) = SA_p.card :=
      finrank_vs hA.eigenvectorBasis SA_p
    have h4 : Module.finrank ℂ (Vs hE.eigenvectorBasis SE') = SE'.card :=
      finrank_vs hE.eigenvectorBasis SE'
    have h5 : SE.card + SE'.card = Fintype.card n :=
      card_filter_add_card_filter_neg (fun i => h < |hE.eigenvalues i|)
    have a1 : ((Module.finrank ℂ (↥(Vs hA.eigenvectorBasis SA_p ⊔ Vs hE.eigenvectorBasis SE')) : ℕ) : ℝ)
        + ((Module.finrank ℂ (↥V) : ℕ) : ℝ)
        = ((Module.finrank ℂ (Vs hA.eigenvectorBasis SA_p) : ℕ) : ℝ)
            + ((Module.finrank ℂ (Vs hE.eigenvectorBasis SE') : ℕ) : ℝ) := by
      exact_mod_cast h1
    have a2 : ((Module.finrank ℂ (↥(Vs hA.eigenvectorBasis SA_p ⊔ Vs hE.eigenvectorBasis SE')) : ℕ) : ℝ)
        ≤ (Fintype.card n : ℝ) := by exact_mod_cast h2
    have a3 : ((Module.finrank ℂ (Vs hA.eigenvectorBasis SA_p) : ℕ) : ℝ) = (SA_p.card : ℝ) := by
      exact_mod_cast h3
    have a4 : ((Module.finrank ℂ (Vs hE.eigenvectorBasis SE') : ℕ) : ℝ) = (SE'.card : ℝ) := by
      exact_mod_cast h4
    have a5 : (SE.card : ℝ) + (SE'.card : ℝ) = (Fintype.card n : ℝ) := by exact_mod_cast h5
    push_cast at a1 a2 a3 a4 a5 ⊢
    linarith
  have hbot2 : (Vs hAE.eigenvectorBasis SAE) ⊓ W = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    by_contra hx0
    have hx1 : x ∈ Vs hAE.eigenvectorBasis SAE := (Submodule.mem_inf.mp hx).1
    have hxW : x ∈ W := (Submodule.mem_inf.mp hx).2
    have hAEgt : t * ‖x‖ ^ 2 < RCLike.re (inner ℂ x (Matrix.toEuclideanLin (A + E) x)) := by
      apply re_inner_gt_of_mem_vs hAE t ?_ hx1 hx0
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hAle : RCLike.re (inner ℂ x (Matrix.toEuclideanLin A x)) ≤ (t - h) * ‖x‖ ^ 2 := by
      apply re_inner_le_of_mem_vs hA (t - h) ?_ (Submodule.mem_inf.mp hxW).1
      intro i hi
      exact le_of_not_gt (Finset.mem_filter.mp hi).2
    have hEle : RCLike.re (inner ℂ x (Matrix.toEuclideanLin E x)) ≤ h * ‖x‖ ^ 2 := by
      apply re_inner_le_of_mem_vs hE h ?_ (Submodule.mem_inf.mp hxW).2
      intro i hi
      have hi2 : ¬ (h < |hE.eigenvalues i|) := (Finset.mem_filter.mp hi).2
      exact le_trans (le_abs_self (hE.eigenvalues i)) (le_of_not_gt hi2)
    linarith [hsum x]
  have hk2 : (SAE.card : ℝ) ≤ (SA_m.card : ℝ) + (SE.card : ℝ) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Vs hAE.eigenvectorBasis SAE) W
    have h2 : Module.finrank ℂ (↥(Vs hAE.eigenvectorBasis SAE ⊔ W)) ≤ Fintype.card n := by
      rw [← finrank_euclideanSpace (𝕜 := ℂ) (ι := n)]
      exact Submodule.finrank_le _
    have h3 : Module.finrank ℂ (Vs hAE.eigenvectorBasis SAE) = SAE.card :=
      finrank_vs hAE.eigenvectorBasis SAE
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq
      (Vs hA.eigenvectorBasis SA_m') (Vs hE.eigenvectorBasis SE')
    have h5 : Module.finrank ℂ
        (↥(Vs hA.eigenvectorBasis SA_m' ⊔ Vs hE.eigenvectorBasis SE')) ≤ Fintype.card n := by
      rw [← finrank_euclideanSpace (𝕜 := ℂ) (ι := n)]
      exact Submodule.finrank_le _
    have h6 : Module.finrank ℂ (Vs hA.eigenvectorBasis SA_m') = SA_m'.card :=
      finrank_vs hA.eigenvectorBasis SA_m'
    have h7 : Module.finrank ℂ (Vs hE.eigenvectorBasis SE') = SE'.card :=
      finrank_vs hE.eigenvectorBasis SE'
    have h8 : SA_m.card + SA_m'.card = Fintype.card n :=
      card_filter_add_card_filter_neg (fun i => t - h < hA.eigenvalues i)
    have h9 : SE.card + SE'.card = Fintype.card n :=
      card_filter_add_card_filter_neg (fun i => h < |hE.eigenvalues i|)
    have h10 : Module.finrank ℂ W
        = Module.finrank ℂ (↥(Vs hA.eigenvectorBasis SA_m' ⊓ Vs hE.eigenvectorBasis SE')) := rfl
    have h11 : Module.finrank ℂ (↥(Vs hAE.eigenvectorBasis SAE ⊓ W)) = 0 := by
      rw [hbot2, finrank_bot]
    have a1 : ((Module.finrank ℂ (↥(Vs hAE.eigenvectorBasis SAE ⊔ W)) : ℕ) : ℝ)
        + ((Module.finrank ℂ (↥(Vs hAE.eigenvectorBasis SAE ⊓ W)) : ℕ) : ℝ)
        = ((Module.finrank ℂ (Vs hAE.eigenvectorBasis SAE) : ℕ) : ℝ)
            + ((Module.finrank ℂ (↥W) : ℕ) : ℝ) := by exact_mod_cast h1
    have a2 : ((Module.finrank ℂ (↥(Vs hAE.eigenvectorBasis SAE ⊔ W)) : ℕ) : ℝ)
        ≤ (Fintype.card n : ℝ) := by exact_mod_cast h2
    have a3 : ((Module.finrank ℂ (Vs hAE.eigenvectorBasis SAE) : ℕ) : ℝ) = (SAE.card : ℝ) := by
      exact_mod_cast h3
    have a4 : ((Module.finrank ℂ (↥(Vs hA.eigenvectorBasis SA_m' ⊔ Vs hE.eigenvectorBasis SE')) : ℕ) : ℝ)
        + ((Module.finrank ℂ (↥(Vs hA.eigenvectorBasis SA_m' ⊓ Vs hE.eigenvectorBasis SE')) : ℕ) : ℝ)
        = ((Module.finrank ℂ (Vs hA.eigenvectorBasis SA_m') : ℕ) : ℝ)
            + ((Module.finrank ℂ (Vs hE.eigenvectorBasis SE') : ℕ) : ℝ) := by exact_mod_cast h4
    have a5 : ((Module.finrank ℂ (↥(Vs hA.eigenvectorBasis SA_m' ⊔ Vs hE.eigenvectorBasis SE')) : ℕ) : ℝ)
        ≤ (Fintype.card n : ℝ) := by exact_mod_cast h5
    have a6 : ((Module.finrank ℂ (Vs hA.eigenvectorBasis SA_m') : ℕ) : ℝ) = (SA_m'.card : ℝ) := by
      exact_mod_cast h6
    have a7 : ((Module.finrank ℂ (Vs hE.eigenvectorBasis SE') : ℕ) : ℝ) = (SE'.card : ℝ) := by
      exact_mod_cast h7
    have a8 : (SA_m.card : ℝ) + (SA_m'.card : ℝ) = (Fintype.card n : ℝ) := by exact_mod_cast h8
    have a9 : (SE.card : ℝ) + (SE'.card : ℝ) = (Fintype.card n : ℝ) := by exact_mod_cast h9
    have a10 : ((Module.finrank ℂ (↥W) : ℕ) : ℝ)
        = ((Module.finrank ℂ (↥(Vs hA.eigenvectorBasis SA_m' ⊓ Vs hE.eigenvectorBasis SE')) : ℕ) : ℝ) :=
      by exact_mod_cast h10
    have a11 : ((Module.finrank ℂ (↥(Vs hAE.eigenvectorBasis SAE ⊓ W)) : ℕ) : ℝ) = 0 := by
      exact_mod_cast h11
    push_cast at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ⊢
    linarith
  have hr : (SE.card : ℝ) ≤ (∑ i, ∑ j, ‖E i j‖ ^ 2) / h ^ 2 := card_bigE_le hE hpos
  constructor
  · linarith [hdim1, hcount1, hr]
  · linarith [hk2, hr]

end SphereLib.Spectral
