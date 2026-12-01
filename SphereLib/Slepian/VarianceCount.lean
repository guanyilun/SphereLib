import Mathlib

/-!
# Plunge count bounded by the variance

For a Hermitian matrix `A` with spectrum in `[0,1]`, the number of eigenvalues in the plunge region `(ε, 1-ε)` times
`ε(1-ε)` is at most `Re tr (A - A²)`.  Along the way: `tr (A²) = Σ λᵢ²` and `Re tr (A - A²) = Σ λᵢ (1 - λᵢ)`.

Proof by MiMo (agent job sphlean_cal, item L2, 2026-11-30), checked by `lean_judge.py`.
-/

namespace SphereLib.Slepian

theorem trace_mul_self_eq_sum_eigenvalues_sq (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    Matrix.trace (A * A) = ∑ i : n, (hA.eigenvalues i : ℂ) ^ 2 := by
  have hVU : ∀ X : Matrix n n ℂ,
      (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * ((hA.eigenvectorUnitary : Matrix n n ℂ) * X)
        = X := by
    intro X
    rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul]
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hVU]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, Unitary.coe_star_mul_self, mul_one]
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Function.comp_apply, pow_two]
  rfl

theorem re_trace_sub_mul_self_eq_sum (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (Matrix.trace (A - A * A)).re = ∑ i : n, hA.eigenvalues i * (1 - hA.eigenvalues i) := by
  rw [Matrix.trace_sub, Matrix.IsHermitian.trace_eq_sum_eigenvalues (A := A) hA, trace_mul_self_eq_sum_eigenvalues_sq n A hA]
  rw [← Finset.sum_sub_distrib]
  simp only [← Complex.ofReal_pow]
  simp [pow_two, mul_sub, mul_one]

theorem plunge_card_mul_le_variance : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (ε : ℝ), 0 < ε → ε < 1 / 2 →
    (∀ i, 0 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1) →
    ((Finset.univ.filter (fun i => ε < hA.eigenvalues i ∧ hA.eigenvalues i < 1 - ε)).card : ℝ)
        * (ε * (1 - ε)) ≤ (Matrix.trace (A - A * A)).re := by
  intro n _ _ A hA ε hε0 hε12 hbound
  have key := re_trace_sub_mul_self_eq_sum n A hA
  rw [key]
  set S : Finset n := Finset.univ.filter
    (fun i => ε < hA.eigenvalues i ∧ hA.eigenvalues i < 1 - ε) with hS
  have hbelow : ∀ i ∈ S, ε * (1 - ε) ≤ hA.eigenvalues i * (1 - hA.eigenvalues i) := by
    intro i hi
    obtain ⟨_, hi1, hi2⟩ := Finset.mem_filter.mp hi
    have h1 : (0 : ℝ) ≤ hA.eigenvalues i - ε := by linarith
    have h2 : (0 : ℝ) ≤ 1 - ε - hA.eigenvalues i := by linarith
    have h3 : hA.eigenvalues i * (1 - hA.eigenvalues i) - ε * (1 - ε)
        = (hA.eigenvalues i - ε) * (1 - ε - hA.eigenvalues i) := by ring
    rw [← sub_nonneg, h3]
    exact mul_nonneg h1 h2
  have hnonneg : ∀ i ∈ (Finset.univ : Finset n), i ∉ S →
      0 ≤ hA.eigenvalues i * (1 - hA.eigenvalues i) := by
    intro i _ _
    exact mul_nonneg (hbound i).1 (sub_nonneg.mpr (hbound i).2)
  have hsum1 : ∑ i ∈ S, hA.eigenvalues i * (1 - hA.eigenvalues i)
      ≤ ∑ i : n, hA.eigenvalues i * (1 - hA.eigenvalues i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) hnonneg
  have hsum2 : (S.card : ℝ) * (ε * (1 - ε))
      ≤ ∑ i ∈ S, hA.eigenvalues i * (1 - hA.eigenvalues i) := by
    calc (S.card : ℝ) * (ε * (1 - ε)) = ∑ _i ∈ S, ε * (1 - ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, hA.eigenvalues i * (1 - hA.eigenvalues i) :=
          Finset.sum_le_sum hbelow
  exact le_trans hsum2 hsum1

end SphereLib.Slepian
