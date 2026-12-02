import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Slepian.Internal.TotalVariance.Orthonormal
import SphereLib.Slepian.Internal.TotalVariance.BlockCross

/-! The proof of `KernelForm`. -/

namespace SphereLib.Slepian.Internal.KernelForm.Proof

-- KFORM_whole: symMoment = cycMoment of the cap kernel
-- Part I: matrix spectral lemmas

lemma kform_conj_pow (ι : Type) [Fintype ι] [DecidableEq ι] (U M : Matrix ι ι ℂ)
    (hU : star U * U = 1) (hU' : U * star U = 1) (k : ℕ) :
    (U * M * star U) ^ k = U * M ^ k * star U := by
  have hvu : ∀ X : Matrix ι ι ℂ, star U * (U * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, hU, one_mul]
  induction k with
  | zero => simp [hU']
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [Matrix.mul_assoc, hvu]
    have h2 : M ^ k * (M * star U) = M ^ (k + 1) * star U := by
      rw [← Matrix.mul_assoc, ← pow_succ]
    rw [h2]

lemma kform_trace_conj_pow (ι : Type) [Fintype ι] [DecidableEq ι] (U M : Matrix ι ι ℂ)
    (hU : star U * U = 1) (hU' : U * star U = 1) (k : ℕ) :
    Matrix.trace ((U * M * star U) ^ k) = Matrix.trace (M ^ k) := by
  rw [kform_conj_pow ι U M hU hU' k, Matrix.trace_mul_cycle, hU, one_mul]

lemma kform_trace_sub_pow (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (k : ℕ) :
    Matrix.trace ((A - A * A) ^ k)
      = ∑ i : ι, (((hA.eigenvalues i) * (1 - hA.eigenvalues i) : ℝ) : ℂ) ^ k := by
  classical
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hUe
  set Dl : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) with hDle
  have hu1 : star U * U = 1 := by
    rw [hUe]; exact Unitary.coe_star_mul_self _
  have hu2 : U * star U = 1 := by
    rw [hUe]; exact Unitary.coe_mul_star_self _
  have hvu : ∀ X : Matrix ι ι ℂ, star U * (U * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, hu1, one_mul]
  have hspec : A = U * Dl * star U := by
    rw [hUe, hDle]
    exact hA.spectral_theorem
  have hmul : (U * Dl * star U) * (U * Dl * star U) = U * (Dl * Dl) * star U := by
    simp only [Matrix.mul_assoc, hvu]
  have hsub : A - A * A = U * (Dl - Dl * Dl) * star U := by
    rw [hspec, hmul]
    simp only [mul_sub, sub_mul]
  rw [hsub, kform_trace_conj_pow ι U (Dl - Dl * Dl) hu1 hu2 k]
  have hd : Dl - Dl * Dl
      = Matrix.diagonal (fun i => (((hA.eigenvalues i) * (1 - hA.eigenvalues i) : ℝ) : ℂ)) := by
    rw [hDle, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [mul_sub, mul_one]
    · simp [Matrix.diagonal_apply_ne _ h, h]
  rw [hd, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp [Pi.pow_apply]

-- Part III: algebraic expansion of the cyclic product

lemma kform_expand_alg (n N : ℕ) (P : Fin N → ℝ → ℝ) (x y : Fin n → ℝ) :
    (∏ i : Fin n, (∑ c : Fin N, P c (x i) * P c (y i)) *
        (∑ c : Fin N, P c (x i) * P c (y (finRotate n i))))
      = ∑ a : Fin n → Fin N, ∑ b : Fin n → Fin N,
          (∏ i : Fin n, P (a i) (x i) * P (b i) (x i)) *
          (∏ i : Fin n, P (a i) (y i) * P (b i) (y (finRotate n i))) := by
  classical
  rw [Finset.prod_mul_distrib]
  have h1 : (∏ i : Fin n, ∑ c : Fin N, P c (x i) * P c (y i))
      = ∑ a : Fin n → Fin N, ∏ i : Fin n, P (a i) (x i) * P (a i) (y i) :=
    Fintype.prod_sum (fun (i : Fin n) (c : Fin N) => P c (x i) * P c (y i))
  have h2 : (∏ i : Fin n, ∑ c : Fin N, P c (x i) * P c (y (finRotate n i)))
      = ∑ b : Fin n → Fin N, ∏ i : Fin n, P (b i) (x i) * P (b i) (y (finRotate n i)) :=
    Fintype.prod_sum (fun (i : Fin n) (c : Fin N) => P c (x i) * P c (y (finRotate n i)))
  rw [h1, h2, Finset.sum_mul_sum]
  congr 1 with a
  congr 1 with b
  simp only [Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

lemma kform_y_reindex (n N : ℕ) (a b : Fin n → Fin N) (P : Fin N → ℝ → ℝ) (y : Fin n → ℝ) :
    (∏ i : Fin n, P (a i) (y i) * P (b i) (y (finRotate n i)))
      = ∏ i : Fin n, P (a i) (y i) * P (b ((finRotate n).symm i)) (y i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h : (∏ i : Fin n, P (b i) (y (finRotate n i)))
      = ∏ i : Fin n, P (b ((finRotate n).symm i)) (y i) := by
    have hswap : ∀ i : Fin n, P (b i) (y (finRotate n i))
        = P (b ((finRotate n).symm ((finRotate n) i))) (y ((finRotate n) i)) := by
      intro i
      rw [Equiv.symm_apply_apply]
    calc (∏ i : Fin n, P (b i) (y (finRotate n i)))
        = ∏ i : Fin n, P (b ((finRotate n).symm ((finRotate n) i))) (y ((finRotate n) i)) :=
          Finset.prod_congr rfl (fun i _ => hswap i)
      _ = ∏ i : Fin n, P (b ((finRotate n).symm i)) (y i) :=
          Equiv.prod_comp (finRotate n) (fun j : Fin n => P (b ((finRotate n).symm j)) (y j))
  rw [h]

lemma kform_reindex_integrals (n N : ℕ) (a b : Fin n → Fin N) (P : Fin N → ℝ → ℝ) (c : ℝ) :
    (∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (a i) t * P (b ((finRotate n).symm i)) t)
      = ∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (b i) t * P (a (finRotate n i)) t := by
  have h1 : (∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (a i) t * P (b ((finRotate n).symm i)) t)
      = ∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (b ((finRotate n).symm i)) t * P (a i) t := by
    congr 1 with i
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t _ => mul_comm _ _)
  have hswap : ∀ i : Fin n,
      (∫ t in Set.Ioo (-1) c, P (b ((finRotate n).symm ((finRotate n) i))) t * P (a ((finRotate n) i)) t)
        = ∫ t in Set.Ioo (-1) c, P (b i) t * P (a (finRotate n i)) t := by
    intro i
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
    rw [Equiv.symm_apply_apply]
  have h2 : (∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (b ((finRotate n).symm i)) t * P (a i) t)
      = ∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (b i) t * P (a (finRotate n i)) t := by
    calc (∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (b ((finRotate n).symm i)) t * P (a i) t)
        = ∏ i : Fin n,
            ∫ t in Set.Ioo (-1) c, P (b ((finRotate n).symm ((finRotate n) i))) t * P (a ((finRotate n) i)) t :=
          (Equiv.prod_comp (finRotate n)
            (fun j : Fin n => ∫ t in Set.Ioo (-1) c, P (b ((finRotate n).symm j)) t * P (a j) t)).symm
      _ = ∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (b i) t * P (a (finRotate n i)) t :=
          Finset.prod_congr rfl (fun i _ => hswap i)
  rw [h1, h2]

-- Part IV: integrability of coordinate products

lemma kform_integrable_pi_prod (n N : ℕ) (q r : Fin n → Fin N) (P : Fin N → ℝ → ℝ)
    (hP : ∀ i, Continuous (P i)) (lo hi : ℝ) :
    MeasureTheory.Integrable (fun x : Fin n → ℝ =>
      ∏ i : Fin n, (Set.Ioo lo hi).indicator (fun t : ℝ => P (q i) t * P (r i) t) (x i)) := by
  refine (MeasureTheory.Integrable.fintype_prod (𝕜 := ℝ) (E := ℝ)
      (f := fun (i : Fin n) (t : ℝ) => (Set.Ioo lo hi).indicator (fun u : ℝ => P (q i) u * P (r i) u) t)
      (μ := fun _ : Fin n => (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (fun i => ?_))
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => P (q i) t * P (r i) t) (Set.Ioo lo hi) :=
    ((hP (q i)).mul (hP (r i))).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  exact h1.integrable_indicator measurableSet_Ioo

lemma kform_term_eval (n N : ℕ) (a b : Fin n → Fin N) (P : Fin N → ℝ → ℝ) (c : ℝ) :
    (∫ w : (Fin n → ℝ) × (Fin n → ℝ),
        (∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
        (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i)))
      = (∏ i : Fin n, ∫ t in Set.Ioo c 1, P (a i) t * P (b i) t) *
        (∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (b i) t * P (a (finRotate n i)) t) := by
  have hp := MeasureTheory.integral_prod_mul (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
      (fun x : Fin n → ℝ => ∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (x i))
      (fun y : Fin n → ℝ => ∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (y i))
  have hLHS : (∫ w : (Fin n → ℝ) × (Fin n → ℝ),
        (∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
        (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i)))
      = ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        (∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (z.1 i)) *
        (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (z.2 i))
          ∂(MeasureTheory.volume.prod MeasureTheory.volume) := rfl
  rw [hLHS, hp]
  have hx : (∫ (x : Fin n → ℝ),
        ∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (x i))
      = ∏ i : Fin n, ∫ t in Set.Ioo c 1, P (a i) t * P (b i) t := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun (i : Fin n) (t : ℝ) => (Set.Ioo c 1).indicator (fun u : ℝ => P (a i) u * P (b i) u) t)]
    congr 1 with i
    have h1 : (∫ (t : ℝ), (Set.Ioo c 1).indicator (fun u : ℝ => P (a i) u * P (b i) u) t)
        = ∫ t in Set.Ioo c 1, (Set.Ioo c 1).indicator (fun u : ℝ => P (a i) u * P (b i) u) t :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht => Set.indicator_of_notMem ht _)).symm
    have h2 : (∫ t in Set.Ioo c 1, (Set.Ioo c 1).indicator (fun u : ℝ => P (a i) u * P (b i) u) t)
        = ∫ t in Set.Ioo c 1, P (a i) t * P (b i) t :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => Set.indicator_of_mem ht _)
    rw [h1, h2]
  have hy : (∫ (y : Fin n → ℝ),
        ∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (y i))
      = ∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (a i) t * P (b ((finRotate n).symm i)) t := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun (i : Fin n) (t : ℝ) => (Set.Ioo (-1) c).indicator (fun u : ℝ => P (a i) u * P (b ((finRotate n).symm i)) u) t)]
    congr 1 with i
    have h1 : (∫ (t : ℝ), (Set.Ioo (-1) c).indicator (fun u : ℝ => P (a i) u * P (b ((finRotate n).symm i)) u) t)
        = ∫ t in Set.Ioo (-1) c, (Set.Ioo (-1) c).indicator (fun u : ℝ => P (a i) u * P (b ((finRotate n).symm i)) u) t :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht => Set.indicator_of_notMem ht _)).symm
    have h2 : (∫ t in Set.Ioo (-1) c, (Set.Ioo (-1) c).indicator (fun u : ℝ => P (a i) u * P (b ((finRotate n).symm i)) u) t)
        = ∫ t in Set.Ioo (-1) c, P (a i) t * P (b ((finRotate n).symm i)) t :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => Set.indicator_of_mem ht _)
    rw [h1, h2]
  rw [hx, hy]
  rw [kform_reindex_integrals n N a b P c]


lemma kform_integrable_pair (n N : ℕ) (a b : Fin n → Fin N) (P : Fin N → ℝ → ℝ)
    (hP : ∀ i, Continuous (P i)) (c : ℝ) :
    MeasureTheory.Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
        (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i)))) := by
  have h := MeasureTheory.Integrable.mul_prod
      (kform_integrable_pi_prod n N a b P hP c 1)
      (kform_integrable_pi_prod n N a (fun i => b ((finRotate n).symm i)) P hP (-1) c)
  exact h

lemma kform_cycMoment_expand (n N : ℕ) (c : ℝ) (P : Fin N → ℝ → ℝ) (hP : ∀ i, Continuous (P i)) :
    SphereLib.Analysis.cycMoment n (Set.Ioo c 1) (Set.Ioo (-1) c) (fun x y => ∑ i : Fin N, P i x * P i y)
      = ∑ a : Fin n → Fin N, ∑ b : Fin n → Fin N,
          (∏ i : Fin n, ∫ t in Set.Ioo c 1, P (a i) t * P (b i) t) *
          (∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (b i) t * P (a (finRotate n i)) t) := by
  classical
  have hagree : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
      w ∈ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo c 1)) ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1) c)) →
      (∏ i : Fin n, (fun x y => ∑ j : Fin N, P j x * P j y) (w.1 i) (w.2 i) *
          (fun x y => ∑ j : Fin N, P j x * P j y) (w.1 i) (w.2 (finRotate n i)))
        = ∑ a : Fin n → Fin N, ∑ b : Fin n → Fin N,
          ((∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
            (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i))) := by
    intro w hw
    rw [kform_expand_alg n N P w.1 w.2]
    congr 1 with a
    congr 1 with b
    rw [kform_y_reindex n N a b P w.2]
    congr 1
    · congr 1 with i
      have hi : w.1 i ∈ Set.Ioo c 1 := by
        have h1 : w.1 ∈ Set.pi Set.univ (fun _ : Fin n => Set.Ioo c 1) := hw.1
        have h2 : ∀ j : Fin n, w.1 j ∈ Set.Ioo c 1 := by
          intro j
          simpa [Set.mem_pi, Set.mem_univ] using h1 j
        exact h2 i
      rw [Set.indicator_of_mem hi]
    · congr 1 with i
      have hi : w.2 i ∈ Set.Ioo (-1) c := by
        have h1 : w.2 ∈ Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1) c) := hw.2
        have h2 : ∀ j : Fin n, w.2 j ∈ Set.Ioo (-1) c := by
          intro j
          simpa [Set.mem_pi, Set.mem_univ] using h1 j
        exact h2 i
      rw [Set.indicator_of_mem hi]
  have hzero : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
      ¬ w ∈ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo c 1)) ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1) c)) →
      (∑ a : Fin n → Fin N, ∑ b : Fin n → Fin N,
          ((∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
            (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i)))) = 0 := by
    intro w hw
    rw [Set.mem_prod, not_and_or] at hw
    cases hw with
    | inl h =>
      have h1 : ∃ i : Fin n, w.1 i ∉ Set.Ioo c 1 := by
        simp only [Set.mem_pi, Set.mem_univ] at h
        obtain ⟨i, hi⟩ := not_forall.mp h
        exact ⟨i, fun hh => hi (fun _ => hh)⟩
      obtain ⟨i, hi⟩ := h1
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      apply mul_eq_zero_of_left
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    | inr h =>
      have h1 : ∃ i : Fin n, w.2 i ∉ Set.Ioo (-1) c := by
        simp only [Set.mem_pi, Set.mem_univ] at h
        obtain ⟨i, hi⟩ := not_forall.mp h
        exact ⟨i, fun hh => hi (fun _ => hh)⟩
      obtain ⟨i, hi⟩ := h1
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  have hIntSum : ∀ (a : Fin n → Fin N),
      MeasureTheory.Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ b : Fin n → Fin N,
          ((∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
            (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i)))) := by
    intro a
    refine MeasureTheory.integrable_finsetSum Finset.univ (fun b _ => kform_integrable_pair n N a b P hP c)
  calc SphereLib.Analysis.cycMoment n (Set.Ioo c 1) (Set.Ioo (-1) c) (fun x y => ∑ i : Fin N, P i x * P i y)
      = ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo c 1)) ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1) c)),
          ∏ i : Fin n, (fun x y => ∑ j : Fin N, P j x * P j y) (w.1 i) (w.2 i) *
            (fun x y => ∑ j : Fin N, P j x * P j y) (w.1 i) (w.2 (finRotate n i)) := rfl
    _ = ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo c 1)) ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1) c)),
          ∑ a : Fin n → Fin N, ∑ b : Fin n → Fin N,
          ((∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
            (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i))) :=
        MeasureTheory.setIntegral_congr_fun
          (MeasurableSet.prod (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioo))
            (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioo))) hagree
    _ = ∫ w : (Fin n → ℝ) × (Fin n → ℝ),
          ∑ a : Fin n → Fin N, ∑ b : Fin n → Fin N,
          ((∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
            (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i))) :=
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = ∑ a : Fin n → Fin N, ∫ w : (Fin n → ℝ) × (Fin n → ℝ),
          ∑ b : Fin n → Fin N,
          ((∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
            (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i))) := by
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun a _ => hIntSum a)]
    _ = ∑ a : Fin n → Fin N, ∑ b : Fin n → Fin N, ∫ w : (Fin n → ℝ) × (Fin n → ℝ),
          ((∏ i : Fin n, (Set.Ioo c 1).indicator (fun t : ℝ => P (a i) t * P (b i) t) (w.1 i)) *
            (∏ i : Fin n, (Set.Ioo (-1) c).indicator (fun t : ℝ => P (a i) t * P (b ((finRotate n).symm i)) t) (w.2 i))) := by
        congr 1 with a
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun b _ => kform_integrable_pair n N a b P hP c)]
    _ = ∑ a : Fin n → Fin N, ∑ b : Fin n → Fin N,
          (∏ i : Fin n, ∫ t in Set.Ioo c 1, P (a i) t * P (b i) t) *
          (∏ i : Fin n, ∫ t in Set.Ioo (-1) c, P (b i) t * P (a (finRotate n i)) t) := by
        congr 1 with a
        congr 1 with b
        exact kform_term_eval n N a b P c


-- Part V: interval vs set integrals, Gram splitting, matrix entries

lemma kform_interval_eq_set (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∫ x in a..b, f x = ∫ t in Set.Ioo a b, f t := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma kform_gram_split (N : ℕ) (P : Fin N → ℝ → ℝ) (hP : ∀ i, Continuous (P i)) (c : ℝ)
    (horth : ∀ i j : Fin N, (∫ x in (-1 : ℝ)..1, P i x * P j x) = if i = j then 1 else 0)
    (i j : Fin N) :
    (∫ x in (-1 : ℝ)..c, P i x * P j x) + (∫ x in c..1, P i x * P j x) = if i = j then 1 else 0 := by
  have h1 : IntervalIntegrable (fun x : ℝ => P i x * P j x) MeasureTheory.volume (-1 : ℝ) c :=
    ((hP i).mul (hP j)).intervalIntegrable (-1 : ℝ) c
  have h2 : IntervalIntegrable (fun x : ℝ => P i x * P j x) MeasureTheory.volume c 1 :=
    ((hP i).mul (hP j)).intervalIntegrable c 1
  have hadd : (∫ x in (-1 : ℝ)..c, P i x * P j x) + (∫ x in c..1, P i x * P j x)
      = ∫ x in (-1 : ℝ)..1, P i x * P j x :=
    intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [hadd, horth]

lemma kform_sub_entry {N : ℕ} (d e : Fin N → Fin N → ℝ) (Dm : Matrix (Fin N) (Fin N) ℂ)
    (hD : ∀ i j, Dm i j = ((d i j : ℝ) : ℂ))
    (hsum : ∀ i j, e i j + d i j = if i = j then 1 else 0) (i j : Fin N) :
    ((1 : Matrix (Fin N) (Fin N) ℂ) - Dm) i j = ((e i j : ℝ) : ℂ) := by
  rw [Matrix.sub_apply, Matrix.one_apply, hD i j]
  have he : e i j = (if i = j then (1 : ℝ) else 0) - d i j := by
    rw [← hsum i j]; ring
  rw [he]
  by_cases hq : i = j
  · rw [if_pos hq, if_pos hq]
    push_cast
    ring
  · rw [if_neg hq, if_neg hq]
    push_cast
    ring

-- Sum over words by exposing their first letter.
lemma kform_sum_cons {ι R : Type*} [Fintype ι] [AddCommMonoid R] (k : ℕ)
    (f : (Fin (k + 1) → ι) → R) :
    (∑ w : Fin (k + 1) → ι, f w) = ∑ a : ι, ∑ w : Fin k → ι, f (Fin.cons a w) := by
  classical
  let E := Fin.consEquiv (fun _ : Fin (k + 1) => ι)
  calc
    (∑ w : Fin (k + 1) → ι, f w) = ∑ v : ι × (Fin k → ι), f (E v) :=
      (Equiv.sum_comp E f).symm
    _ = ∑ a : ι, ∑ w : Fin k → ι, f (Fin.cons a w) := by
      rw [Fintype.sum_prod_type]
      rfl

-- The word stores the interior vertices; the endpoints are fixed parameters.
lemma kform_walk {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (M : Matrix ι ι R) (k : ℕ) (a b : ι) :
    (M ^ (k + 1)) a b = ∑ w : Fin k → ι,
      ∏ j : Fin (k + 1), M (@Fin.cons k (fun _ => ι) a w j) (@Fin.snoc k (fun _ => ι) w b j) := by
  classical
  induction k generalizing a b with
  | zero =>
      change (M ^ 1) a b = ∑ w : Fin 0 → ι, ∏ j : Fin 1,
        M (@Fin.cons 0 (fun _ => ι) a w j) (@Fin.snoc 0 (fun _ => ι) w b j)
      rw [pow_one, Fintype.sum_unique, Fin.prod_univ_castSucc]
      have h : Fin.last 0 = (0 : Fin 1) := rfl
      simp only [Fintype.prod_empty, one_mul, h, Fin.cons_zero]
      rw [← h, Fin.snoc_last]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply, kform_sum_cons]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [ih x b, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← Fin.cons_snoc_eq_snoc_cons]
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

theorem kform_trace_cyclic {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (n : ℕ)
    (hn : 1 ≤ n) :
    Matrix.trace (M ^ n) = ∑ w : Fin n → ι, ∏ i : Fin n, M (w i) (w (finRotate n i)) := by
  cases n with
  | zero => omega
  | succ k =>
      rw [Matrix.trace, kform_sum_cons]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Matrix.diag_apply, kform_walk]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Fin.snoc_eq_cons_rotate]

lemma kform_matrix_match {N : ℕ} (d e : Fin N → Fin N → ℂ) (Dm Em : Matrix (Fin N) (Fin N) ℂ)
    (hD : ∀ i j, Dm i j = d i j) (hE : ∀ i j, Em i j = e i j) (n : ℕ)
    (htr : Matrix.trace ((Dm * Em) ^ n)
      = ∑ w : Fin n → Fin N, ∏ i : Fin n, (Dm * Em) (w i) (w (finRotate n i))) :
    Matrix.trace ((Dm * Em) ^ n)
      = ∑ a : Fin n → Fin N, ∑ b : Fin n → Fin N,
          (∏ i : Fin n, d (a i) (b i)) * (∏ i : Fin n, e (b i) (a (finRotate n i))) := by
  rw [htr]
  congr 1 with w
  have hmid : (∏ i : Fin n, (Dm * Em) (w i) (w (finRotate n i)))
      = ∏ i : Fin n, ∑ k : Fin N, d (w i) k * e k (w (finRotate n i)) := by
    apply Finset.prod_congr rfl
    intro i _
    have h1 : (Dm * Em) (w i) (w (finRotate n i))
        = ∑ k : Fin N, Dm (w i) k * Em k (w (finRotate n i)) := by
      rw [Matrix.mul_apply]
    rw [h1]
    congr 1 with k
    rw [hD, hE]
  have hsum := Fintype.prod_sum
    (fun (i : Fin n) (k : Fin N) => d (w i) k * e k (w (finRotate n i)))
  rw [hmid, hsum]
  congr 1 with b
  rw [Finset.prod_mul_distrib]



-- Part VI: assembly

noncomputable def kformP (L m : ℕ) : Fin (L + 1 - m) → ℝ → ℝ :=
  fun i x => SphereLib.Slepian.assocLegendreN (m + i) m x

lemma kform_orth (L m : ℕ) (i j : Fin (L + 1 - m)) :
    (∫ x in (-1 : ℝ)..1, kformP L m i x * kformP L m j x) = if i = j then 1 else 0 := by
  have h := SphereLib.Slepian.Internal.TotalVariance.Orthonormal.main (m + i) (m + j) m (by omega) (by omega)
  have hij : (m + (i : ℕ) = m + (j : ℕ)) ↔ (i = j) := by
    rw [Nat.add_left_cancel_iff, Fin.val_injective.eq_iff]
  have h' : (∫ x in (-1 : ℝ)..1, kformP L m i x * kformP L m j x)
      = if m + (i : ℕ) = m + (j : ℕ) then 1 else 0 := h
  rw [h']
  by_cases hq : i = j
  · rw [if_pos (hij.mpr hq), if_pos hq]
  · rw [if_neg (fun hh => hq (hij.mp hh)), if_neg hq]

lemma kform_entry_cap (Θ : ℝ) (L m : ℕ) (i j : Fin (L + 1 - m)) :
    SphereLib.Slepian.capBlock Θ L m i j
      = ((∫ t in Set.Ioo (Real.cos Θ) 1, kformP L m i t * kformP L m j t : ℝ) : ℂ) := by
  show ((∫ x in Real.cos Θ..1, SphereLib.Slepian.assocLegendreN (m + i) m x *
      SphereLib.Slepian.assocLegendreN (m + j) m x : ℝ) : ℂ) = _
  rw [kform_interval_eq_set (fun x => SphereLib.Slepian.assocLegendreN (m + i) m x *
      SphereLib.Slepian.assocLegendreN (m + j) m x) (Real.cos Θ) 1 (Real.cos_le_one Θ)]
  rfl

lemma kform_entry_compl (Θ : ℝ) (L m : ℕ) (i j : Fin (L + 1 - m)) :
    ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ L m) i j
      = ((∫ t in Set.Ioo (-1) (Real.cos Θ), kformP L m i t * kformP L m j t : ℝ) : ℂ) := by
  have hsub := kform_sub_entry
      (fun i j : Fin (L + 1 - m) => ∫ x in Real.cos Θ..1, kformP L m i x * kformP L m j x)
      (fun i j : Fin (L + 1 - m) => ∫ x in (-1 : ℝ)..Real.cos Θ, kformP L m i x * kformP L m j x)
      (SphereLib.Slepian.capBlock Θ L m)
      (fun i j => rfl)
      (fun i j => kform_gram_split (L + 1 - m) (kformP L m)
        (fun k => SphereLib.Slepian.Internal.TotalVariance.BlockCross.assoc_cont (m + k) m)
        (Real.cos Θ) (kform_orth L m) i j)
      i j
  rw [hsub, kform_interval_eq_set (fun x => kformP L m i x * kformP L m j x) (-1) (Real.cos Θ)
    (Real.neg_one_le_cos Θ)]

lemma kform_main_core (Θ : ℝ) (L m n : ℕ)
    (htr : Matrix.trace
        ((SphereLib.Slepian.capBlock Θ L m * (1 - SphereLib.Slepian.capBlock Θ L m)) ^ n)
      = ∑ w : Fin n → Fin (L + 1 - m),
          ∏ i : Fin n,
            (SphereLib.Slepian.capBlock Θ L m * (1 - SphereLib.Slepian.capBlock Θ L m))
              (w i) (w (finRotate n i))) :
    SphereLib.Slepian.symMoment Θ L m n =
    SphereLib.Analysis.cycMoment n (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ)) (SphereLib.Slepian.capKernel L m) := by
  classical
  have hP : ∀ i : Fin (L + 1 - m), Continuous (kformP L m i) :=
    fun i => SphereLib.Slepian.Internal.TotalVariance.BlockCross.assoc_cont (m + i) m
  set d : Fin (L + 1 - m) → Fin (L + 1 - m) → ℂ :=
    fun i j => ((∫ t in Set.Ioo (Real.cos Θ) 1, kformP L m i t * kformP L m j t : ℝ) : ℂ) with hd
  set e : Fin (L + 1 - m) → Fin (L + 1 - m) → ℂ :=
    fun i j => ((∫ t in Set.Ioo (-1) (Real.cos Θ), kformP L m i t * kformP L m j t : ℝ) : ℂ) with he
  have hD : ∀ i j : Fin (L + 1 - m), SphereLib.Slepian.capBlock Θ L m i j = d i j :=
    fun i j => kform_entry_cap Θ L m i j
  have hE : ∀ i j : Fin (L + 1 - m),
      ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ L m) i j = e i j :=
    fun i j => kform_entry_compl Θ L m i j
  have hmatch := kform_matrix_match d e
      (SphereLib.Slepian.capBlock Θ L m) (1 - SphereLib.Slepian.capBlock Θ L m) hD hE n htr
  have hmul : (SphereLib.Slepian.capBlock Θ L m) * (1 - SphereLib.Slepian.capBlock Θ L m)
      = SphereLib.Slepian.capBlock Θ L m - SphereLib.Slepian.capBlock Θ L m * SphereLib.Slepian.capBlock Θ L m := by
    rw [mul_sub, mul_one]
  have htrace : Matrix.trace
        ((SphereLib.Slepian.capBlock Θ L m - SphereLib.Slepian.capBlock Θ L m * SphereLib.Slepian.capBlock Θ L m) ^ n)
      = Matrix.trace (((SphereLib.Slepian.capBlock Θ L m) * (1 - SphereLib.Slepian.capBlock Θ L m)) ^ n) := by
    rw [hmul]
  have hsym : SphereLib.Slepian.symMoment Θ L m n
      = (Matrix.trace ((SphereLib.Slepian.capBlock Θ L m - SphereLib.Slepian.capBlock Θ L m * SphereLib.Slepian.capBlock Θ L m) ^ n)).re := by
    rw [kform_trace_sub_pow (Fin (L + 1 - m)) (SphereLib.Slepian.capBlock Θ L m)
      (SphereLib.Slepian.capBlock_isHermitian Θ L m) n]
    simp only [SphereLib.Slepian.symMoment]
    exact_mod_cast rfl
  have hexp := kform_cycMoment_expand n (L + 1 - m) (Real.cos Θ) (kformP L m) hP
  calc SphereLib.Slepian.symMoment Θ L m n
      = (Matrix.trace ((SphereLib.Slepian.capBlock Θ L m - SphereLib.Slepian.capBlock Θ L m * SphereLib.Slepian.capBlock Θ L m) ^ n)).re := hsym
    _ = (Matrix.trace ((SphereLib.Slepian.capBlock Θ L m * (1 - SphereLib.Slepian.capBlock Θ L m)) ^ n)).re := by rw [htrace]
    _ = (∑ a : Fin n → Fin (L + 1 - m), ∑ b : Fin n → Fin (L + 1 - m),
          (∏ i : Fin n, d (a i) (b i)) * (∏ i : Fin n, e (b i) (a (finRotate n i)))).re := by rw [hmatch]
    _ = ∑ a : Fin n → Fin (L + 1 - m), ∑ b : Fin n → Fin (L + 1 - m),
          (∏ i : Fin n, ∫ t in Set.Ioo (Real.cos Θ) 1, kformP L m (a i) t * kformP L m (b i) t) *
          (∏ i : Fin n, ∫ t in Set.Ioo (-1) (Real.cos Θ), kformP L m (b i) t * kformP L m (a (finRotate n i)) t) := by
        rw [hd, he]
        simp only [← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
          Complex.ofReal_re, Finset.prod_apply]
    _ = SphereLib.Analysis.cycMoment n (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ)) (SphereLib.Slepian.capKernel L m) :=
        hexp.symm

theorem main (Θ : ℝ) (L m n : ℕ) (hn : 1 ≤ n) :
    SphereLib.Slepian.symMoment Θ L m n =
      SphereLib.Analysis.cycMoment n (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ))
        (SphereLib.Slepian.capKernel L m) := by
  exact kform_main_core Θ L m n (kform_trace_cyclic
    (SphereLib.Slepian.capBlock Θ L m * (1 - SphereLib.Slepian.capBlock Θ L m)) n hn)


end SphereLib.Slepian.Internal.KernelForm.Proof
