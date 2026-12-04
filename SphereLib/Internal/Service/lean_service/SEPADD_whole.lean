import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.CapBlocks
import SphereLib.Internal.Service.lean_service.PATCHGRAM_whole
import SphereLib.Internal.Service.lean_service.PATCHHERM_whole
import SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole
import SphereLib.Internal.Service.lean_service.CAPVAR_whole
import SphereLib.Internal.Service.lean_service.ZMATRIX_whole

/-! leaf SEPADD_whole of blueprint SEPADD -/

namespace SphereLib.Internal.Service.lean_service.SEPADD_whole

theorem entry_int (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Ω a b
      = ∫ p : ℝ × ℝ, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω a b p.1 p.2
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
  SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _
    (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L Ω hΩ a b)

theorem pgA_union (L : ℕ) (A B : Set (ℝ × ℝ)) (h : Disjoint A B)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L (A ∪ B) a b θ φ
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L A a b θ φ
        + SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L B a b θ φ := by
  simp only [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA,
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi]
  rw [Set.indicator_union_of_disjoint h (fun _ => (1 : ℝ))]
  push_cast
  ring

theorem pgG_union (L : ℕ) (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : Disjoint A B) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L (A ∪ B)
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L A
        + SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L B := by
  ext i j
  rw [Matrix.add_apply]
  rw [entry_int L (A ∪ B) (hA.union hB) i j, entry_int L A hA i j, entry_int L B hB i j]
  have h1 : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L A i j p.1 p.2)
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L A hA i j
  have h2 : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L B i j p.1 p.2)
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L B hB i j
  have hadd := MeasureTheory.integral_add h1 h2
  rw [← hadd]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ (fun p => ?_))
  exact pgA_union L A B h i j p.1 p.2

theorem pgG_univ (L : ℕ) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Set.univ = 1 := by
  ext i j
  rw [Matrix.one_apply]
  have hcongr : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Set.univ i j)
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 (fun θ φ =>
          SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ
            * star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ φ)
              * (Real.sin θ : ℂ)) :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_congr (fun θ φ => by
      simp only [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA,
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi, Set.indicator_univ]
      push_cast
      ring)
  have hkey : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Set.univ i j
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Set.univ i j) := rfl
  rw [hkey, hcongr]
  exact SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_delta L i j



theorem sum2_star_form {κ : Type} (t : Finset κ) (x : κ → ℂ) (Y : κ → ℂ) (χ s : ℂ) :
    (∑ i ∈ t, ∑ j ∈ t, (star (x i) * x j) * (χ * Y i * star (Y j) * s))
      = χ * s * (((‖∑ j ∈ t, x j * star (Y j)‖ ^ 2 : ℝ) : ℂ)) := by
  have h1 : ∀ i j, (star (x i) * x j) * (χ * Y i * star (Y j) * s)
      = χ * s * ((star (x i) * Y i) * (x j * star (Y j))) := fun i j => by ring
  simp_rw [h1]
  have h2 : (∑ i ∈ t, star (x i) * Y i) = star (∑ j ∈ t, x j * star (Y j)) := by
    rw [star_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [star_mul, star_star]
    ring
  have h3 : (∑ i ∈ t, ∑ j ∈ t, (star (x i) * Y i) * (x j * star (Y j)))
      = (∑ i ∈ t, star (x i) * Y i) * (∑ j ∈ t, x j * star (Y j)) :=
    (Finset.sum_mul_sum t t (fun i => star (x i) * Y i) (fun j => x j * star (Y j))).symm
  have h4a : ∀ i ∈ t, (∑ j ∈ t, χ * s * ((star (x i) * Y i) * (x j * star (Y j))))
      = χ * s * (∑ j ∈ t, (star (x i) * Y i) * (x j * star (Y j))) := by
    intro i _
    rw [Finset.mul_sum]
  have h4b : (∑ i ∈ t, χ * s * (∑ j ∈ t, (star (x i) * Y i) * (x j * star (Y j))))
      = χ * s * (∑ i ∈ t, ∑ j ∈ t, (star (x i) * Y i) * (x j * star (Y j))) := by
    rw [Finset.mul_sum]
  have h4 : (∑ i ∈ t, ∑ j ∈ t, χ * s * ((star (x i) * Y i) * (x j * star (Y j))))
      = χ * s * (∑ i ∈ t, ∑ j ∈ t, (star (x i) * Y i) * (x j * star (Y j))) := by
    rw [Finset.sum_congr rfl h4a, h4b]
  rw [h4, h3, h2]
  have h5 : star (∑ j ∈ t, x j * star (Y j)) * (∑ j ∈ t, x j * star (Y j))
      = (((‖∑ j ∈ t, x j * star (Y j)‖ ^ 2 : ℝ) : ℂ)) := by
    rw [mul_comm]
    exact (Complex.mul_conj' (∑ j ∈ t, x j * star (Y j))).trans
      (Eq.symm (Complex.ofReal_pow ‖∑ j ∈ t, x j * star (Y j)‖ 2))
  rw [h5]

theorem sum2_integral {ι : Type} (s : Finset ι) (c : ι → ι → ℂ) (f : ι → ι → ℝ × ℝ → ℂ)
    (h : ∀ i j, MeasureTheory.Integrable (fun p : ℝ × ℝ => f i j p)
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) :
    (∫ p : ℝ × ℝ, (∑ i ∈ s, ∑ j ∈ s, c i j * f i j p)
        ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox)
      = ∑ i ∈ s, ∑ j ∈ s, c i j * (∫ p : ℝ × ℝ, f i j p
        ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) := by
  have hi : ∀ i ∈ s, MeasureTheory.Integrable
      (fun p : ℝ × ℝ => ∑ j ∈ s, c i j * f i j p)
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
    fun i _ => MeasureTheory.integrable_finsetSum s
      (fun j _ => (h i j).const_mul (c i j))
  rw [MeasureTheory.integral_finsetSum s hi]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [MeasureTheory.integral_finsetSum s (fun j _ => (h i j).const_mul (c i j))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact MeasureTheory.integral_const_mul (c i j) (fun p => f i j p)

theorem quadratic_eq (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (x : (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) →₀ ℂ) :
    x.sum (fun i xi => x.sum (fun j xj =>
        star xi * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Ω i j * xj))
      = Complex.ofReal (∫ p : ℝ × ℝ,
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2
            * ‖∑ j ∈ x.support,
                x j * star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j p.1 p.2)‖ ^ 2
            * Real.sin p.1)
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) := by
  have hF : x.sum (fun i xi => x.sum (fun j xj =>
        star xi * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Ω i j * xj))
      = ∑ i ∈ x.support, ∑ j ∈ x.support,
          (star (x i) * x j) * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Ω i j := by
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hF]
  have hInt : ∀ i j, MeasureTheory.Integrable
      (fun p : ℝ × ℝ => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω i j p.1 p.2)
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
    fun i j => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L Ω hΩ i j
  have hG : ∀ i j, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Ω i j
      = ∫ p : ℝ × ℝ, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω i j p.1 p.2
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
    fun i j => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _ (hInt i j)
  simp_rw [hG]
  rw [← sum2_integral x.support
    (fun i j => star (x i) * x j)
    (fun i j p => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω i j p.1 p.2) hInt]
  have hpt : ∀ p : ℝ × ℝ,
      (∑ i ∈ x.support, ∑ j ∈ x.support,
          (star (x i) * x j) * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω i j p.1 p.2)
        = (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2
            * ‖∑ j ∈ x.support,
                x j * star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j p.1 p.2)‖ ^ 2
            * Real.sin p.1 : ℝ) : ℂ)) := by
    intro p
    simp only [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA]
    have := sum2_star_form x.support (fun j => x j)
      (fun j => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j p.1 p.2)
      (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 : ℝ) : ℂ))
      ((Real.sin p.1 : ℝ) : ℂ)
    refine this.trans ?_
    push_cast; ring
  rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hpt)]
  exact integral_complex_ofReal



theorem pgG_pos (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) :
    @Matrix.PosSemidef (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) ℂ _ Complex.partialOrder _
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Ω) := by
  have hherm : Matrix.IsHermitian (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Ω) :=
    SphereLib.Internal.Service.lean_service.PATCHHERM_whole.patchherm_gram_isHermitian
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L)
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω)
  refine And.intro hherm ?_
  intro x
  rw [quadratic_eq L Ω hΩ x]
  rw [Complex.zero_le_real]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  have hmem : ∀ᵐ p : ℝ × ℝ
      ∂SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.sBox,
      p ∈ Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi) := by
    rw [SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.s_box_restrict]
    exact MeasureTheory.ae_restrict_mem
      (MeasurableSet.prod (measurableSet_Ioc) (measurableSet_Ioc))
  refine hmem.mono (fun p hp => ?_)
  have hsin : 0 ≤ Real.sin p.1 := by
    have h1 : 0 ≤ p.1 := le_of_lt hp.1.1
    have h2 : p.1 ≤ Real.pi := hp.1.2
    exact Real.sin_nonneg_of_mem_Icc ⟨h1, h2⟩
  have hchi : 0 ≤ SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 := by
    show 0 ≤ Set.indicator Ω (fun _ => (1 : ℝ)) (p.1, p.2)
    exact Set.indicator_nonneg (fun a _ => zero_le_one) (p.1, p.2)
  have hsq : 0 ≤ ‖∑ j ∈ x.support, x j *
      star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j p.1 p.2)‖ ^ 2 :=
    sq_nonneg _
  exact mul_nonneg (mul_nonneg hchi hsq) hsin



theorem pgG_compl (L : ℕ) (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : Disjoint A B) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L (Set.univ \ (A ∪ B))
      = 1 - SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L A
        - SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L B := by
  have hC : MeasurableSet (Set.univ \ (A ∪ B)) := MeasurableSet.univ.diff (hA.union hB)
  have hdu : Disjoint (A ∪ B) (Set.univ \ (A ∪ B)) := Set.disjoint_sdiff_right
  have hunion : (A ∪ B) ∪ (Set.univ \ (A ∪ B)) = Set.univ := by
    ext p
    simp
  have hadd := pgG_union L (A ∪ B) (Set.univ \ (A ∪ B)) (hA.union hB) hC hdu
  rw [hunion, pgG_univ] at hadd
  have hu := pgG_union L A B hA hB h
  rw [hu] at hadd
  have h1 : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L A
      + SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L B
      + SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L (Set.univ \ (A ∪ B)) = 1 :=
    hadd.symm
  have h4 : (1 : Matrix (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (Σ l : Fin (L + 1),
      Fin (2 * (l : ℕ) + 1)) ℂ) - SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L A
        - SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L B
      = 1 - (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L A
        + SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L B) := by
    noncomm_ring
  rw [h4]
  exact eq_sub_iff_add_eq.mpr
    ((add_comm (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L (Set.univ \ (A ∪ B)))
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L A
        + SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L B)).trans h1)

theorem sub_one_sub_sub {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (X Y : Matrix n n ℂ) :
    ((1 : Matrix n n ℂ) - X - Y).submatrix e e
      = 1 - X.submatrix e e - Y.submatrix e e := by
  have h1 : ((1 : Matrix n n ℂ) - X - Y).submatrix e e
      = ((1 : Matrix n n ℂ) - X).submatrix e e - Y.submatrix e e :=
    (SphereLib.Internal.Service.lean_service.CAPVAR_whole.capvar_submatrix_sub ((1 : Matrix n n ℂ) - X) Y e).symm
  have h2 : ((1 : Matrix n n ℂ) - X).submatrix e e
      = (1 : Matrix n n ℂ).submatrix e e - X.submatrix e e :=
    (SphereLib.Internal.Service.lean_service.CAPVAR_whole.capvar_submatrix_sub (1 : Matrix n n ℂ) X e).symm
  rw [h1, h2, Matrix.submatrix_one e (Equiv.injective e)]

theorem submatrix_pow_trace {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix n n ℂ) (k : ℕ) :
    ((M.submatrix e e) ^ k).trace = ((M ^ k).trace : ℂ) := by
  have hpow : (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one e (Equiv.injective e)]
    | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        exact (Matrix.submatrix_mul (M ^ k) M e e e (Equiv.bijective e)).symm
  rw [hpow]
  exact SphereLib.Internal.Service.lean_service.CAPVAR_whole.capvar_trace_submatrix (M ^ k) e

theorem submatrix_mul_trace {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M₁ M₂ : Matrix n n ℂ) :
    ((M₁.submatrix e e) * (M₂.submatrix e e)).trace = ((M₁ * M₂).trace : ℂ) := by
  rw [← Matrix.submatrix_mul M₁ M₂ e e e (Equiv.bijective e)]
  exact SphereLib.Internal.Service.lean_service.CAPVAR_whole.capvar_trace_submatrix (M₁ * M₂) e

theorem submatrix_var_trace {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix n n ℂ) (k : ℕ) :
    (((M.submatrix e e) - (M.submatrix e e) * (M.submatrix e e)) ^ k).trace
      = (((M - M * M) ^ k).trace : ℂ) := by
  have h1 : (M.submatrix e e) * (M.submatrix e e) = (M * M).submatrix e e :=
    (Matrix.submatrix_mul M M e e e (Equiv.bijective e)).symm
  have h2 : (M.submatrix e e) - (M.submatrix e e) * (M.submatrix e e)
      = (M - M * M).submatrix e e := by
    rw [h1]
    exact (SphereLib.Internal.Service.lean_service.CAPVAR_whole.capvar_submatrix_sub M (M * M) e).symm
  rw [h2]
  exact submatrix_pow_trace e (M - M * M) k


theorem submatrix_var_trace0 {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix n n ℂ) :
    ((M.submatrix e e) - (M.submatrix e e) * (M.submatrix e e)).trace = ((M - M * M).trace : ℂ) := by
  have h1 : (M.submatrix e e) * (M.submatrix e e) = (M * M).submatrix e e :=
    (Matrix.submatrix_mul M M e e e (Equiv.bijective e)).symm
  have h2 : (M.submatrix e e) - (M.submatrix e e) * (M.submatrix e e)
      = (M - M * M).submatrix e e := by
    rw [h1]
    exact (SphereLib.Internal.Service.lean_service.CAPVAR_whole.capvar_submatrix_sub M (M * M) e).symm
  rw [h2]
  exact SphereLib.Internal.Service.lean_service.CAPVAR_whole.capvar_trace_submatrix (M - M * M) e

theorem main :
  ∀ (L : ℕ), 1 ≤ L → ∀ (A B : Set (ℝ × ℝ)) (δ : ℝ) (n : ℕ), MeasurableSet A → MeasurableSet B → Disjoint A B →
    0 < δ → δ < Real.pi → 1 ≤ n →
    (∀ p ∈ A, ∀ q ∈ B,
      Real.sin p.1 * Real.sin q.1 * Real.cos (p.2 - q.2) + Real.cos p.1 * Real.cos q.1 ≤ Real.cos δ) →
    let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
    let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
      let l : ℕ := a.1
      let m : ℤ := (a.2 : ℤ) - (l : ℤ)
      (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
    let G : Set (ℝ × ℝ) → Matrix ι ι ℂ := fun Ω a b =>
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
    let T : ℕ → Set (ℝ × ℝ) → ℝ := fun k Ω => ((G Ω - G Ω * G Ω) ^ k).trace.re
    let t : ℝ := ((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2)
    |T n (A ∪ B) - T n A - T n B| ≤ 4 ^ n * (t + Real.sqrt t * (Real.sqrt (T 1 A) + Real.sqrt (T 1 B))) := by
  intro L hL A B δ n hA hB hDisj hδ0 hδπ hn hsep ι Y G T t
  have hadd : G (A ∪ B) = G A + G B := pgG_union L A B hA hB hDisj
  have hCmeas : MeasurableSet (Set.univ \ (A ∪ B)) := MeasurableSet.univ.diff (hA.union hB)
  have hcompl : G (Set.univ \ (A ∪ B)) = 1 - G A - G B := pgG_compl L A B hA hB hDisj
  have hP : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ (G A) := pgG_pos L A hA
  have hR : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ (G B) := pgG_pos L B hB
  have hQ : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ (G (Set.univ \ (A ∪ B))) :=
    pgG_pos L (Set.univ \ (A ∪ B)) hCmeas
  let N : ℕ := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  have hP' : @Matrix.PosSemidef (Fin N) ℂ _ Complex.partialOrder _ ((G A).submatrix e e) :=
    @Matrix.PosSemidef.submatrix (Fin N) ι ℂ _ Complex.partialOrder _ (G A) hP e
  have hR' : @Matrix.PosSemidef (Fin N) ℂ _ Complex.partialOrder _ ((G B).submatrix e e) :=
    @Matrix.PosSemidef.submatrix (Fin N) ι ℂ _ Complex.partialOrder _ (G B) hR e
  have h1PR : (1 : Matrix (Fin N) (Fin N) ℂ) - (G A).submatrix e e - (G B).submatrix e e
      = (G (Set.univ \ (A ∪ B))).submatrix e e := by
    rw [(sub_one_sub_sub e (G A) (G B)).symm, hcompl]
  have hQ' : @Matrix.PosSemidef (Fin N) ℂ _ Complex.partialOrder _
      (1 - (G A).submatrix e e - (G B).submatrix e e) := by
    rw [h1PR]
    exact @Matrix.PosSemidef.submatrix (Fin N) ι ℂ _ Complex.partialOrder _
      (G (Set.univ \ (A ∪ B))) hQ e
  have tA : (((G A).submatrix e e - (G A).submatrix e e * (G A).submatrix e e) ^ n).trace.re
      = ((G A - G A * G A) ^ n).trace.re :=
    congrArg Complex.re (submatrix_var_trace e (G A) n)
  have tB : (((G B).submatrix e e - (G B).submatrix e e * (G B).submatrix e e) ^ n).trace.re
      = ((G B - G B * G B) ^ n).trace.re :=
    congrArg Complex.re (submatrix_var_trace e (G B) n)
  have tA1 : (((G A).submatrix e e - (G A).submatrix e e * (G A).submatrix e e)).trace.re
      = ((G A - G A * G A)).trace.re :=
    congrArg Complex.re (submatrix_var_trace0 e (G A))
  have tB1 : (((G B).submatrix e e - (G B).submatrix e e * (G B).submatrix e e)).trace.re
      = ((G B - G B * G B)).trace.re :=
    congrArg Complex.re (submatrix_var_trace0 e (G B))
  have tPR : (((G A).submatrix e e) * ((G B).submatrix e e)).trace.re
      = ((G A * G B).trace : ℂ).re :=
    congrArg Complex.re (submatrix_mul_trace e (G A) (G B))
  have tQ : ((((1 : Matrix (Fin N) (Fin N) ℂ) - (G A).submatrix e e - (G B).submatrix e e)
        - (1 - (G A).submatrix e e - (G B).submatrix e e)
          * (1 - (G A).submatrix e e - (G B).submatrix e e)) ^ n).trace.re
      = ((G (A ∪ B) - G (A ∪ B) * G (A ∪ B)) ^ n).trace.re := by
    rw [h1PR]
    rw [show (((G (Set.univ \ (A ∪ B))).submatrix e e
          - (G (Set.univ \ (A ∪ B))).submatrix e e
            * (G (Set.univ \ (A ∪ B))).submatrix e e) ^ n).trace.re
        = ((G (Set.univ \ (A ∪ B))
          - G (Set.univ \ (A ∪ B)) * G (Set.univ \ (A ∪ B))) ^ n).trace.re from
      congrArg Complex.re (submatrix_var_trace e (G (Set.univ \ (A ∪ B))) n)]
    rw [hcompl]
    have hinv : (1 - G A - G B) - (1 - G A - G B) * (1 - G A - G B)
        = (G A + G B) - (G A + G B) * (G A + G B) := by noncomm_ring
    rw [show (((1 - G A - G B) - (1 - G A - G B) * (1 - G A - G B)) ^ n).trace.re
        = (((G A + G B) - (G A + G B) * (G A + G B)) ^ n).trace.re from
      congrArg Complex.re (congrArg (fun M => (M ^ n).trace) hinv)]
    rw [← hadd]
  have hzm := SphereLib.Internal.Service.lean_service.ZMATRIX_whole.main N
    ((G A).submatrix e e) ((G B).submatrix e e) hP' hR' hQ' n hn
  rw [tQ, tA, tB, tA1, tB1, tPR] at hzm
  have hzm' : |((G (A ∪ B) - G (A ∪ B) * G (A ∪ B)) ^ n).trace.re
        - ((G A - G A * G A) ^ n).trace.re
        - ((G B - G B * G B) ^ n).trace.re|
      ≤ 4 ^ n * ((G A * G B).trace.re
        + Real.sqrt (G A * G B).trace.re
            * (Real.sqrt (G A - G A * G A).trace.re + Real.sqrt (G B - G B * G B).trace.re)) := hzm
  have hPRt : ((G A * G B).trace : ℂ).re ≤ t :=
    SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.main L hL A B δ hA hB hδ0 hδπ hsep
  have hPR0 : 0 ≤ ((G A * G B).trace : ℂ).re := by
    rw [← tPR]
    exact SphereLib.Internal.Service.lean_service.ZMATRIX_whole.zm_trace_mul_nonneg hP' hR'
  have hT1A : T 1 A = (((G A - G A * G A).trace : ℂ)).re := by
    show (((G A - G A * G A) ^ (1 : ℕ)).trace : ℂ).re = (((G A - G A * G A).trace : ℂ)).re
    rw [pow_one]
  have hT1B : T 1 B = (((G B - G B * G B).trace : ℂ)).re := by
    show (((G B - G B * G B) ^ (1 : ℕ)).trace : ℂ).re = (((G B - G B * G B).trace : ℂ)).re
    rw [pow_one]
  have key : |T n (A ∪ B) - T n A - T n B|
      ≤ 4 ^ n * ((G A * G B).trace.re
          + Real.sqrt (G A * G B).trace.re
              * (Real.sqrt (G A - G A * G A).trace.re
                + Real.sqrt (G B - G B * G B).trace.re)) := by
    have r1 : T n (A ∪ B) = ((G (A ∪ B) - G (A ∪ B) * G (A ∪ B)) ^ n).trace.re := rfl
    have r2 : T n A = ((G A - G A * G A) ^ n).trace.re := rfl
    have r3 : T n B = ((G B - G B * G B) ^ n).trace.re := rfl
    rw [r1, r2, r3]
    exact hzm'
  have key2 : 4 ^ n * ((G A * G B).trace.re
        + Real.sqrt (G A * G B).trace.re
            * (Real.sqrt (G A - G A * G A).trace.re
              + Real.sqrt (G B - G B * G B).trace.re))
      ≤ 4 ^ n * (t + Real.sqrt t * (Real.sqrt (T 1 A) + Real.sqrt (T 1 B))) := by
    rw [hT1A, hT1B]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) n)
    have hs : 0 ≤ Real.sqrt ((G A - G A * G A).trace.re)
        + Real.sqrt ((G B - G B * G B).trace.re) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hmul : Real.sqrt ((G A * G B).trace.re)
        * (Real.sqrt ((G A - G A * G A).trace.re) + Real.sqrt ((G B - G B * G B).trace.re))
        ≤ Real.sqrt t
        * (Real.sqrt ((G A - G A * G A).trace.re) + Real.sqrt ((G B - G B * G B).trace.re)) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hPRt) hs
    exact add_le_add hPRt hmul
  exact le_trans key key2


end SphereLib.Internal.Service.lean_service.SEPADD_whole
