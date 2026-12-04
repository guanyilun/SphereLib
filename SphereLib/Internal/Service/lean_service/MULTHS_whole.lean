import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Service.lean_service.PATCHGRAM_whole
import SphereLib.Internal.Service.lean_service.ADDITION_whole
open Matrix

/-! leaf MULTHS_whole of blueprint MULTHS -/

namespace SphereLib.Internal.Service.lean_service.MULTHS_whole

noncomputable def cvec (L : ℕ) (f : ℕ → ℝ) : SphereLib.Slepian.HarmonicIndex L → ℂ :=
  fun a => ((f (a.1 : ℕ) : ℝ) : ℂ)

theorem t_trace {n : Type} [Fintype n] [DecidableEq n] (d : n → ℂ) (A B : Matrix n n ℂ) :
    (Matrix.diagonal d * A * Matrix.diagonal d * B).trace
      = ∑ i : n, ∑ j : n, d i * A i j * d j * B j i := by
  have hass : Matrix.diagonal d * A * Matrix.diagonal d * B
      = (Matrix.diagonal d * A) * (Matrix.diagonal d * B) := mul_assoc _ _ _
  rw [hass]
  have htr : ((Matrix.diagonal d * A) * (Matrix.diagonal d * B)).trace
      = ∑ i : n, ∑ j : n, (Matrix.diagonal d * A) i j * (Matrix.diagonal d * B) j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [htr]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  ring

theorem gram_eq (L : ℕ) (Ω : Set (ℝ × ℝ)) (a b : SphereLib.Slepian.HarmonicIndex L) :
    SphereLib.Slepian.regionGram Ω L a b
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω a b) := rfl

theorem trace_exp (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ)) :
    (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
        SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L).trace
      = ∑ i : SphereLib.Slepian.HarmonicIndex L, ∑ j : SphereLib.Slepian.HarmonicIndex L,
          cvec L f i * SphereLib.Slepian.regionGram O L i j *
            cvec L f j * SphereLib.Slepian.regionGram I L j i := by
  have hd : SphereLib.Slepian.degreeMultiplier L f = Matrix.diagonal (cvec L f) := rfl
  rw [hd]
  exact t_trace (cvec L f) (SphereLib.Slepian.regionGram O L) (SphereLib.Slepian.regionGram I L)

noncomputable def myF (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ)) (i j : SphereLib.Slepian.HarmonicIndex L) :
    ℝ → ℝ → ℝ → ℝ → ℂ :=
  fun θ φ θ' φ' =>
    (cvec L f i * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i θ φ) *
      (cvec L f j * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j θ' φ')

theorem pgI2_const_mul (k : ℂ) (F : ℝ → ℝ → ℂ) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 (fun θ φ => k * F θ φ)
      = k * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 F := by
  show (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), k * F θ φ)
      = k * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ)
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), k * F θ φ)
      = ∫ θ in (0 : ℝ)..Real.pi, k * ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact intervalIntegral.integral_const_mul k (fun φ => F θ φ)
  rw [h1]
  exact intervalIntegral.integral_const_mul k
    (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ)

theorem myF_measurable (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ)) (hI : MeasurableSet I)
    (hO : MeasurableSet O) (i j : SphereLib.Slepian.HarmonicIndex L) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => myF L f I O i j w.1.1 w.1.2 w.2.1 w.2.2) := by
  have h1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i w.1.1 w.1.2) :=
    (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_measurable L I hI j i).comp measurable_fst
  have h2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j w.2.1 w.2.2) :=
    (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_measurable L O hO i j).comp measurable_snd
  have heq : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => myF L f I O i j w.1.1 w.1.2 w.2.1 w.2.2)
      = fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        (cvec L f i * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i w.1.1 w.1.2) *
          (cvec L f j * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j w.2.1 w.2.2) := rfl
  rw [heq]
  exact (h1.const_mul (cvec L f i)).mul (h2.const_mul (cvec L f j))

theorem myF_bound (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ)) (i j : SphereLib.Slepian.HarmonicIndex L) :
    ∃ M : ℝ, ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      ‖myF L f I O i j w.1.1 w.1.2 w.2.1 w.2.2‖ ≤ M := by
  obtain ⟨M₁, h₁⟩ := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_bound L I j i
  obtain ⟨M₂, h₂⟩ := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_bound L O i j
  refine ⟨‖cvec L f i‖ * M₁ * (‖cvec L f j‖ * M₂), fun w => ?_⟩
  have heq : myF L f I O i j w.1.1 w.1.2 w.2.1 w.2.2
      = (cvec L f i * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i w.1.1 w.1.2) *
          (cvec L f j * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j w.2.1 w.2.2) := rfl
  rw [heq, norm_mul, norm_mul, norm_mul]
  have A : ‖cvec L f i‖ * ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i w.1.1 w.1.2‖
      ≤ ‖cvec L f i‖ * M₁ :=
    mul_le_mul_of_nonneg_left (h₁ w.1.1 w.1.2) (norm_nonneg _)
  have B : ‖cvec L f j‖ * ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j w.2.1 w.2.2‖
      ≤ ‖cvec L f j‖ * M₂ :=
    mul_le_mul_of_nonneg_left (h₂ w.2.1 w.2.2) (norm_nonneg _)
  exact mul_le_mul A B (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (le_trans (mul_nonneg (norm_nonneg _) (norm_nonneg _)) A)

theorem myF_integrable_box4 (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ)) (hI : MeasurableSet I)
    (hO : MeasurableSet O) (i j : SphereLib.Slepian.HarmonicIndex L) :
    MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => myF L f I O i j w.1.1 w.1.2 w.2.1 w.2.2)
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4 :=
  SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_integrable_box4
    (myF_measurable L f I O hI hO i j) (myF_bound L f I O i j).choose_spec

theorem myF_slice_bound (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ))
    (i j : SphereLib.Slepian.HarmonicIndex L) (θ φ : ℝ) :
    ∃ M : ℝ, ∀ q : ℝ × ℝ, ‖myF L f I O i j θ φ q.1 q.2‖ ≤ M := by
  obtain ⟨M₁, h₁⟩ := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_bound L I j i
  obtain ⟨M₂, h₂⟩ := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_bound L O i j
  refine ⟨‖cvec L f i * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i θ φ‖ *
      (‖cvec L f j‖ * M₂), fun q => ?_⟩
  have heq : myF L f I O i j θ φ q.1 q.2
      = (cvec L f i * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i θ φ) *
          (cvec L f j * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j q.1 q.2) := rfl
  rw [heq, norm_mul, norm_mul, norm_mul]
  have B : ‖cvec L f j‖ * ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j q.1 q.2‖
      ≤ ‖cvec L f j‖ * M₂ :=
    mul_le_mul_of_nonneg_left (h₂ q.1 q.2) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left B (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem myF_slice_integrable (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ)) (hI : MeasurableSet I)
    (hO : MeasurableSet O) (i j : SphereLib.Slepian.HarmonicIndex L) (θ φ : ℝ) :
    MeasureTheory.Integrable
      (fun q : ℝ × ℝ => myF L f I O i j θ φ q.1 q.2)
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox := by
  have hm : Measurable (fun q : ℝ × ℝ => myF L f I O i j θ φ q.1 q.2) := by
    have hOm : Measurable (fun q : ℝ × ℝ =>
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j q.1 q.2) :=
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_measurable L O hO i j
    have heq : (fun q : ℝ × ℝ => myF L f I O i j θ φ q.1 q.2)
        = fun q : ℝ × ℝ =>
          ((cvec L f i * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i θ φ) *
            cvec L f j) *
            SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j q.1 q.2 := by
      funext q
      simp only [myF]
      ring
    rw [heq]
    exact hOm.const_mul _
  exact SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_integrable_box hm
    (myF_slice_bound L f I O i j θ φ).choose_spec

theorem wadd (L : ℕ) (f : ℕ → ℝ) (θ φ θ' φ' : ℝ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hθ'0 : 0 ≤ θ') (hθ'π : θ' ≤ Real.pi) :
    (∑ a : SphereLib.Slepian.HarmonicIndex L,
        ((f (a.1 : ℕ) : ℝ) : ℂ) *
          (SphereLib.Slepian.sphericalHarmonic a θ φ *
            star (SphereLib.Slepian.sphericalHarmonic a θ' φ'))) =
      (((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
          (SphereLib.Slepian.legendrePoly l).eval
            (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))) : ℝ) : ℂ) := by
  have hx : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨neg_le_of_abs_le (Real.abs_cos_le_one θ), le_of_abs_le (Real.abs_cos_le_one θ)⟩
  have hy : Real.cos θ' ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨neg_le_of_abs_le (Real.abs_cos_le_one θ'), le_of_abs_le (Real.abs_cos_le_one θ')⟩
  have hsqθ : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ0, hθπ⟩)]
  have hsqθ' : Real.sqrt (1 - Real.cos θ' ^ 2) = Real.sin θ' := by
    have h1 : 1 - Real.cos θ' ^ 2 = Real.sin θ' ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ']
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ'0, hθ'π⟩)]
  have hsum : (∑ a : SphereLib.Slepian.HarmonicIndex L,
        ((f (a.1 : ℕ) : ℝ) : ℂ) *
          (SphereLib.Slepian.sphericalHarmonic a θ φ *
            star (SphereLib.Slepian.sphericalHarmonic a θ' φ')))
      = (∑ a : SphereLib.Slepian.HarmonicIndex L,
          ((f (a.1 : ℕ) : ℝ) : ℂ) *
            SphereLib.Internal.Service.lean_service.ADDITION_whole.YY (a.1 : ℕ) (a.2 : ℕ) θ φ θ' φ') := rfl
  rw [hsum]
  rw [SphereLib.Internal.Service.lean_service.ADDITION_whole.sum_split L
    (fun l k => ((f l : ℝ) : ℂ) * SphereLib.Internal.Service.lean_service.ADDITION_whole.YY l k θ φ θ' φ')]
  have hper : ∀ l ∈ Finset.range (L + 1),
      (∑ k ∈ Finset.range (2 * l + 1),
        ((f l : ℝ) : ℂ) * SphereLib.Internal.Service.lean_service.ADDITION_whole.YY l k θ φ θ' φ')
        = (((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval
            (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) : ℝ) : ℂ) := by
    intro l hl
    have hmul : (∑ k ∈ Finset.range (2 * l + 1),
          ((f l : ℝ) : ℂ) * SphereLib.Internal.Service.lean_service.ADDITION_whole.YY l k θ φ θ' φ')
        = ((f l : ℝ) : ℂ) *
            (∑ k ∈ Finset.range (2 * l + 1),
              SphereLib.Internal.Service.lean_service.ADDITION_whole.YY l k θ φ θ' φ') :=
      (Finset.mul_sum _ _ _).symm
    rw [hmul]
    have hterm : (∑ k ∈ Finset.range (2 * l + 1),
          SphereLib.Internal.Service.lean_service.ADDITION_whole.YY l k θ φ θ' φ')
        = (∑ k ∈ Finset.range (2 * l + 1),
            (((SphereLib.Internal.Service.lean_service.ADDITION_whole.tOf l
                  (Int.natAbs (SphereLib.Internal.Service.lean_service.ADDITION_whole.mOf l k))
                  (Real.cos θ) (Real.cos θ')) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ((SphereLib.Internal.Service.lean_service.ADDITION_whole.mOf l k) : ℂ) *
                (((φ - φ') : ℝ) : ℂ))) :=
      Finset.sum_congr rfl (fun k _ =>
        SphereLib.Internal.Service.lean_service.ADDITION_whole.y_prod l k θ φ θ' φ')
    rw [hterm]
    rw [SphereLib.Internal.Service.lean_service.ADDITION_whole.pair_sum l
      (fun j => SphereLib.Internal.Service.lean_service.ADDITION_whole.tOf l j (Real.cos θ) (Real.cos θ'))
      (φ - φ')]
    have hper_l : (SphereLib.Internal.Service.lean_service.ADDITION_whole.tOf l 0
            (Real.cos θ) (Real.cos θ') +
          2 * ∑ m ∈ Finset.Icc 1 l,
            SphereLib.Internal.Service.lean_service.ADDITION_whole.tOf l m (Real.cos θ) (Real.cos θ') *
              Real.cos ((m : ℝ) * (φ - φ')))
        = (2 * (l : ℝ) + 1) / (4 * Real.pi) * (SphereLib.Slepian.legendrePoly l).eval
            (Real.cos θ * Real.cos θ' +
              Real.sqrt (1 - Real.cos θ ^ 2) * Real.sqrt (1 - Real.cos θ' ^ 2) *
                Real.cos (φ - φ')) :=
      SphereLib.Internal.Service.lean_service.ADDITION_whole.per_l l (Real.cos θ) (Real.cos θ') (φ - φ') hx hy
    rw [hper_l, hsqθ, hsqθ']
    have hre : f l * ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
          (SphereLib.Slepian.legendrePoly l).eval
            (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')))
        = (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
          (SphereLib.Slepian.legendrePoly l).eval
            (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) := by
      rw [← mul_assoc, mul_comm (f l) ((2 * (l : ℝ) + 1) / (4 * Real.pi))]
    rw [← Complex.ofReal_mul, hre]
  rw [Finset.sum_congr rfl hper]
  exact (Complex.ofReal_sum _ _).symm

theorem double_sum_factor {ι : Type} [Fintype ι] (W : ℂ) (u v : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, W * u i * v j) = W * ((∑ i : ι, u i) * (∑ j : ι, v j)) := by
  have h1 : ∀ i j : ι, W * u i * v j = W * (u i * v j) := fun i j => by ring
  calc (∑ i : ι, ∑ j : ι, W * u i * v j)
      = (∑ i : ι, ∑ j : ι, W * (u i * v j)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j))
    _ = (∑ i : ι, W * ∑ j : ι, u i * v j) :=
        Finset.sum_congr rfl
          (fun i _ => (Finset.mul_sum Finset.univ (fun j : ι => u i * v j) W).symm)
    _ = W * (∑ i : ι, ∑ j : ι, u i * v j) :=
        (Finset.mul_sum Finset.univ (fun i : ι => ∑ j : ι, u i * v j) W).symm
    _ = W * ((∑ i : ι, u i) * (∑ j : ι, v j)) := by rw [← Fintype.sum_mul_sum u v]

theorem pgI4_congr_on {F G : ℝ → ℝ → ℝ → ℝ → ℂ}
    (h : ∀ θ φ θ' φ', θ ∈ Set.uIcc 0 Real.pi → φ ∈ Set.uIcc 0 (2 * Real.pi) →
      θ' ∈ Set.uIcc 0 Real.pi → φ' ∈ Set.uIcc 0 (2 * Real.pi) → F θ φ θ' φ' = G θ φ θ' φ') :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 F
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 G := by
  show (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
    = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), G θ φ θ' φ')
  exact intervalIntegral.integral_congr (fun θ hθ =>
    intervalIntegral.integral_congr (fun φ hφ =>
      intervalIntegral.integral_congr (fun θ' hθ' =>
        intervalIntegral.integral_congr (fun φ' hφ' =>
          h θ φ θ' φ' hθ hφ hθ' hφ'))))

theorem ofReal5 (a b c d e : ℝ) :
    (((a : ℝ) : ℂ)) * (((b : ℝ) : ℂ)) * (((c : ℝ) : ℂ)) * (((d : ℝ) : ℂ)) * (((e : ℝ) : ℂ))
      = (((a * b * c * d * e : ℝ)) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]

theorem pointwise (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ))
    (θ φ θ' φ' : ℝ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hθ'0 : 0 ≤ θ') (hθ'π : θ' ≤ Real.pi) :
    (∑ i : SphereLib.Slepian.HarmonicIndex L, ∑ j : SphereLib.Slepian.HarmonicIndex L,
        myF L f I O i j θ φ θ' φ')
      = ((I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
          ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
            (SphereLib.Slepian.legendrePoly l).eval
              (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))) ^ 2) *
          Real.sin θ * Real.sin θ' : ℝ) : ℂ) := by
  set W : ℂ := (((I.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ)) *
      (((O.indicator (fun _ => (1 : ℝ)) (θ', φ') : ℝ) : ℂ)) *
      (((Real.sin θ : ℝ) : ℂ)) * (((Real.sin θ' : ℝ) : ℂ)) with hW
  set S : ℝ := (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
      (SphereLib.Slepian.legendrePoly l).eval
        (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))) with hS
  have hA : ∀ i j : SphereLib.Slepian.HarmonicIndex L,
      myF L f I O i j θ φ θ' φ'
        = W * (cvec L f i *
            (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ' φ' *
              star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ))) *
            (cvec L f j *
              (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ φ *
                star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ' φ'))) := by
    intro i j
    have heq : myF L f I O i j θ φ θ' φ'
        = (cvec L f i * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i θ φ) *
            (cvec L f j * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j θ' φ') := rfl
    rw [heq, hW]
    simp only [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA,
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi]
    ring
  have hsum : (∑ i : SphereLib.Slepian.HarmonicIndex L, ∑ j : SphereLib.Slepian.HarmonicIndex L,
        myF L f I O i j θ φ θ' φ')
      = W *
          ((∑ i : SphereLib.Slepian.HarmonicIndex L, cvec L f i *
              (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ' φ' *
                star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ))) *
            (∑ j : SphereLib.Slepian.HarmonicIndex L, cvec L f j *
              (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ φ *
                star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ' φ')))) := by
    have hs : (∑ i : SphereLib.Slepian.HarmonicIndex L,
          ∑ j : SphereLib.Slepian.HarmonicIndex L, myF L f I O i j θ φ θ' φ')
        = (∑ i : SphereLib.Slepian.HarmonicIndex L,
            ∑ j : SphereLib.Slepian.HarmonicIndex L,
              W * (cvec L f i * (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ' φ' *
                  star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ))) *
                (cvec L f j * (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ φ *
                  star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ' φ')))) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hA i j))
    rw [hs]
    exact double_sum_factor W
      (fun i : SphereLib.Slepian.HarmonicIndex L =>
        cvec L f i * (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ' φ' *
          star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ)))
      (fun j : SphereLib.Slepian.HarmonicIndex L =>
        cvec L f j * (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ φ *
          star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ' φ')))
  rw [hsum]
  have hT : Real.cos θ' * Real.cos θ + Real.sin θ' * Real.sin θ * Real.cos (φ' - φ)
      = Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
    rw [mul_comm (Real.cos θ') (Real.cos θ), mul_comm (Real.sin θ') (Real.sin θ)]
    congr 1
    rw [show (φ' - φ) = -(φ - φ') by ring, Real.cos_neg]
  have hU : (∑ i : SphereLib.Slepian.HarmonicIndex L, cvec L f i *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ' φ' *
          star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ)))
      = (((S : ℝ) : ℂ)) := by
    have hconv : (∑ i : SphereLib.Slepian.HarmonicIndex L, cvec L f i *
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ' φ' *
            star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ)))
        = (∑ i : SphereLib.Slepian.HarmonicIndex L,
            ((f (i.1 : ℕ) : ℝ) : ℂ) *
              (SphereLib.Slepian.sphericalHarmonic i θ' φ' *
                star (SphereLib.Slepian.sphericalHarmonic i θ φ))) := rfl
    rw [hconv]
    rw [wadd L f θ' φ' θ φ hθ'0 hθ'π hθ0 hθπ, hT, ← hS]
  have hV : (∑ j : SphereLib.Slepian.HarmonicIndex L, cvec L f j *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ φ *
          star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ' φ')))
      = (((S : ℝ) : ℂ)) := by
    have hconv : (∑ j : SphereLib.Slepian.HarmonicIndex L, cvec L f j *
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ φ *
            star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j θ' φ')))
        = (∑ j : SphereLib.Slepian.HarmonicIndex L,
            ((f (j.1 : ℕ) : ℝ) : ℂ) *
              (SphereLib.Slepian.sphericalHarmonic j θ φ *
                star (SphereLib.Slepian.sphericalHarmonic j θ' φ'))) := rfl
    rw [hconv]
    rw [wadd L f θ φ θ' φ' hθ0 hθπ hθ'0 hθ'π, ← hS]
  rw [hU, hV]
  have hsq : (((S : ℝ) : ℂ)) * (((S : ℝ) : ℂ)) = ((((S ^ 2 : ℝ)) : ℂ)) := by
    rw [← Complex.ofReal_mul, pow_two]
  rw [show (((S : ℝ) : ℂ)) * (((S : ℝ) : ℂ)) = ((((S ^ 2 : ℝ)) : ℂ)) from hsq]
  have hcast : ((I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
          (S ^ 2) * Real.sin θ * Real.sin θ' : ℝ) : ℂ)
      = (((I.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ)) *
          (((O.indicator (fun _ => (1 : ℝ)) (θ', φ') : ℝ) : ℂ)) *
          ((((S ^ 2 : ℝ)) : ℂ)) * (((Real.sin θ : ℝ) : ℂ)) * (((Real.sin θ' : ℝ) : ℂ)) :=
    (ofReal5 (I.indicator (fun _ => (1 : ℝ)) (θ, φ)) (O.indicator (fun _ => (1 : ℝ)) (θ', φ'))
      (S ^ 2) (Real.sin θ) (Real.sin θ')).symm
  rw [hW, hcast]
  ring

theorem pgI4_myF (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ)) (i j : SphereLib.Slepian.HarmonicIndex L) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 (myF L f I O i j)
      = (cvec L f i * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i)) *
        (cvec L f j * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j)) := by
  have h : myF L f I O i j
      = fun θ φ θ' φ' =>
          (cvec L f i * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L I j i θ φ) *
            (cvec L f j * SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L O i j θ' φ') := rfl
  rw [h]
  rw [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_prod]
  rw [pgI2_const_mul, pgI2_const_mul]

theorem fubini (L : ℕ) (f : ℕ → ℝ) (I O : Set (ℝ × ℝ)) (hI : MeasurableSet I)
    (hO : MeasurableSet O) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
        (fun θ φ θ' φ' =>
          ∑ i : SphereLib.Slepian.HarmonicIndex L, ∑ j : SphereLib.Slepian.HarmonicIndex L,
            myF L f I O i j θ φ θ' φ')
      = ∑ i : SphereLib.Slepian.HarmonicIndex L, ∑ j : SphereLib.Slepian.HarmonicIndex L,
          SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 (myF L f I O i j) := by
  have h1 : ∀ i : SphereLib.Slepian.HarmonicIndex L,
      MeasureTheory.Integrable
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          ∑ j : SphereLib.Slepian.HarmonicIndex L, myF L f I O i j w.1.1 w.1.2 w.2.1 w.2.2)
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4 := by
    intro i
    exact MeasureTheory.integrable_finsetSum Finset.univ
      (fun j _ => myF_integrable_box4 L f I O hI hO i j)
  have h2 : ∀ (i : SphereLib.Slepian.HarmonicIndex L) (θ φ : ℝ),
      MeasureTheory.Integrable
        (fun q : ℝ × ℝ => ∑ j : SphereLib.Slepian.HarmonicIndex L, myF L f I O i j θ φ q.1 q.2)
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox := by
    intro i θ φ
    exact MeasureTheory.integrable_finsetSum Finset.univ
      (fun j _ => myF_slice_integrable L f I O hI hO i j θ φ)
  have s1 : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
        (fun θ φ θ' φ' =>
          ∑ i : SphereLib.Slepian.HarmonicIndex L, ∑ j : SphereLib.Slepian.HarmonicIndex L,
            myF L f I O i j θ φ θ' φ')
      = ∑ i : SphereLib.Slepian.HarmonicIndex L,
          SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
            (fun θ φ θ' φ' =>
              ∑ j : SphereLib.Slepian.HarmonicIndex L, myF L f I O i j θ φ θ' φ') :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_sum
      (fun i θ φ θ' φ' =>
        ∑ j : SphereLib.Slepian.HarmonicIndex L, myF L f I O i j θ φ θ' φ') h1 h2
  rw [s1]
  have s2 : ∀ i : SphereLib.Slepian.HarmonicIndex L,
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
          (fun θ φ θ' φ' =>
            ∑ j : SphereLib.Slepian.HarmonicIndex L, myF L f I O i j θ φ θ' φ')
        = ∑ j : SphereLib.Slepian.HarmonicIndex L,
            SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 (myF L f I O i j) := by
    intro i
    exact SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_sum
      (fun j θ φ θ' φ' => myF L f I O i j θ φ θ' φ')
      (fun j => myF_integrable_box4 L f I O hI hO i j)
      (fun j θ φ => myF_slice_integrable L f I O hI hO i j θ φ)
  simp only [s2]

theorem uIcc_zero_pi {x : ℝ} (h : x ∈ Set.uIcc 0 Real.pi) : 0 ≤ x ∧ x ≤ Real.pi := by
  have h2 : Set.uIcc 0 Real.pi = Set.Icc 0 Real.pi :=
    Set.uIcc_of_le Real.pi_nonneg
  rw [h2] at h
  exact Set.mem_Icc.mp h

theorem main :
    ∀ (I O : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ), MeasurableSet I → MeasurableSet O →
      let K : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t
      (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
          SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L).trace =
        ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
            I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
              K (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
              Real.sin θ * Real.sin θ' : ℝ) : ℂ) := by
  intro I O L f hI hO
  have key : (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
        SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L).trace
      = (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R
          (fun θ φ θ' φ' =>
            I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
              ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
                (SphereLib.Slepian.legendrePoly l).eval
                  (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' *
                    Real.cos (φ - φ'))) ^ 2) *
              Real.sin θ * Real.sin θ')) : ℝ) : ℂ) := by
    rw [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_ofReal]
    rw [trace_exp L f I O]
    have hpt : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
          (fun θ φ θ' φ' =>
            ((I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
              ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
                (SphereLib.Slepian.legendrePoly l).eval
                  (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' *
                    Real.cos (φ - φ'))) ^ 2) *
              Real.sin θ * Real.sin θ' : ℝ) : ℂ))
        = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
            (fun θ φ θ' φ' =>
              ∑ i : SphereLib.Slepian.HarmonicIndex L, ∑ j : SphereLib.Slepian.HarmonicIndex L,
                myF L f I O i j θ φ θ' φ') :=
      pgI4_congr_on
        (fun θ φ θ' φ' hθ hφ hθ' hφ' =>
          (pointwise L f I O θ φ θ' φ'
            (uIcc_zero_pi hθ).1 (uIcc_zero_pi hθ).2 (uIcc_zero_pi hθ').1 (uIcc_zero_pi hθ').2).symm)
    rw [hpt]
    rw [fubini L f I O hI hO]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [pgI4_myF L f I O i j]
    rw [gram_eq L O i j, gram_eq L I j i]
    ring
  exact key


end SphereLib.Internal.Service.lean_service.MULTHS_whole
