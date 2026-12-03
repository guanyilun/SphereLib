import Mathlib
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.Internal.SpectrumInUnit
import SphereLib.Slepian.Internal.SphereOperator.Proof
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.Internal.CapGram
import SphereLib.Slepian.Internal.TotalVariance
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.BandCoefs
import SphereLib.Slepian.Internal.TotalVariance.CosParseval
import SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity

/-! The proof of `Slepian.VarianceAsCrossing` (goal PATCHGRAM of the Lean service). -/

namespace SphereLib.Slepian.Internal.VarianceAsCrossing.Proof


noncomputable def pgY (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ) : ℂ :=
  let l : ℕ := a.1
  let m : ℤ := (a.2 : ℤ) - (l : ℤ)
  (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)

noncomputable def pgChi (Ω : Set (ℝ × ℝ)) : ℝ → ℝ → ℝ := fun θ φ => Ω.indicator (fun _ => (1 : ℝ)) (θ, φ)

noncomputable def pgA (L : ℕ) (Ω : Set (ℝ × ℝ)) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1))
    (θ φ : ℝ) : ℂ :=
  ((pgChi Ω θ φ : ℝ) : ℂ) * pgY L a θ φ * star (pgY L b θ φ) * (Real.sin θ : ℂ)

noncomputable def pgB (L : ℕ) (Ω : Set (ℝ × ℝ)) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1))
    (θ φ : ℝ) : ℂ :=
  (1 - ((pgChi Ω θ φ : ℝ) : ℂ)) * star (pgY L a θ φ) * pgY L b θ φ * (Real.sin θ : ℂ)

noncomputable def pgI2 (F : ℝ → ℝ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ

noncomputable def pgI4 (F : ℝ → ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ'

noncomputable def pgI4R (F : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ'

noncomputable def pgK (L : ℕ) (θ φ θ' φ' : ℝ) : ℂ :=
  ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), pgY L a θ φ * star (pgY L a θ' φ')

noncomputable def pgG (L : ℕ) (Ω : Set (ℝ × ℝ)) :
    Matrix (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) ℂ :=
  fun a b => pgI2 (pgA L Ω a b)

noncomputable def pgM : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)

noncomputable def pgN : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))

noncomputable def pgBox : MeasureTheory.Measure (ℝ × ℝ) := pgM.prod pgN

noncomputable def pgBox4 : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) := pgBox.prod pgBox

theorem pg_chi_le (Ω : Set (ℝ × ℝ)) (θ φ : ℝ) : |pgChi Ω θ φ| ≤ 1 := by
  by_cases h : (θ, φ) ∈ Ω
  · have : pgChi Ω θ φ = 1 := by simp [pgChi, h]
    rw [this]
    simp
  · have : pgChi Ω θ φ = 0 := by simp [pgChi, h]
    rw [this]
    simp

theorem pg_chi_one_le (Ω : Set (ℝ × ℝ)) (θ φ : ℝ) : |1 - pgChi Ω θ φ| ≤ 1 := by
  by_cases h : (θ, φ) ∈ Ω
  · have : pgChi Ω θ φ = 1 := by simp [pgChi, h]
    rw [this]
    simp
  · have : pgChi Ω θ φ = 0 := by simp [pgChi, h]
    rw [this]
    simp

theorem pg_chi_one_norm (Ω : Set (ℝ × ℝ)) (θ φ : ℝ) :
    ‖(1 : ℂ) - ((pgChi Ω θ φ : ℝ) : ℂ)‖ ≤ 1 := by
  have h1 : ((1 : ℂ) - ((pgChi Ω θ φ : ℝ) : ℂ))
      = (((1 - pgChi Ω θ φ : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  rw [h1, Complex.norm_real, Real.norm_eq_abs]
  exact pg_chi_one_le Ω θ φ

theorem pg_assoc_bound (l k : ℕ) : ∃ C : ℝ, ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
    |SphereLib.Slepian.assocLegendreN l k x| ≤ C := by
  have h : ContinuousOn (SphereLib.Slepian.assocLegendreN l k) (Set.Icc (-1 : ℝ) 1) :=
    (SphereLib.Slepian.Internal.SpectrumInUnit.h0_assoc_continuous l k).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩

theorem pg_cos_mem (θ : ℝ) : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

theorem pgY_bound (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    ∃ M : ℝ, ∀ θ φ : ℝ, ‖pgY L a θ φ‖ ≤ M := by
  obtain ⟨C, hC⟩ := pg_assoc_bound a.1.val ((a.2 : ℤ) - ((a.1 : ℕ) : ℤ)).natAbs
  refine ⟨C / Real.sqrt (2 * Real.pi), fun θ φ => ?_⟩
  have hz : (Complex.I * (((a.2 : ℤ) - ((a.1 : ℕ) : ℤ) : ℤ) : ℂ) * ((φ : ℝ) : ℂ)).re = 0 := by
    push_cast
    simp [Complex.I_mul_re]
  have hnorm : ‖(SphereLib.Slepian.assocLegendreN a.1.val
      ((a.2 : ℤ) - ((a.1 : ℕ) : ℤ)).natAbs (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (((a.2 : ℤ) - ((a.1 : ℕ) : ℤ) : ℤ) : ℂ) * ((φ : ℝ) : ℂ)) /
      (Real.sqrt (2 * Real.pi) : ℂ)‖
      = |SphereLib.Slepian.assocLegendreN a.1.val
          ((a.2 : ℤ) - ((a.1 : ℕ) : ℤ)).natAbs (Real.cos θ)| / Real.sqrt (2 * Real.pi) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp, hz, Real.exp_zero, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hform : pgY L a θ φ
      = (SphereLib.Slepian.assocLegendreN a.1.val
          ((a.2 : ℤ) - ((a.1 : ℕ) : ℤ)).natAbs (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (((a.2 : ℤ) - ((a.1 : ℕ) : ℤ) : ℤ) : ℂ) * ((φ : ℝ) : ℂ)) /
      (Real.sqrt (2 * Real.pi) : ℂ) := rfl
  rw [hform, hnorm]
  have h1 : |SphereLib.Slepian.assocLegendreN a.1.val
      ((a.2 : ℤ) - ((a.1 : ℕ) : ℤ)).natAbs (Real.cos θ)| ≤ C := hC (Real.cos θ) (pg_cos_mem θ)
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  exact div_le_div_of_nonneg_right h1 (le_of_lt h2)

theorem pgA_bound (L : ℕ) (Ω : Set (ℝ × ℝ)) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    ∃ M : ℝ, ∀ θ φ : ℝ, ‖pgA L Ω a b θ φ‖ ≤ M := by
  obtain ⟨M₁, h₁⟩ := pgY_bound L a
  obtain ⟨M₂, h₂⟩ := pgY_bound L b
  refine ⟨M₁ * M₂, fun θ φ => ?_⟩
  simp only [pgA]
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  have e1 : |pgChi Ω θ φ| ≤ 1 := pg_chi_le Ω θ φ
  have e3 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have n1 : 0 ≤ ‖pgY L a θ φ‖ := norm_nonneg _
  have n2 : 0 ≤ ‖pgY L b θ φ‖ := norm_nonneg _
  have z1 : 0 ≤ M₁ := le_trans (norm_nonneg _) (h₁ 0 0)
  have z2 : 0 ≤ M₂ := le_trans (norm_nonneg _) (h₂ 0 0)
  have s1 : |pgChi Ω θ φ| * ‖pgY L a θ φ‖ ≤ 1 * M₁ :=
    mul_le_mul e1 (h₁ θ φ) n1 zero_le_one
  have s2 : |pgChi Ω θ φ| * ‖pgY L a θ φ‖ * ‖pgY L b θ φ‖ ≤ 1 * M₁ * M₂ :=
    mul_le_mul s1 (h₂ θ φ) n2 (mul_nonneg zero_le_one z1)
  calc |pgChi Ω θ φ| * ‖pgY L a θ φ‖ * ‖pgY L b θ φ‖ * |Real.sin θ|
      ≤ 1 * M₁ * M₂ * 1 :=
        mul_le_mul s2 e3 (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_one z1) z2)
    _ = M₁ * M₂ := by ring

theorem pgB_bound (L : ℕ) (Ω : Set (ℝ × ℝ)) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    ∃ M : ℝ, ∀ θ φ : ℝ, ‖pgB L Ω a b θ φ‖ ≤ M := by
  obtain ⟨M₁, h₁⟩ := pgY_bound L a
  obtain ⟨M₂, h₂⟩ := pgY_bound L b
  refine ⟨M₁ * M₂, fun θ φ => ?_⟩
  simp only [pgB]
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  have e1 : ‖(1 : ℂ) - ((pgChi Ω θ φ : ℝ) : ℂ)‖ ≤ 1 := pg_chi_one_norm Ω θ φ
  have e3 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have n1 : 0 ≤ ‖pgY L a θ φ‖ := norm_nonneg _
  have n2 : 0 ≤ ‖pgY L b θ φ‖ := norm_nonneg _
  have z1 : 0 ≤ M₁ := le_trans (norm_nonneg _) (h₁ 0 0)
  have z2 : 0 ≤ M₂ := le_trans (norm_nonneg _) (h₂ 0 0)
  have s1 : ‖(1 : ℂ) - ((pgChi Ω θ φ : ℝ) : ℂ)‖ * ‖pgY L a θ φ‖ ≤ 1 * M₁ :=
    mul_le_mul e1 (h₁ θ φ) n1 zero_le_one
  have s2 : ‖(1 : ℂ) - ((pgChi Ω θ φ : ℝ) : ℂ)‖ * ‖pgY L a θ φ‖ * ‖pgY L b θ φ‖ ≤ 1 * M₁ * M₂ :=
    mul_le_mul s1 (h₂ θ φ) n2 (mul_nonneg zero_le_one z1)
  calc ‖(1 : ℂ) - ((pgChi Ω θ φ : ℝ) : ℂ)‖ * ‖pgY L a θ φ‖ * ‖pgY L b θ φ‖ * |Real.sin θ|
      ≤ 1 * M₁ * M₂ * 1 :=
        mul_le_mul s2 e3 (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_one z1) z2)
    _ = M₁ * M₂ := by ring

theorem pgU_bound (L : ℕ) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    ∃ M : ℝ, ∀ θ φ : ℝ, ‖star (pgY L a θ φ) * pgY L b θ φ * (Real.sin θ : ℂ)‖ ≤ M := by
  obtain ⟨M₁, h₁⟩ := pgY_bound L a
  obtain ⟨M₂, h₂⟩ := pgY_bound L b
  refine ⟨M₁ * M₂, fun θ φ => ?_⟩
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  have e3 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have n1 : 0 ≤ ‖pgY L a θ φ‖ := norm_nonneg _
  have n2 : 0 ≤ ‖pgY L b θ φ‖ := norm_nonneg _
  have z1 : 0 ≤ M₁ := le_trans (norm_nonneg _) (h₁ 0 0)
  have z2 : 0 ≤ M₂ := le_trans (norm_nonneg _) (h₂ 0 0)
  have s1 : ‖pgY L a θ φ‖ * ‖pgY L b θ φ‖ ≤ M₁ * M₂ :=
    mul_le_mul (h₁ θ φ) (h₂ θ φ) n2 z1
  calc ‖pgY L a θ φ‖ * ‖pgY L b θ φ‖ * |Real.sin θ|
      ≤ M₁ * M₂ * 1 := mul_le_mul s1 e3 (abs_nonneg _) (mul_nonneg z1 z2)
    _ = M₁ * M₂ := by ring

theorem pgY_measurable (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    Measurable (fun p : ℝ × ℝ => pgY L a p.1 p.2) := by
  have hP : Continuous (fun x : ℝ => ((SphereLib.Slepian.assocLegendreN a.1.val
        ((a.2 : ℤ) - ((a.1 : ℕ) : ℤ)).natAbs x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (SphereLib.Slepian.Internal.SpectrumInUnit.h0_assoc_continuous _ _)
  have hcos : Continuous (fun p : ℝ × ℝ => Real.cos p.1) :=
    Real.continuous_cos.comp continuous_fst
  have hexp : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * (((a.2 : ℤ) - ((a.1 : ℕ) : ℤ) : ℤ) : ℂ) * ((p.2 : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (by
      have h1 : Continuous (fun p : ℝ × ℝ => (Complex.I *
          (((a.2 : ℤ) - ((a.1 : ℕ) : ℤ) : ℤ) : ℂ)) : ℝ × ℝ → ℂ) := continuous_const
      have h2 : Continuous (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_snd
      exact h1.mul h2)
  have hform : (fun p : ℝ × ℝ => pgY L a p.1 p.2)
      = fun p : ℝ × ℝ => ((SphereLib.Slepian.assocLegendreN a.1.val
            ((a.2 : ℤ) - ((a.1 : ℕ) : ℤ)).natAbs (Real.cos p.1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((a.2 : ℤ) - ((a.1 : ℕ) : ℤ) : ℤ) : ℂ) * ((p.2 : ℝ) : ℂ)) /
          (Real.sqrt (2 * Real.pi) : ℂ) := rfl
  rw [hform]
  exact (((hP.comp hcos).mul hexp).div_const _).measurable

theorem pg_chi_measurable (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) :
    Measurable (fun p : ℝ × ℝ => ((pgChi Ω p.1 p.2 : ℝ) : ℂ)) := by
  have h1 : Measurable (fun p : ℝ × ℝ => pgChi Ω p.1 p.2) := by
    show Measurable (Ω.indicator (fun _ => (1 : ℝ)))
    exact Measurable.indicator measurable_const hΩ
  show Measurable (fun p : ℝ × ℝ => Complex.ofReal (pgChi Ω p.1 p.2))
  exact Complex.continuous_ofReal.measurable.comp h1

theorem pg_sin_measurable : Measurable (fun p : ℝ × ℝ => (Real.sin p.1 : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp ((Real.continuous_sin.comp continuous_fst).measurable)

theorem pgA_measurable (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    Measurable (fun p : ℝ × ℝ => pgA L Ω a b p.1 p.2) := by
  have h1 := pg_chi_measurable Ω hΩ
  have h2 := pgY_measurable L a
  have h3 : Measurable (fun p : ℝ × ℝ => star (pgY L b p.1 p.2)) :=
    continuous_star.measurable.comp (pgY_measurable L b)
  have h4 := pg_sin_measurable
  have : (fun p : ℝ × ℝ => pgA L Ω a b p.1 p.2)
      = fun p : ℝ × ℝ => ((pgChi Ω p.1 p.2 : ℝ) : ℂ) * pgY L a p.1 p.2
          * star (pgY L b p.1 p.2) * (Real.sin p.1 : ℂ) := rfl
  rw [this]
  exact ((h1.mul h2).mul h3).mul h4

theorem pgB_measurable (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    Measurable (fun p : ℝ × ℝ => pgB L Ω a b p.1 p.2) := by
  have h1 : Measurable (fun p : ℝ × ℝ => (1 : ℂ) - ((pgChi Ω p.1 p.2 : ℝ) : ℂ)) :=
    measurable_const.sub (pg_chi_measurable Ω hΩ)
  have h2 : Measurable (fun p : ℝ × ℝ => star (pgY L a p.1 p.2)) :=
    continuous_star.measurable.comp (pgY_measurable L a)
  have h3 := pgY_measurable L b
  have h4 := pg_sin_measurable
  have : (fun p : ℝ × ℝ => pgB L Ω a b p.1 p.2)
      = fun p : ℝ × ℝ => (1 - ((pgChi Ω p.1 p.2 : ℝ) : ℂ)) * star (pgY L a p.1 p.2)
          * pgY L b p.1 p.2 * (Real.sin p.1 : ℂ) := rfl
  rw [this]
  exact ((h1.mul h2).mul h3).mul h4

theorem pg_volume_box : MeasureTheory.volume
    (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ≠ ⊤ := by
  have h : MeasureTheory.volume (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi))
      = MeasureTheory.volume (Set.Ioc (0 : ℝ) Real.pi) *
        MeasureTheory.volume (Set.Ioc 0 (2 * Real.pi)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  rw [h, Real.volume_Ioc, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem pg_integrable_box {f : ℝ × ℝ → ℂ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ p : ℝ × ℝ, ‖f p‖ ≤ M) : MeasureTheory.Integrable f pgBox := by
  have h : pgBox = MeasureTheory.volume.restrict
      (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) := by
    rw [pgBox, pgM, pgN, MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.volume_eq_prod]
  rw [h]
  exact MeasureTheory.Measure.integrableOn_of_bounded pg_volume_box hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hM)

theorem pg_volume_box4 : MeasureTheory.volume
    ((Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ×ˢ
      (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi))) ≠ ⊤ := by
  have h : MeasureTheory.volume
      ((Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ×ˢ
        (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)))
      = MeasureTheory.volume (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) *
        MeasureTheory.volume (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  rw [h]
  exact ENNReal.mul_ne_top pg_volume_box pg_volume_box

theorem pg_integrable_box4 {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), ‖f p‖ ≤ M) : MeasureTheory.Integrable f pgBox4 := by
  have h : pgBox4 = MeasureTheory.volume.restrict
      ((Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ×ˢ
        (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi))) := by
    rw [pgBox4, pgBox, pgM, pgN, MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.volume_eq_prod]
  rw [h]
  exact MeasureTheory.Measure.integrableOn_of_bounded pg_volume_box4 hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hM)

theorem pgAB_measurable (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => pgA L Ω a b w.1.1 w.1.2 * pgB L Ω a b w.2.1 w.2.2) := by
  have hA := pgA_measurable L Ω hΩ a b
  have hB := pgB_measurable L Ω hΩ a b
  have : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => pgA L Ω a b w.1.1 w.1.2 * pgB L Ω a b w.2.1 w.2.2)
      = (fun p : ℝ × ℝ => pgA L Ω a b p.1 p.2) ∘ Prod.fst
          * ((fun p : ℝ × ℝ => pgB L Ω a b p.1 p.2) ∘ Prod.snd) := rfl
  rw [this]
  exact (hA.comp measurable_fst).mul (hB.comp measurable_snd)

theorem pgAB_bound (L : ℕ) (Ω : Set (ℝ × ℝ)) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    ∃ M : ℝ, ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      ‖pgA L Ω a b w.1.1 w.1.2 * pgB L Ω a b w.2.1 w.2.2‖ ≤ M := by
  obtain ⟨M₁, h₁⟩ := pgA_bound L Ω a b
  obtain ⟨M₂, h₂⟩ := pgB_bound L Ω a b
  refine ⟨M₁ * M₂, fun w => ?_⟩
  rw [norm_mul]
  have n1 : 0 ≤ ‖pgA L Ω a b w.1.1 w.1.2‖ := norm_nonneg _
  have n2 : 0 ≤ ‖pgB L Ω a b w.2.1 w.2.2‖ := norm_nonneg _
  have z1 : 0 ≤ M₁ := le_trans (norm_nonneg _) (h₁ 0 0)
  exact mul_le_mul (h₁ w.1.1 w.1.2) (h₂ w.2.1 w.2.2) n2 z1

theorem pgAB_integrable (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => pgA L Ω a b w.1.1 w.1.2 * pgB L Ω a b w.2.1 w.2.2) pgBox4 := by
  obtain ⟨M, hM⟩ := pgAB_bound L Ω a b
  exact pg_integrable_box4 (pgAB_measurable L Ω hΩ a b) hM

theorem pgA_integrable (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => pgA L Ω a b p.1 p.2) pgBox := by
  obtain ⟨M, hM⟩ := pgA_bound L Ω a b
  exact pg_integrable_box (pgA_measurable L Ω hΩ a b) (fun p => hM p.1 p.2)

theorem pgB_integrable (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => pgB L Ω a b p.1 p.2) pgBox := by
  obtain ⟨M, hM⟩ := pgB_bound L Ω a b
  exact pg_integrable_box (pgB_measurable L Ω hΩ a b) (fun p => hM p.1 p.2)

theorem pgN_sfinite : MeasureTheory.SFinite pgN :=
  show MeasureTheory.SFinite (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) from
    inferInstance

theorem pgM_sfinite : MeasureTheory.SFinite pgM :=
  show MeasureTheory.SFinite (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) from
    inferInstance

theorem pgBox_sfinite : MeasureTheory.SFinite pgBox :=
  show MeasureTheory.SFinite ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
    (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))) from inferInstance

theorem pgI2_congr {F G : ℝ → ℝ → ℂ} (h : ∀ θ φ, F θ φ = G θ φ) : pgI2 F = pgI2 G := by
  simp only [pgI2]
  exact intervalIntegral.integral_congr (fun θ _ =>
    intervalIntegral.integral_congr (fun φ _ => h θ φ))

theorem pgI4_congr {F G : ℝ → ℝ → ℝ → ℝ → ℂ} (h : ∀ θ φ θ' φ', F θ φ θ' φ' = G θ φ θ' φ') :
    pgI4 F = pgI4 G := by
  simp only [pgI4]
  exact intervalIntegral.integral_congr (fun θ _ =>
    intervalIntegral.integral_congr (fun φ _ =>
      intervalIntegral.integral_congr (fun θ' _ =>
        intervalIntegral.integral_congr (fun φ' _ => h θ φ θ' φ'))))

theorem pgI2_eq (F : ℝ → ℝ → ℂ)
    (h : MeasureTheory.Integrable (fun p : ℝ × ℝ => F p.1 p.2) pgBox) :
    pgI2 F = ∫ p : ℝ × ℝ, F p.1 p.2 ∂pgBox := by
  haveI := pgN_sfinite
  haveI := pgM_sfinite
  have hle : pgI2 F = ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi), F θ φ := by
    show (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ)
      = ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi), F θ φ
    have i1 : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ)
        = (∫ φ in Set.Ioc 0 (2 * Real.pi), F θ φ) := fun θ =>
      intervalIntegral.integral_of_le Real.two_pi_pos.le
    have a1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ)
        = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi), F θ φ) :=
      intervalIntegral.integral_congr (fun θ _ => i1 θ)
    have a2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi), F θ φ)
        = (∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi), F θ φ) :=
      intervalIntegral.integral_of_le Real.pi_nonneg
    exact a1.trans a2
  rw [hle]
  exact (MeasureTheory.integral_prod (fun p : ℝ × ℝ => F p.1 p.2) h).symm

theorem pgI2_sub {F G : ℝ → ℝ → ℂ}
    (hF : MeasureTheory.Integrable (fun p : ℝ × ℝ => F p.1 p.2) pgBox)
    (hG : MeasureTheory.Integrable (fun p : ℝ × ℝ => G p.1 p.2) pgBox) :
    pgI2 (fun θ φ => F θ φ - G θ φ) = pgI2 F - pgI2 G := by
  rw [pgI2_eq _ hF, pgI2_eq _ hG, pgI2_eq]
  · exact MeasureTheory.integral_sub hF hG
  · exact hF.sub hG

theorem pgI4_ofReal (F : ℝ → ℝ → ℝ → ℝ → ℝ) :
    ((pgI4R F : ℝ) : ℂ) = pgI4 (fun θ φ θ' φ' => (F θ φ θ' φ' : ℂ)) := by
  simp only [pgI4R, pgI4, intervalIntegral.integral_ofReal]

theorem pgI4_prod (P Q : ℝ → ℝ → ℂ) :
    pgI4 (fun θ φ θ' φ' => P θ φ * Q θ' φ') = pgI2 P * pgI2 Q := by
  show (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), P θ φ * Q θ' φ')
    = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), P θ φ)
      * (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ')
  have h1 : ∀ θ φ θ', (∫ φ' in (0 : ℝ)..(2 * Real.pi), P θ φ * Q θ' φ')
      = P θ φ * ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ' := fun θ φ θ' =>
    intervalIntegral.integral_const_mul _ _
  have h2 : ∀ θ φ, (∫ θ' in (0 : ℝ)..Real.pi, P θ φ * ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ')
      = P θ φ * ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ' := fun θ φ =>
    intervalIntegral.integral_const_mul _ _
  have h3 : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        P θ φ * (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ'))
      = (∫ φ in (0 : ℝ)..(2 * Real.pi), P θ φ) *
        (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ') := fun θ =>
    intervalIntegral.integral_mul_const _ _
  have h4 : (∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), P θ φ) *
          (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ'))
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), P θ φ) *
        (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ') :=
    intervalIntegral.integral_mul_const _ _
  have e1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), P θ φ * Q θ' φ')
      = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          P θ φ * (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ') := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    show (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), P θ φ * Q θ' φ')
      = P θ φ * (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ')
    have j1 : (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), P θ φ * Q θ' φ')
        = ∫ θ' in (0 : ℝ)..Real.pi, P θ φ * (∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ') := by
      apply intervalIntegral.integral_congr
      intro θ' _
      show (∫ φ' in (0 : ℝ)..(2 * Real.pi), P θ φ * Q θ' φ')
        = P θ φ * (∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ')
      exact h1 θ φ θ'
    rw [j1]
    exact h2 θ φ
  have e2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      P θ φ * (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ'))
      = ∫ θ in (0 : ℝ)..Real.pi,
          (∫ φ in (0 : ℝ)..(2 * Real.pi), P θ φ) *
            (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ') := by
    apply intervalIntegral.integral_congr
    intro θ _
    show (∫ φ in (0 : ℝ)..(2 * Real.pi),
        P θ φ * (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ'))
      = (∫ φ in (0 : ℝ)..(2 * Real.pi), P θ φ) *
        (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q θ' φ')
    exact h3 θ
  rw [e1, e2, h4]

theorem pgI4_eq (F : ℝ → ℝ → ℝ → ℝ → ℂ)
    (h : MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2) pgBox4)
    (hs : ∀ θ φ, MeasureTheory.Integrable (fun q : ℝ × ℝ => F θ φ q.1 q.2) pgBox) :
    pgI4 F = ∫ w : (ℝ × ℝ) × (ℝ × ℝ), F w.1.1 w.1.2 w.2.1 w.2.2 ∂pgBox4 := by
  haveI := pgN_sfinite
  haveI := pgM_sfinite
  haveI := pgBox_sfinite
  set f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun w => F w.1.1 w.1.2 w.2.1 w.2.2
  have hA : (∫ w : (ℝ × ℝ) × (ℝ × ℝ), f w ∂pgBox4)
      = ∫ p : ℝ × ℝ, (∫ q : ℝ × ℝ, f (p, q) ∂pgBox) ∂pgBox :=
    MeasureTheory.integral_prod f h
  have hB : (∫ p : ℝ × ℝ, (∫ q : ℝ × ℝ, f (p, q) ∂pgBox) ∂pgBox)
      = ∫ θ : ℝ, ∫ φ : ℝ, (∫ q : ℝ × ℝ, f ((θ, φ), q) ∂pgBox) ∂pgN ∂pgM :=
    MeasureTheory.integral_prod (fun p : ℝ × ℝ => ∫ q : ℝ × ℝ, f (p, q) ∂pgBox)
      (MeasureTheory.Integrable.integral_prod_left h)
  have hC : ∀ θ φ, (∫ q : ℝ × ℝ, f ((θ, φ), q) ∂pgBox)
      = ∫ θ' : ℝ, ∫ φ' : ℝ, F θ φ θ' φ' ∂pgN ∂pgM := by
    intro θ φ
    have hC0 : (∫ q : ℝ × ℝ, f ((θ, φ), q) ∂pgBox)
        = ∫ q : ℝ × ℝ, F θ φ q.1 q.2 ∂pgBox := rfl
    rw [hC0]
    exact MeasureTheory.integral_prod (fun q : ℝ × ℝ => F θ φ q.1 q.2) (hs θ φ)
  have hD : (∫ θ : ℝ, ∫ φ : ℝ, (∫ q : ℝ × ℝ, f ((θ, φ), q) ∂pgBox) ∂pgN ∂pgM)
      = ∫ θ : ℝ, ∫ φ : ℝ, (∫ θ' : ℝ, ∫ φ' : ℝ, F θ φ θ' φ' ∂pgN ∂pgM) ∂pgN ∂pgM :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun θ =>
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun φ => hC θ φ))))
  have hE : pgI4 F
      = ∫ θ : ℝ, ∫ φ : ℝ, ∫ θ' : ℝ, ∫ φ' : ℝ, F θ φ θ' φ' ∂pgN ∂pgM ∂pgN ∂pgM := by
    show (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
      = ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi),
          ∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ'
    have i1 : ∀ θ φ θ', (∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
        = (∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ') := fun θ φ θ' =>
      intervalIntegral.integral_of_le Real.two_pi_pos.le
    have i2 : ∀ θ φ, (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
        = (∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ') := by
      intro θ φ
      have b1 : (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
          = (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ') :=
        intervalIntegral.integral_congr (fun θ' _ => i1 θ φ θ')
      have b2 : (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ')
          = (∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ') :=
        intervalIntegral.integral_of_le Real.pi_nonneg
      exact b1.trans b2
    have i3 : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
        = (∫ φ in Set.Ioc 0 (2 * Real.pi),
          ∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ') := by
      intro θ
      have c1 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
          = (∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ') :=
        intervalIntegral.integral_congr (fun φ _ => i2 θ φ)
      have c2 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ')
          = (∫ φ in Set.Ioc 0 (2 * Real.pi),
            ∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ') :=
        intervalIntegral.integral_of_le Real.two_pi_pos.le
      exact c1.trans c2
    have d1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
        = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi),
          ∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ') :=
      intervalIntegral.integral_congr (fun θ _ => i3 θ)
    have d2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi),
        ∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ')
        = (∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi),
          ∫ θ' in Set.Ioc (0 : ℝ) Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), F θ φ θ' φ') :=
      intervalIntegral.integral_of_le Real.pi_nonneg
    exact d1.trans d2
  rw [hE, ← hD, ← hB, ← hA]

theorem pgI4_sum {ι : Type} [Fintype ι] (G : ι → ℝ → ℝ → ℝ → ℝ → ℂ)
    (h : ∀ p : ι, MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G p w.1.1 w.1.2 w.2.1 w.2.2) pgBox4)
    (hs : ∀ p θ φ, MeasureTheory.Integrable (fun q : ℝ × ℝ => G p θ φ q.1 q.2) pgBox) :
    pgI4 (fun θ φ θ' φ' => ∑ p : ι, G p θ φ θ' φ') = ∑ p : ι, pgI4 (G p) := by
  have hsum : MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ∑ p : ι, G p w.1.1 w.1.2 w.2.1 w.2.2) pgBox4 :=
    MeasureTheory.integrable_finsetSum Finset.univ (fun p _ => h p)
  have hssum : ∀ θ φ, MeasureTheory.Integrable
      (fun q : ℝ × ℝ => ∑ p : ι, G p θ φ q.1 q.2) pgBox := fun θ φ =>
    MeasureTheory.integrable_finsetSum Finset.univ (fun p _ => hs p θ φ)
  rw [pgI4_eq _ hsum hssum]
  have h2 : (∫ w : (ℝ × ℝ) × (ℝ × ℝ), (∑ p : ι, G p w.1.1 w.1.2 w.2.1 w.2.2) ∂pgBox4)
      = ∑ p : ι, ∫ w : (ℝ × ℝ) × (ℝ × ℝ), G p w.1.1 w.1.2 w.2.1 w.2.2 ∂pgBox4 :=
    MeasureTheory.integral_finsetSum Finset.univ (fun p _ => h p)
  rw [h2]
  exact Finset.sum_congr rfl (fun p _ => (pgI4_eq (G p) (h p) (hs p)).symm)

theorem pg_delta (L : ℕ) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      pgY L a θ φ * star (pgY L b θ φ) * (Real.sin θ : ℂ)) = if a = b then (1 : ℂ) else 0 := by
  have h := congrFun (congrFun (SphereLib.Slepian.Internal.SphereOperator.Proof.sph_one L) a) b
  simp only [Matrix.one_apply] at h
  exact h

theorem pg_delta_star (L : ℕ) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    pgI2 (fun θ φ => star (pgY L a θ φ) * pgY L b θ φ * (Real.sin θ : ℂ))
      = if a = b then (1 : ℂ) else 0 := by
  have h : pgI2 (fun θ φ => star (pgY L a θ φ) * pgY L b θ φ * (Real.sin θ : ℂ))
      = pgI2 (fun θ φ => pgY L b θ φ * star (pgY L a θ φ) * (Real.sin θ : ℂ)) :=
    pgI2_congr (fun θ φ => by ring)
  rw [h]
  have h2 : pgI2 (fun θ φ => pgY L b θ φ * star (pgY L a θ φ) * (Real.sin θ : ℂ))
      = if b = a then (1 : ℂ) else 0 := pg_delta L b a
  rw [h2]
  by_cases hab : a = b
  · rw [hab]
  · have hba : ¬ b = a := fun h => hab h.symm
    rw [if_neg hab, if_neg hba]

theorem pgB_split (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    pgI2 (pgB L Ω a b) = (if a = b then (1 : ℂ) else 0) - pgG L Ω b a := by
  have hform : pgB L Ω a b
      = fun θ φ => (star (pgY L a θ φ) * pgY L b θ φ * (Real.sin θ : ℂ))
          - ((pgChi Ω θ φ : ℝ) : ℂ) * star (pgY L a θ φ) * pgY L b θ φ * (Real.sin θ : ℂ) := by
    funext θ φ
    simp only [pgB]
    ring
  have hU : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => star (pgY L a p.1 p.2) * pgY L b p.1 p.2 * (Real.sin p.1 : ℂ)) pgBox := by
    obtain ⟨M, hM⟩ := pgU_bound L a b
    refine pg_integrable_box ?_ (fun p => hM p.1 p.2)
    have h1 : Measurable (fun p : ℝ × ℝ => star (pgY L a p.1 p.2)) :=
      continuous_star.measurable.comp (pgY_measurable L a)
    exact ((h1.mul (pgY_measurable L b)).mul pg_sin_measurable)
  have hV : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => ((pgChi Ω p.1 p.2 : ℝ) : ℂ) * star (pgY L a p.1 p.2) *
        pgY L b p.1 p.2 * (Real.sin p.1 : ℂ)) pgBox := by
    obtain ⟨M, hM⟩ := pgA_bound L Ω b a
    have hb : ∀ p : ℝ × ℝ,
        ‖((pgChi Ω p.1 p.2 : ℝ) : ℂ) * star (pgY L a p.1 p.2) *
          pgY L b p.1 p.2 * (Real.sin p.1 : ℂ)‖ ≤ M := by
      intro p
      have e : ((pgChi Ω p.1 p.2 : ℝ) : ℂ) * star (pgY L a p.1 p.2) *
          pgY L b p.1 p.2 * (Real.sin p.1 : ℂ) = pgA L Ω b a p.1 p.2 := by
        simp only [pgA]
        ring
      rw [e]
      exact hM p.1 p.2
    refine pg_integrable_box ?_ hb
    have h1 := pg_chi_measurable Ω hΩ
    have h2 : Measurable (fun p : ℝ × ℝ => star (pgY L a p.1 p.2)) :=
      continuous_star.measurable.comp (pgY_measurable L a)
    exact ((h1.mul h2).mul (pgY_measurable L b)).mul pg_sin_measurable
  rw [hform, pgI2_sub hU hV]
  have hU2 : pgI2 (fun θ φ => star (pgY L a θ φ) * pgY L b θ φ * (Real.sin θ : ℂ))
      = (if a = b then (1 : ℂ) else 0) := pg_delta_star L a b
  have hV2 : pgI2 (fun θ φ => ((pgChi Ω θ φ : ℝ) : ℂ) * star (pgY L a θ φ) *
        pgY L b θ φ * (Real.sin θ : ℂ))
      = pgG L Ω b a := by
    have : (fun θ φ => ((pgChi Ω θ φ : ℝ) : ℂ) * star (pgY L a θ φ) *
        pgY L b θ φ * (Real.sin θ : ℂ)) = pgA L Ω b a := by
      funext θ φ
      simp only [pgA]
      ring
    rw [this]
    rfl
  rw [hU2, hV2]

theorem pg_expand (L : ℕ) (Ω : Set (ℝ × ℝ)) (θ φ θ' φ' : ℝ) :
    ((pgChi Ω θ φ * (1 - pgChi Ω θ' φ') * ‖pgK L θ φ θ' φ'‖ ^ 2
        * Real.sin θ * Real.sin θ' : ℝ) : ℂ)
      = ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            pgA L Ω a b θ φ * pgB L Ω a b θ' φ' := by
  have hcast : ((pgChi Ω θ φ * (1 - pgChi Ω θ' φ') * ‖pgK L θ φ θ' φ'‖ ^ 2
        * Real.sin θ * Real.sin θ' : ℝ) : ℂ)
      = ((pgChi Ω θ φ : ℝ) : ℂ) * (1 - ((pgChi Ω θ' φ' : ℝ) : ℂ))
          * ((‖pgK L θ φ θ' φ'‖ ^ 2 : ℝ) : ℂ)
          * ((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ' : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
  rw [hcast]
  have hconj : ((‖pgK L θ φ θ' φ'‖ ^ 2 : ℝ) : ℂ)
      = pgK L θ φ θ' φ' * star (pgK L θ φ θ' φ') := by
    rw [Complex.ofReal_pow, Complex.star_def]
    exact (Complex.mul_conj' (pgK L θ φ θ' φ')).symm
  rw [hconj]
  have hstar : star (pgK L θ φ θ' φ')
      = ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          pgY L a θ' φ' * star (pgY L a θ φ) := by
    simp only [pgK, star_sum, star_mul, star_star]
  rw [hstar]
  have hpmul : pgK L θ φ θ' φ' *
        (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), pgY L a θ' φ' * star (pgY L a θ φ))
      = ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            (pgY L a θ φ * star (pgY L a θ' φ')) * (pgY L b θ' φ' * star (pgY L b θ φ)) := by
    simp only [pgK]
    exact Finset.sum_mul_sum _ _ _ _
  rw [hpmul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [pgA, pgB]
  ring

theorem pg_trace (L : ℕ) (Ω : Set (ℝ × ℝ)) :
    (pgG L Ω - pgG L Ω * pgG L Ω).trace
      = (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), pgG L Ω a a)
        - ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), pgG L Ω a b * pgG L Ω b a := by
  rw [Matrix.trace_sub]
  have h1 : (pgG L Ω).trace = ∑ a, pgG L Ω a a := by
    simp only [Matrix.trace, Matrix.diag_apply]
  have h2 : (pgG L Ω * pgG L Ω).trace = ∑ a, ∑ b, pgG L Ω a b * pgG L Ω b a := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [h1, h2]

theorem pg_final (L : ℕ) (Ω : Set (ℝ × ℝ)) :
    (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        pgG L Ω a b * ((if a = b then (1 : ℂ) else 0) - pgG L Ω b a))
      = (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), pgG L Ω a a)
        - ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), pgG L Ω a b * pgG L Ω b a := by
  have key : ∀ a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      pgG L Ω a b * ((if a = b then (1 : ℂ) else 0) - pgG L Ω b a)
        = (if a = b then pgG L Ω a a else 0) - pgG L Ω a b * pgG L Ω b a := by
    intro a b
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg h, if_neg h]
      ring
  have step1 : (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        pgG L Ω a b * ((if a = b then (1 : ℂ) else 0) - pgG L Ω b a))
      = (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            ((if a = b then pgG L Ω a a else 0) - pgG L Ω a b * pgG L Ω b a)) :=
    by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact key a b
  rw [step1]
  have hi : (fun a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1) =>
      ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        ((if a = b then pgG L Ω a a else 0) - pgG L Ω a b * pgG L Ω b a))
      = fun a => (∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), ((if a = b then pgG L Ω a a else 0)))
          - (∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), (pgG L Ω a b * pgG L Ω b a)) := by
    funext a
    exact Finset.sum_sub_distrib _ _
  rw [hi, Finset.sum_sub_distrib]
  apply congrArg (fun x : ℂ => x - (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
    ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), pgG L Ω a b * pgG L Ω b a))
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hite : (∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      (if a = b then pgG L Ω a a else 0))
      = ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        (if b = a then (fun _ => pgG L Ω a a) b else 0) := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : a = b
    · subst h
      simp
    · have h2 : b ≠ a := fun t => h t.symm
      simp [h, h2]
  rw [hite, Finset.sum_ite_eq']
  simp

theorem pg_core (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) :
    ((pgI4R (fun θ φ θ' φ' => pgChi Ω θ φ * (1 - pgChi Ω θ' φ') * ‖pgK L θ φ θ' φ'‖ ^ 2
        * Real.sin θ * Real.sin θ') : ℝ) : ℂ)
      = ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            pgG L Ω a b * ((if a = b then (1 : ℂ) else 0) - pgG L Ω b a) := by
  rw [pgI4_ofReal]
  have hexp : (fun θ φ θ' φ' => ((pgChi Ω θ φ * (1 - pgChi Ω θ' φ') * ‖pgK L θ φ θ' φ'‖ ^ 2
        * Real.sin θ * Real.sin θ' : ℝ) : ℂ))
      = fun θ φ θ' φ' => ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            pgA L Ω a b θ φ * pgB L Ω a b θ' φ' :=
    funext fun θ => funext fun φ => funext fun θ' => funext fun φ' => pg_expand L Ω θ φ θ' φ'
  rw [hexp]
  have hAB1 : ∀ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      MeasureTheory.Integrable
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            pgA L Ω a b w.1.1 w.1.2 * pgB L Ω a b w.2.1 w.2.2) pgBox4 := by
    intro a
    exact MeasureTheory.integrable_finsetSum Finset.univ
      (fun b _ => pgAB_integrable L Ω hΩ a b)
  have hAB2 : ∀ (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ),
      MeasureTheory.Integrable
        (fun q : ℝ × ℝ => ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          pgA L Ω a b θ φ * pgB L Ω a b q.1 q.2) pgBox := by
    intro a θ φ
    exact MeasureTheory.integrable_finsetSum Finset.univ
      (fun b _ => (pgB_integrable L Ω hΩ a b).const_mul (pgA L Ω a b θ φ))
  have s1 : pgI4 (fun θ φ θ' φ' =>
        ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            pgA L Ω a b θ φ * pgB L Ω a b θ' φ')
      = ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        pgI4 (fun θ φ θ' φ' =>
          ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            pgA L Ω a b θ φ * pgB L Ω a b θ' φ') :=
    pgI4_sum (fun a θ φ θ' φ' =>
      ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        pgA L Ω a b θ φ * pgB L Ω a b θ' φ') hAB1 hAB2
  rw [s1]
  have s2 : ∀ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      pgI4 (fun θ φ θ' φ' =>
        ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          pgA L Ω a b θ φ * pgB L Ω a b θ' φ')
      = ∑ b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        pgI4 (fun θ φ θ' φ' => pgA L Ω a b θ φ * pgB L Ω a b θ' φ') := by
    intro a
    exact pgI4_sum (fun b θ φ θ' φ' => pgA L Ω a b θ φ * pgB L Ω a b θ' φ')
      (fun b => pgAB_integrable L Ω hΩ a b)
      (fun b θ φ => (pgB_integrable L Ω hΩ a b).const_mul (pgA L Ω a b θ φ))
  simp only [s2]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [pgI4_prod, pgB_split L Ω hΩ a b]
  rfl

theorem main (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) :
  let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
  let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
    let l : ℕ := a.1
    let m : ℤ := (a.2 : ℤ) - (l : ℤ)
    (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
  let χ : ℝ → ℝ → ℝ := fun θ φ => Ω.indicator (fun _ => (1 : ℝ)) (θ, φ)
  let G : Matrix ι ι ℂ := fun a b =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (χ θ φ : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
  (G - G * G).trace =
    ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          χ θ φ * (1 - χ θ' φ') * ‖∑ a, Y a θ φ * star (Y a θ' φ')‖ ^ 2 * Real.sin θ * Real.sin θ' : ℝ) : ℂ) := by
  show (pgG L Ω - pgG L Ω * pgG L Ω).trace =
    ((pgI4R (fun θ φ θ' φ' => pgChi Ω θ φ * (1 - pgChi Ω θ' φ') * ‖pgK L θ φ θ' φ'‖ ^ 2
      * Real.sin θ * Real.sin θ') : ℝ) : ℂ)
  rw [pg_trace L Ω, pg_core L Ω hΩ]
  exact (pg_final L Ω).symm


end SphereLib.Slepian.Internal.VarianceAsCrossing.Proof
