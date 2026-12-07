import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.COMPCROSS_whole
open Matrix

/-! leaf UNIONCROSS_whole of blueprint UNIONCROSS -/

namespace SphereLib.Internal.Service.lean_service.UNIONCROSS_whole

-- UNIONCROSS_whole: crossingBound is subadditive under union (GT §3).
-- Reuses the measure-theoretic infrastructure of SphereLib.Internal.Service.lean_service.COMPCROSS_whole
-- (cboxM, comp_box4, comp_iter4, comp_full_meas, comp_ind_bound, comp_abs5).

noncomputable def ucS : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ×ˢ
    (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi))

theorem ucS_eq : ucS =
    (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ×ˢ
      (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) := rfl

theorem ucS_measurable : MeasurableSet ucS := by
  rw [ucS_eq]
  exact MeasurableSet.prod (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)
    (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)

-- the doubled box measure is Lebesgue measure restricted to the box
theorem uc_box4_restrict :
    MeasureTheory.Measure.prod
        (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM)
        (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) =
      (MeasureTheory.Measure.prod (MeasureTheory.volume.prod MeasureTheory.volume)
          (MeasureTheory.volume.prod MeasureTheory.volume)).restrict ucS := by
  have h : SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM =
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
        (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := rfl
  rw [h]
  rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
  rw [ucS_eq]

-- the 4-fold iterated interval integral is a single integral on the doubled box
theorem uc_int4_eq (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hMF : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)) (M : ℝ)
    (hBF : ∀ θ φ θ' φ' : ℝ, |F θ φ θ' φ'| ≤ M) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ') =
    (∫ w : (ℝ × ℝ) × (ℝ × ℝ), F w.1.1 w.1.2 w.2.1 w.2.2 ∂MeasureTheory.Measure.prod
      SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
      SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) := by
  have hSF : MeasureTheory.SFinite
      SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM := by
    unfold SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
    infer_instance
  have h1 := SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_iter4 F hMF M hBF
  have h2 := MeasureTheory.integral_integral
    (f := fun x y : ℝ × ℝ => F x.1 x.2 y.1 y.2)
    (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_box4 F hMF M hBF)
  exact h1.trans h2

-- additivity of the 4-fold iterated interval integral
theorem uc_int4_add {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hMF : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2))
    (hMG : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2))
    (MF MG : ℝ) (hBF : ∀ θ φ θ' φ' : ℝ, |F θ φ θ' φ'| ≤ MF)
    (hBG : ∀ θ φ θ' φ' : ℝ, |G θ φ θ' φ'| ≤ MG) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ' + G θ φ θ' φ') =
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ') +
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), G θ φ θ' φ') := by
  have hMs : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      F w.1.1 w.1.2 w.2.1 w.2.2 + G w.1.1 w.1.2 w.2.1 w.2.2) := hMF.add hMG
  have hBs : ∀ θ φ θ' φ' : ℝ, |F θ φ θ' φ' + G θ φ θ' φ'| ≤ MF + MG := fun θ φ θ' φ' =>
    le_trans (abs_add_le _ _) (add_le_add (hBF θ φ θ' φ') (hBG θ φ θ' φ'))
  have hsumM : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (fun θ φ θ' φ' => F θ φ θ' φ' + G θ φ θ' φ') w.1.1 w.1.2 w.2.1 w.2.2) := hMs
  have hsumB : ∀ θ φ θ' φ' : ℝ,
      |(fun θ φ θ' φ' => F θ φ θ' φ' + G θ φ θ' φ') θ φ θ' φ'| ≤ MF + MG := hBs
  rw [uc_int4_eq (fun θ φ θ' φ' => F θ φ θ' φ' + G θ φ θ' φ') hsumM (MF + MG) hsumB,
    uc_int4_eq F hMF MF hBF, uc_int4_eq G hMG MG hBG]
  exact MeasureTheory.integral_add
    (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_box4 F hMF MF hBF)
    (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_box4 G hMG MG hBG)

-- monotonicity of the 4-fold iterated interval integral (the comparison only needs
-- to hold on the box of integration)
theorem uc_int4_mono {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hMF : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2))
    (hMG : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2))
    (MF MG : ℝ) (hBF : ∀ θ φ θ' φ' : ℝ, |F θ φ θ' φ'| ≤ MF)
    (hBG : ∀ θ φ θ' φ' : ℝ, |G θ φ θ' φ'| ≤ MG)
    (hle : ∀ θ φ θ' φ' : ℝ, θ ∈ Set.Ioc (0 : ℝ) Real.pi → φ ∈ Set.Ioc 0 (2 * Real.pi) →
      θ' ∈ Set.Ioc (0 : ℝ) Real.pi → φ' ∈ Set.Ioc 0 (2 * Real.pi) → F θ φ θ' φ' ≤ G θ φ θ' φ') :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ') ≤
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), G θ φ θ' φ') := by
  rw [uc_int4_eq F hMF MF hBF, uc_int4_eq G hMG MG hBG]
  rw [uc_box4_restrict]
  refine MeasureTheory.setIntegral_mono_on ?_ ?_ ucS_measurable ?_
  · have hGF : MeasureTheory.Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)
        (MeasureTheory.Measure.prod
          SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
          SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
      SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_box4 F hMF MF hBF
    rw [uc_box4_restrict] at hGF
    exact hGF
  · have hGG : MeasureTheory.Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2)
        (MeasureTheory.Measure.prod
          SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
          SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
      SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_box4 G hMG MG hBG
    rw [uc_box4_restrict] at hGG
    exact hGG
  · intro w hw
    rw [ucS_eq] at hw
    have hw1 : w.1 ∈ Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi) := (Set.mem_prod.mp hw).1
    have hw2 : w.2 ∈ Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi) := (Set.mem_prod.mp hw).2
    exact hle w.1.1 w.1.2 w.2.1 w.2.2 (Set.mem_prod.mp hw1).1 (Set.mem_prod.mp hw1).2
      (Set.mem_prod.mp hw2).1 (Set.mem_prod.mp hw2).2

-- the indicator of a union is dominated by the sum of the two indicators
-- (0/1-valued case analysis: W(Ω) = 1_Ω(x) * (1 - 1_Ω(y)))
theorem uc_union_ind (Ω₁ Ω₂ : Set (ℝ × ℝ)) (x y : ℝ × ℝ) :
    (Ω₁ ∪ Ω₂).indicator (fun _ => (1 : ℝ)) x * (1 - (Ω₁ ∪ Ω₂).indicator (fun _ => (1 : ℝ)) y) ≤
      Ω₁.indicator (fun _ => (1 : ℝ)) x * (1 - Ω₁.indicator (fun _ => (1 : ℝ)) y) +
        Ω₂.indicator (fun _ => (1 : ℝ)) x * (1 - Ω₂.indicator (fun _ => (1 : ℝ)) y) := by
  by_cases hx1 : x ∈ Ω₁ <;> by_cases hx2 : x ∈ Ω₂ <;> by_cases hy1 : y ∈ Ω₁ <;> by_cases hy2 : y ∈ Ω₂
  all_goals
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_union, hx1, hx2, hy1, hy2]

-- the crossing integrand of a union is dominated by the sum of the crossing integrands
-- on the box of integration (where the weight g(d) sinθ sinθ' is nonnegative)
theorem uc_union_le (Ω₁ Ω₂ : Set (ℝ × ℝ)) (g : ℝ → ℝ) (hg0 : ∀ u : ℝ, 0 ≤ g u)
    (θ φ θ' φ' : ℝ) (hθ : θ ∈ Set.Ioc (0 : ℝ) Real.pi) (hθ' : θ' ∈ Set.Ioc (0 : ℝ) Real.pi) :
    ((Ω₁ ∪ Ω₂).indicator (fun _ => (1 : ℝ)) (θ, φ) *
        (1 - (Ω₁ ∪ Ω₂).indicator (fun _ => (1 : ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
    (Ω₁.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω₁.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') +
    (Ω₂.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω₂.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') := by
  have hfac : ∀ Ω : Set (ℝ × ℝ),
      (Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') =
      (Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ'))) *
        (g (SphereLib.Slepian.sphereDist θ φ θ' φ') * (Real.sin θ * Real.sin θ')) := by
    intro Ω
    ring
  have hnn : 0 ≤ g (SphereLib.Slepian.sphereDist θ φ θ' φ') * (Real.sin θ * Real.sin θ') :=
    mul_nonneg (hg0 _)
      (mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hθ.1, hθ.2⟩)
        (Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hθ'.1, hθ'.2⟩))
  rw [hfac (Ω₁ ∪ Ω₂), hfac Ω₁, hfac Ω₂]
  have hle := uc_union_ind Ω₁ Ω₂ (θ, φ) (θ', φ')
  have h := mul_le_mul_of_nonneg_right hle hnn
  rw [add_mul] at h
  exact h

theorem main : ∀ (Ω₁ Ω₂ : Set (ℝ × ℝ)) (P₁ P₂ : ℝ), MeasurableSet Ω₁ → MeasurableSet Ω₂ →
    SphereLib.Slepian.crossingBound Ω₁ P₁ → SphereLib.Slepian.crossingBound Ω₂ P₂ →
    SphereLib.Slepian.crossingBound (Ω₁ ∪ Ω₂) (P₁ + P₂) := by
  intro Ω₁ Ω₂ P₁ P₂ hM₁ hM₂ hc₁ hc₂
  intro g hgM hg0 hgB
  obtain ⟨B, hBg⟩ := hgB
  have hBpos : 0 ≤ B := le_trans (hg0 0) (hBg 0)
  set F1 : ℝ → ℝ → ℝ → ℝ → ℝ := (fun θ φ θ' φ' =>
    Ω₁.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω₁.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') with hF1
  set F2 : ℝ → ℝ → ℝ → ℝ → ℝ := (fun θ φ θ' φ' =>
    Ω₂.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω₂.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') with hF2
  set F12 : ℝ → ℝ → ℝ → ℝ → ℝ := (fun θ φ θ' φ' =>
    (Ω₁ ∪ Ω₂).indicator (fun _ => (1 : ℝ)) (θ, φ) *
      (1 - (Ω₁ ∪ Ω₂).indicator (fun _ => (1 : ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') with hF12
  have hM1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F1 w.1.1 w.1.2 w.2.1 w.2.2) := by
    rw [hF1]
    exact SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_full_meas Ω₁ g hgM hM₁
  have hM2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F2 w.1.1 w.1.2 w.2.1 w.2.2) := by
    rw [hF2]
    exact SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_full_meas Ω₂ g hgM hM₂
  have hM12 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F12 w.1.1 w.1.2 w.2.1 w.2.2) := by
    rw [hF12]
    exact SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_full_meas (Ω₁ ∪ Ω₂) g hgM
      (hM₁.union hM₂)
  have hB1 : ∀ θ φ θ' φ' : ℝ, |F1 θ φ θ' φ'| ≤ B := by
    intro θ φ θ' φ'
    rw [hF1]
    exact SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_abs5
      (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound Ω₁ (θ, φ)).1
      (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound Ω₁ (θ', φ')).2
      (by rw [abs_of_nonneg (hg0 _)]; exact hBg _)
      (Real.abs_sin_le_one θ) (Real.abs_sin_le_one θ') hBpos
  have hB2 : ∀ θ φ θ' φ' : ℝ, |F2 θ φ θ' φ'| ≤ B := by
    intro θ φ θ' φ'
    rw [hF2]
    exact SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_abs5
      (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound Ω₂ (θ, φ)).1
      (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound Ω₂ (θ', φ')).2
      (by rw [abs_of_nonneg (hg0 _)]; exact hBg _)
      (Real.abs_sin_le_one θ) (Real.abs_sin_le_one θ') hBpos
  have hB12 : ∀ θ φ θ' φ' : ℝ, |F12 θ φ θ' φ'| ≤ B := by
    intro θ φ θ' φ'
    rw [hF12]
    exact SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_abs5
      (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound (Ω₁ ∪ Ω₂) (θ, φ)).1
      (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound (Ω₁ ∪ Ω₂) (θ', φ')).2
      (by rw [abs_of_nonneg (hg0 _)]; exact hBg _)
      (Real.abs_sin_le_one θ) (Real.abs_sin_le_one θ') hBpos
  have hMs : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (fun θ φ θ' φ' => F1 θ φ θ' φ' + F2 θ φ θ' φ') w.1.1 w.1.2 w.2.1 w.2.2) :=
    hM1.add hM2
  have hBs : ∀ θ φ θ' φ' : ℝ,
      |(fun θ φ θ' φ' => F1 θ φ θ' φ' + F2 θ φ θ' φ') θ φ θ' φ'| ≤ B + B := fun θ φ θ' φ' =>
    le_trans (abs_add_le _ _) (add_le_add (hB1 θ φ θ' φ') (hB2 θ φ θ' φ'))
  -- pointwise domination on the box
  have hpt : ∀ θ φ θ' φ' : ℝ, θ ∈ Set.Ioc (0 : ℝ) Real.pi → φ ∈ Set.Ioc 0 (2 * Real.pi) →
      θ' ∈ Set.Ioc (0 : ℝ) Real.pi → φ' ∈ Set.Ioc 0 (2 * Real.pi) →
      F12 θ φ θ' φ' ≤ (fun θ φ θ' φ' => F1 θ φ θ' φ' + F2 θ φ θ' φ') θ φ θ' φ' := by
    intro θ φ θ' φ' hθ _hφ hθ' _hφ'
    rw [hF12, hF1, hF2]
    exact uc_union_le Ω₁ Ω₂ g hg0 θ φ θ' φ' hθ hθ'
  -- monotonicity and additivity of the crossing integrals
  have hmono : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F12 θ φ θ' φ') ≤
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        (fun θ φ θ' φ' => F1 θ φ θ' φ' + F2 θ φ θ' φ') θ φ θ' φ') :=
    uc_int4_mono hM12 hMs B (B + B) hB12 hBs hpt
  have hadd : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        (fun θ φ θ' φ' => F1 θ φ θ' φ' + F2 θ φ θ' φ') θ φ θ' φ') =
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F1 θ φ θ' φ') +
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F2 θ φ θ' φ') :=
    uc_int4_add hM1 hM2 B B hB1 hB2
  -- the two crossing hypotheses
  have hh1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F1 θ φ θ' φ') ≤
      4 * P₁ * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) := by
    rw [hF1]
    exact hc₁ g hgM hg0 ⟨B, hBg⟩
  have hh2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F2 θ φ θ' φ') ≤
      4 * P₂ * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) := by
    rw [hF2]
    exact hc₂ g hgM hg0 ⟨B, hBg⟩
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F12 θ φ θ' φ') ≤
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F1 θ φ θ' φ') +
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F2 θ φ θ' φ') :=
    le_trans hmono (le_of_eq hadd)
  have h2 : ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F1 θ φ θ' φ') +
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F2 θ φ θ' φ')) ≤
      4 * P₁ * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) +
      4 * P₂ * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) :=
    add_le_add hh1 hh2
  have h3 : 4 * P₁ * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) +
      4 * P₂ * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) =
      4 * (P₁ + P₂) * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) := by
    ring
  exact le_trans h1 (le_trans h2 (le_of_eq h3))


end SphereLib.Internal.Service.lean_service.UNIONCROSS_whole
