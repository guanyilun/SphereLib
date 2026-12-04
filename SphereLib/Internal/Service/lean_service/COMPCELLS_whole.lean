import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.COMPCROSS_whole
import SphereLib.Internal.Service.lean_service.CROSSMASS_whole
open Matrix

/-! leaf COMPCELLS_whole of blueprint COMPCELLS -/

namespace SphereLib.Internal.Service.lean_service.COMPCELLS_whole

theorem ccD_sq (i : Fin 3) : (if i = 0 then (1:ℝ) else -1) * (if i = 0 then (1:ℝ) else -1) = 1 := by
  by_cases h : i = 0 <;> simp [h]

noncomputable def ccD : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i : Fin 3 => if i = 0 then (1:ℝ) else -1)

theorem ccD_eq : ccD = Matrix.diagonal (fun i : Fin 3 => if i = 0 then (1:ℝ) else -1) := rfl

theorem ccD_mulVec (y : Fin 3 → ℝ) (i : Fin 3) :
    (ccD *ᵥ y) i = (if i = 0 then (1:ℝ) else -1) * y i := by
  rw [ccD_eq, Matrix.mulVec_diagonal]

theorem ccD_v0 (y : Fin 3 → ℝ) : (ccD *ᵥ y) 0 = y 0 := by
  rw [ccD_mulVec]; simp

theorem ccD_v1 (y : Fin 3 → ℝ) : (ccD *ᵥ y) 1 = -y 1 := by
  rw [ccD_mulVec]; simp

theorem ccD_v2 (y : Fin 3 → ℝ) : (ccD *ᵥ y) 2 = -y 2 := by
  rw [ccD_mulVec]; simp

theorem ccD_transpose : ccDᵀ = ccD := by
  rw [ccD_eq, Matrix.diagonal_transpose]

theorem ccD_mul_self : ccD * ccD = 1 := by
  rw [ccD_eq, Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin 3 => (if i = 0 then (1:ℝ) else -1) * (if i = 0 then (1:ℝ) else -1))
      = fun _ => (1:ℝ) := by
    funext i
    exact ccD_sq i
  rw [h, Matrix.diagonal_one]

theorem ccD_det : ccD.det = 1 := by
  rw [ccD_eq, Matrix.det_diagonal, Fin.prod_univ_three]; simp

theorem cc_SO_mul (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    U * ccD ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hU ⊢
  obtain ⟨hU1, hU2⟩ := hU
  have hUtr : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := U)).mp hU1
  have key : (U * ccD) * (U * ccD)ᵀ = 1 := by
    have h1 : (U * ccD)ᵀ = ccD * Uᵀ := by rw [Matrix.transpose_mul, ccD_transpose]
    rw [h1]
    have a2 : ccD * (ccD * Uᵀ) = (ccD * ccD) * Uᵀ := (mul_assoc ccD ccD Uᵀ).symm
    calc U * ccD * (ccD * Uᵀ) = U * (ccD * (ccD * Uᵀ)) := mul_assoc U ccD (ccD * Uᵀ)
      _ = U * ((ccD * ccD) * Uᵀ) := by rw [a2]
      _ = U * (1 * Uᵀ) := by rw [ccD_mul_self]
      _ = U * Uᵀ := by rw [one_mul]
      _ = 1 := hUtr
  have hdet : (U * ccD).det = 1 := by
    rw [Matrix.det_mul, hU2, ccD_det, mul_one]
  exact ⟨(Matrix.mem_orthogonalGroup_iff (A := U * ccD)).mpr key, hdet⟩

theorem cc_ref_flip (δ s : ℝ) (y : Fin 3 → ℝ) :
    (ccD *ᵥ y) ∈ SphereLib.Slepian.refCell δ s ↔ y ∈ SphereLib.Slepian.refCell δ (-s) := by
  show (|Real.arctan ((ccD *ᵥ y) 1 / (ccD *ᵥ y) 0)| < δ / 2 ∧ 0 < (ccD *ᵥ y) 0 ∧
        0 < s * Real.arcsin ((ccD *ᵥ y) 2) ∧ s * Real.arcsin ((ccD *ᵥ y) 2) < δ)
      ↔ (|Real.arctan (y 1 / y 0)| < δ / 2 ∧ 0 < y 0 ∧
        0 < (-s) * Real.arcsin (y 2) ∧ (-s) * Real.arcsin (y 2) < δ)
  rw [ccD_v0, ccD_v1, ccD_v2]
  simp [Real.arctan_neg, Real.arcsin_neg, neg_div, abs_neg, mul_neg, neg_mul]

theorem cc_rot_flip (δ s : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    SphereLib.Slepian.rotCell δ s (U * ccD) = SphereLib.Slepian.rotCell δ (-s) U := by
  ext p
  show ((U * ccD)ᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2 ∈ SphereLib.Slepian.refCell δ s)
      ↔ (Uᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2 ∈ SphereLib.Slepian.refCell δ (-s))
  have ht : (U * ccD)ᵀ = ccD * Uᵀ := by rw [Matrix.transpose_mul, ccD_transpose]
  rw [ht, ← Matrix.mulVec_mulVec]
  exact cc_ref_flip δ s _

theorem cc_mask_raw {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (θ φ θ' φ' : ℝ) :
    ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)) ↔
      ((∃ i, (θ', φ') ∈ cell i ∧ (θ, φ) ∈ cell i) ∨ (∃ i, (θ', φ') ∈ exc i ∧ (θ, φ) ∈ exc i)) := by
  constructor
  · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
    · exact Or.inl ⟨i, h2, h1⟩
    · exact Or.inr ⟨i, h2, h1⟩
  · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
    · exact Or.inl ⟨i, h2, h1⟩
    · exact Or.inr ⟨i, h2, h1⟩

noncomputable def ccMaskVal {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (θ φ θ' φ' : ℝ) : ℝ :=
  @ite ℝ (((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)))
    (@instDecidableOr _ _
      (@Nat.decidableExistsFin m _ (fun a => @instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)))
      (@Nat.decidableExistsFin e _ (fun a => @instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))))
    (0:ℝ) 1

theorem ccMaskVal_symm {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (θ φ θ' φ' : ℝ) : ccMaskVal cell exc θ φ θ' φ' = ccMaskVal cell exc θ' φ' θ φ := by
  simp only [ccMaskVal]
  by_cases h : ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
  · have h' : ((∃ i, (θ', φ') ∈ cell i ∧ (θ, φ) ∈ cell i) ∨ (∃ i, (θ', φ') ∈ exc i ∧ (θ, φ) ∈ exc i)) :=
      (cc_mask_raw cell exc θ φ θ' φ').mp h
    simp [h, h']
  · have h' : ¬ ((∃ i, (θ', φ') ∈ cell i ∧ (θ, φ) ∈ cell i) ∨ (∃ i, (θ', φ') ∈ exc i ∧ (θ, φ) ∈ exc i)) :=
      fun hh => h ((cc_mask_raw cell exc θ φ θ' φ').mpr hh)
    simp [h, h']

theorem ccMaskVal_bound {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (θ φ θ' φ' : ℝ) : |ccMaskVal cell exc θ φ θ' φ'| ≤ 1 := by
  simp only [ccMaskVal]
  by_cases h : ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
  <;> simp [h]

theorem ccMaskVal_meas {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
    (hcm : ∀ i, MeasurableSet (cell i)) (hem : ∀ i, MeasurableSet (exc i)) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ccMaskVal cell exc w.1.1 w.1.2 w.2.1 w.2.2) := by
  set M : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {w | (∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
      (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)} with hM
  have hMm : MeasurableSet M := by
    rw [hM]
    have h1 : ({w : (ℝ × ℝ) × (ℝ × ℝ) | (∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i)})
        = (⋃ i : Fin m, (cell i) ×ˢ (cell i)) := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod]
    have h2 : ({w : (ℝ × ℝ) × (ℝ × ℝ) | (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)})
        = (⋃ i : Fin e, (exc i) ×ˢ (exc i)) := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod]
    have h3 : ({w : (ℝ × ℝ) × (ℝ × ℝ) | (∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
        (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)})
        = ({w : (ℝ × ℝ) × (ℝ × ℝ) | (∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i)})
          ∪ ({w : (ℝ × ℝ) × (ℝ × ℝ) | (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)}) := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_union]
    rw [h3, h1, h2]
    exact MeasurableSet.union (MeasurableSet.iUnion (fun i => MeasurableSet.prod (hcm i) (hcm i)))
      (MeasurableSet.iUnion (fun i => MeasurableSet.prod (hem i) (hem i)))
  have heq : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ccMaskVal cell exc w.1.1 w.1.2 w.2.1 w.2.2)
      = (fun w : (ℝ × ℝ) × (ℝ × ℝ) => 1 - M.indicator (fun _ => (1:ℝ)) w) := by
    funext w
    by_cases h : ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
      (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i))
    · have hm : w ∈ M := by rw [hM]; exact h
      simp [ccMaskVal, h, Set.indicator_of_mem hm (fun _ => (1:ℝ))]
    · have hm : w ∉ M := by rw [hM]; exact h
      simp [ccMaskVal, h, Set.indicator_of_notMem hm (fun _ => (1:ℝ))]
  rw [heq]
  exact measurable_const.sub (Measurable.indicator measurable_const hMm)

noncomputable def ccInt (Ω : Set (ℝ × ℝ)) {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (θ φ θ' φ' : ℝ) : ℝ :=
  Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
    ccMaskVal cell exc θ φ θ' φ' *
    g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ'

theorem cc_int_swap {m e : ℕ} (Ω : Set (ℝ × ℝ)) (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (θ φ θ' φ' : ℝ) :
    ccInt Ωᶜ cell exc g θ φ θ' φ' = ccInt Ω cell exc g θ' φ' θ φ := by
  simp only [ccInt]
  rw [SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_chi_compl Ω (θ, φ),
    SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_chi_compl Ω (θ', φ'),
    ccMaskVal_symm, SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_dist_swap]
  have h1 : (1:ℝ) - (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) = Ω.indicator (fun _ => (1:ℝ)) (θ', φ') :=
    sub_sub_cancel _ _
  rw [h1]
  ring

theorem cc_abs6 {a b c d e f M : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ M)
    (he : |e| ≤ 1) (hf : |f| ≤ 1) (hM : 0 ≤ M) : |a * b * c * d * e * f| ≤ M := by
  have hbc : |b * c| ≤ 1 := by
    rw [abs_mul]
    have h := mul_le_mul hb hc (abs_nonneg c) (by linarith [abs_nonneg b])
    simpa using h
  have key : |a * (b * c) * d * e * f| ≤ M :=
    SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_abs5 ha hbc hd he hf hM
  have heq : a * (b * c) * d * e * f = a * b * c * d * e * f := by ring
  rw [← heq]
  exact key

theorem cc_int_meas {m e : ℕ} (Ω : Set (ℝ × ℝ)) (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (hg : Measurable g) (hΩ : MeasurableSet Ω)
    (hcm : ∀ i, MeasurableSet (cell i)) (hem : ∀ i, MeasurableSet (exc i)) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ccInt Ω cell exc g w.1.1 w.1.2 w.2.1 w.2.2) := by
  have hchi : Measurable (Ω.indicator (fun _ => (1 : ℝ))) :=
    Measurable.indicator (f := fun _ : ℝ × ℝ => (1 : ℝ)) (s := Ω) measurable_const hΩ
  have h1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2)) :=
    hchi.comp measurable_fst
  have h2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2))) :=
    measurable_const.sub (hchi.comp measurable_snd)
  have h3 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ccMaskVal cell exc w.1.1 w.1.2 w.2.1 w.2.2) :=
    ccMaskVal_meas cell exc hcm hem
  have h4 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) :=
    hg.comp SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_dist_meas
  have h5 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1) := by fun_prop
  have h6 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1) := by fun_prop
  have : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ccInt Ω cell exc g w.1.1 w.1.2 w.2.1 w.2.2)
      = (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        ccMaskVal cell exc w.1.1 w.1.2 w.2.1 w.2.2 *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) := by
    funext w
    rfl
  rw [this]
  exact (((((h1.mul h2).mul h3).mul h4).mul h5).mul h6)

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω →
    SphereLib.Slepian.cellCondition Ω P κ τ C → SphereLib.Slepian.cellCondition Ωᶜ P κ τ C := by
  intro Ω P κ τ C hΩ hcell
  intro δ hδ0 hδτ g hgM hg0 hgB
  obtain ⟨m, e, cell, U, exc, hcm, hem, hcp, hep, hdisj, hSO, hcnt, hexcN, hexcA, hmask, hint⟩ :=
    hcell δ hδ0 hδτ g hgM hg0 hgB
  obtain ⟨B, hBg⟩ := hgB
  have hBpos : 0 ≤ B := le_trans (hg0 0) (hBg 0)
  refine ⟨m, e, cell, fun i => U i * ccD, exc, hcm, hem, hcp, hep, hdisj, ?_, hcnt, hexcN, hexcA, ?_, ?_⟩
  · intro i
    exact cc_SO_mul (U i) (hSO i)
  · intro i
    rw [cc_rot_flip δ 1 (U i), cc_rot_flip δ (-1) (U i), neg_neg]
    have hc : (Ωᶜ)ᶜ = Ω := by ext p; simp
    rw [hc]
    have h := hmask i
    rw [add_comm] at h
    exact h
  · show (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          ccInt Ωᶜ cell exc g θ φ θ' φ') ≤
        C * P / δ * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u
    have hM : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ccInt Ω cell exc g w.1.1 w.1.2 w.2.1 w.2.2) :=
      cc_int_meas Ω cell exc g hgM hΩ hcm hem
    have hB4 : ∀ θ φ θ' φ', |ccInt Ω cell exc g θ φ θ' φ'| ≤ B := by
      intro θ φ θ' φ'
      simp only [ccInt]
      have ia : |Ω.indicator (fun _ => (1 : ℝ)) (θ, φ)| ≤ 1 :=
        (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound Ω (θ, φ)).1
      have ib : |1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')| ≤ 1 :=
        (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound Ω (θ', φ')).2
      have ic : |ccMaskVal cell exc θ φ θ' φ'| ≤ 1 := ccMaskVal_bound cell exc θ φ θ' φ'
      have idd : |g (SphereLib.Slepian.sphereDist θ φ θ' φ')| ≤ B := by
        rw [abs_of_nonneg (hg0 _)]
        exact hBg _
      have ie : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      have iff : |Real.sin θ'| ≤ 1 := Real.abs_sin_le_one θ'
      exact cc_abs6 ia ib ic idd ie iff hBpos
    have hsw : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), ccInt Ω cell exc g θ φ θ' φ')
        = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), ccInt Ω cell exc g θ' φ' θ φ) :=
      SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_swap4
        (fun θ φ θ' φ' => ccInt Ω cell exc g θ φ θ' φ') hM B hB4
    have hpt : ∀ θ φ θ' φ', ccInt Ωᶜ cell exc g θ φ θ' φ' = ccInt Ω cell exc g θ' φ' θ φ :=
      fun θ φ θ' φ' => cc_int_swap Ω cell exc g θ φ θ' φ'
    have hgoal : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), ccInt Ωᶜ cell exc g θ φ θ' φ')
        = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), ccInt Ω cell exc g θ' φ' θ φ) :=
      SphereLib.Internal.Service.lean_service.CROSSMASS_whole.cm_int4_congr hpt
    calc (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), ccInt Ωᶜ cell exc g θ φ θ' φ')
        = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), ccInt Ω cell exc g θ' φ' θ φ) := hgoal
      _ = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), ccInt Ω cell exc g θ φ θ' φ') := hsw.symm
      _ ≤ C * P / δ * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := hint


end SphereLib.Internal.Service.lean_service.COMPCELLS_whole
