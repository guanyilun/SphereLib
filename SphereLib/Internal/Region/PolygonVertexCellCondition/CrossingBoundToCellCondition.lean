import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs

/-! leaf PGCELLS_whole_pn_glue of blueprint PGCELLS_whole -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.CrossingBoundToCellCondition

-- PGCELLS_whole_pn_glue: helpers (parts 1-3)

-- pn_arith, pn_mask_le_full, pn_cross: from the earlier staged version of this module (2026-12-07), inlined so the release does not cite the module it replaces
theorem pn_arith (P δ C0 : ℝ) (N : ℕ) (hδ : 0 < δ) (hN : (N : ℝ) * δ ≤ C0) (hP : 0 < P) :
    8 * P / δ + (N : ℝ) * 18 * Real.pi ^ 2 ≤ (max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / P)) * P / δ := by
  have hNle : (N : ℝ) ≤ max C0 0 / δ :=
    le_trans ((le_div_iff₀ hδ).mpr hN) (div_le_div_of_nonneg_right (le_max_left C0 0) (le_of_lt hδ))
  have hpow : (0:ℝ) ≤ 18 * Real.pi ^ 2 := by positivity
  have h1 : (N : ℝ) * 18 * Real.pi ^ 2 ≤ 18 * Real.pi ^ 2 * (max C0 0 / δ) := by
    have e : (N : ℝ) * 18 * Real.pi ^ 2 = 18 * Real.pi ^ 2 * (N : ℝ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hNle hpow
  have h3 : 8 * P / δ + 18 * Real.pi ^ 2 * (max C0 0 / δ)
      = (8 + 18 * Real.pi ^ 2 * max C0 0 / P) * P / δ := by
    have hP0 : P ≠ 0 := ne_of_gt hP
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    field_simp [hP0, hδ0]
  have hA : (8 + 18 * Real.pi ^ 2 * max C0 0 / P)
      ≤ max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / P) := le_max_right _ _
  have h4 : (8 + 18 * Real.pi ^ 2 * max C0 0 / P) * P / δ
      ≤ max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / P) * P / δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (le_of_lt hP)) (le_of_lt hδ)
  calc 8 * P / δ + (N : ℝ) * 18 * Real.pi ^ 2
      ≤ 8 * P / δ + 18 * Real.pi ^ 2 * (max C0 0 / δ) := add_le_add le_rfl h1
    _ = (8 + 18 * Real.pi ^ 2 * max C0 0 / P) * P / δ := h3
    _ ≤ max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / P) * P / δ := h4

theorem pn_mask_le_full (Ω : Set (ℝ × ℝ)) (P : ℝ) (hcb : SphereLib.Slepian.crossingBound Ω P)
    (hΩ : MeasurableSet Ω) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u)
    (hgB : ∃ B, ∀ u, g u ≤ B) (M : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hM0 : ∀ θ φ θ' φ', 0 ≤ M θ φ θ' φ') (hM1 : ∀ θ φ θ' φ', M θ φ θ' φ' ≤ 1) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          M θ φ θ' φ' * g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
      4 * P * ∫ u in (0:ℝ)..Real.pi, g u * u * Real.sin u := by
  obtain ⟨B, hB⟩ := hgB
  have hgBd : ∀ u, |g u| ≤ B := fun u => abs_le.mpr ⟨by linarith [hg0 u, hB u], hB u⟩
  have hMG : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      Ω.indicator (fun _ => (1:ℝ)) (w.1.1, w.1.2) * (1 - Ω.indicator (fun _ => (1:ℝ)) (w.2.1, w.2.2)) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.comp_full_meas Ω g hg hΩ
  have hBG : ∀ θ φ θ' φ' : ℝ,
      |Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ'| ≤ B := by
    intro θ φ θ' φ'
    exact SphereLib.Internal.Crossing.ComplementCrossingBound.comp_abs5
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_ind_abs_le_one Ω (θ, φ))
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_one_sub_ind_abs_le_one Ω (θ', φ'))
      (hgBd (SphereLib.Slepian.sphereDist θ φ θ' φ')) (Real.abs_sin_le_one θ) (Real.abs_sin_le_one θ')
      (le_trans (hg0 0) (hB 0))
  have hnn : ∀ θ φ θ' φ' : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → θ' ∈ Set.Icc (0:ℝ) Real.pi →
      0 ≤ Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        M θ φ θ' φ' * g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' := by
    intro θ φ θ' φ' hθ hθ'
    have a1 := SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_ind_nonneg Ω (θ, φ)
    have a2 := SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_one_sub_ind_nonneg Ω (θ', φ')
    have a3 := hM0 θ φ θ' φ'
    have a4 := hg0 (SphereLib.Slepian.sphereDist θ φ θ' φ')
    have a5 := Real.sin_nonneg_of_mem_Icc hθ
    have a6 := Real.sin_nonneg_of_mem_Icc hθ'
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1 a2) a3) a4) a5) a6
  have hle : ∀ θ φ θ' φ' : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → θ' ∈ Set.Icc (0:ℝ) Real.pi →
      Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        M θ φ θ' φ' * g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' ≤
      Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' := by
    intro θ φ θ' φ' hθ hθ'
    have ha : 0 ≤ Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) :=
      mul_nonneg (SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_ind_nonneg Ω (θ, φ))
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_one_sub_ind_nonneg Ω (θ', φ'))
    have h1 := mul_le_of_le_one_right ha (hM1 θ φ θ' φ')
    have h2 := mul_le_mul_of_nonneg_right h1 (hg0 (SphereLib.Slepian.sphereDist θ φ θ' φ'))
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sin_nonneg_of_mem_Icc hθ)
    exact mul_le_mul_of_nonneg_right h3 (Real.sin_nonneg_of_mem_Icc hθ')
  refine le_trans
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_mono4
      (F := fun θ φ θ' φ' =>
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          M θ φ θ' φ' * g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      (G := fun θ φ θ' φ' =>
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      hMG B hBG hnn hle) ?_
  exact hcb g hg hg0 ⟨B, hB⟩

theorem pn_cross : ∀ (Ω : Set (ℝ × ℝ)) (P δ C0 : ℝ),
    SphereLib.Slepian.crossingBound Ω P → MeasurableSet Ω → 0 ≤ P → 0 < δ → δ / 2 ≤ Real.pi →
    ∀ (g : ℝ → ℝ), Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
    ∀ (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ)) (N : ℕ)
      (p : Fin N → ℝ × ℝ) (Sg : Set ((ℝ × ℝ) × (ℝ × ℝ))),
      (N : ℝ) ≤ C0 / δ →
      (∀ k, 0 < (p k).1 ∧ (p k).1 < Real.pi) →
      (∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
        (θ, φ) ∈ Ω → (θ', φ') ∉ Ω → SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
        ((θ, φ), (θ', φ')) ∉ Sg →
        ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ') →
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            (1 - Sg.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
        max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / P) * P / δ * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
  intro Ω P δ C0 hcb hΩ hPge hδ hd2 g hg hg0 hgB m e cell exc N p Sg h11 h12 hnet
  by_cases hPz : P = 0
  · have h0 : 4 * P * (∫ u in (0:ℝ)..Real.pi, g u * u * Real.sin u) = 0 := by rw [hPz]; ring
    have hz : max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / P) * P / δ
        * (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) = 0 := by rw [hPz]; ring
    rw [hz]
    exact le_trans
      (pn_mask_le_full Ω P hcb hΩ g hg hg0 hgB
        (fun θ φ θ' φ' => 1 - Sg.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ')))
        (fun θ φ θ' φ' =>
          SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_one_sub_ind_nonneg Sg ((θ, φ), (θ', φ')))
        (fun θ φ θ' φ' => by
          have h := SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_ind_nonneg Sg ((θ, φ), (θ', φ'))
          linarith)) (le_of_eq h0)
  · have hPpos : 0 < P := lt_of_le_of_ne hPge (Ne.symm hPz)
    have hI : 0 ≤ ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
      refine intervalIntegral.integral_nonneg (le_of_lt Real.pi_pos) ?_
      intro u hu
      exact mul_nonneg (mul_nonneg (hg0 u) (sq_nonneg u)) (Real.sin_nonneg_of_mem_Icc hu)
    have hsplit' := SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.main Ω P δ g N p Sg
      hcb hΩ hPge hδ hd2 hg hg0 hgB h12 hnet
    have hNle : (N:ℝ) * δ ≤ C0 := (le_div_iff₀ hδ).mp h11
    have harith : 8 * P / δ + (N:ℝ) * 18 * Real.pi ^ 2
        ≤ max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / P) * P / δ :=
      pn_arith P δ C0 N hδ hNle hPpos
    exact le_trans hsplit' (mul_le_mul_of_nonneg_right harith hI)


theorem toSphere_dot (w : Fin 3 → ℝ) (θ φ : ℝ) :
    dotProduct w (SphereLib.Slepian.toSphere θ φ)
      = w 0 * (Real.sin θ * Real.cos φ) + w 1 * (Real.sin θ * Real.sin φ) + w 2 * Real.cos θ := by
  simp [dotProduct, SphereLib.Slepian.toSphere, Fin.sum_univ_three]

theorem sin_level_pi (r θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) (h : Real.sin θ = r) :
    θ = Real.arcsin r ∨ θ = Real.pi - Real.arcsin r := by
  have hr : |r| ≤ 1 := by
    rw [← h]
    exact Real.abs_sin_le_one θ
  have hrl : -1 ≤ r := (abs_le.mp hr).1
  have hrr : r ≤ 1 := (abs_le.mp hr).2
  have harc : Real.sin (Real.arcsin r) = r := Real.sin_arcsin hrl hrr
  have harcmem : Real.arcsin r ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    Real.arcsin_mem_Icc r
  rcases le_total θ (Real.pi / 2) with h1 | h1
  · left
    refine Real.injOn_sin ?_ harcmem ?_
    · exact ⟨by linarith [hθ.1, Real.pi_pos], h1⟩
    · rw [harc, h]
  · right
    have hps : Real.sin (Real.pi - θ) = r := by
      rw [Real.sin_pi_sub]
      exact h
    have hpmem : Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
    have hi := Real.injOn_sin hpmem harcmem (by rw [harc]; exact hps)
    linarith

theorem sin_level_2pi (r φ : ℝ) (hφ : φ ∈ Set.Icc (0:ℝ) (2 * Real.pi)) (h : Real.sin φ = r) :
    φ = Real.arcsin r ∨ φ = Real.pi - Real.arcsin r ∨
      φ = Real.pi + Real.arcsin (-r) ∨ φ = 2 * Real.pi - Real.arcsin (-r) := by
  rcases le_total φ Real.pi with h1 | h1
  · rcases sin_level_pi r φ ⟨hφ.1, h1⟩ h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hsin : Real.sin (φ - Real.pi) = -r := by
      rw [Real.sin_sub, Real.cos_pi, Real.sin_pi]
      linear_combination -h
    have hmem : φ - Real.pi ∈ Set.Icc (0:ℝ) Real.pi :=
      ⟨by linarith [h1, Real.pi_pos], by linarith [hφ.2]⟩
    rcases sin_level_pi (-r) (φ - Real.pi) hmem hsin with h | h
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem sin_level_mem (r φ : ℝ) (hφ : φ ∈ Set.Icc (0:ℝ) (2 * Real.pi)) (h : Real.sin φ = r) :
    φ ∈ ({Real.arcsin r, Real.pi - Real.arcsin r, Real.pi + Real.arcsin (-r),
      2 * Real.pi - Real.arcsin (-r)} : Finset ℝ) := by
  rcases sin_level_2pi r φ hφ h with h | h | h | h <;> simp [h]

theorem int2_congr (F G : ℝ → ℝ → ℝ) (a b c d : ℝ) (h : ∀ x y : ℝ, F x y = G x y) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ x in a..b, ∫ y in c..d, G x y := by
  have e1 : ∀ x : ℝ, (∫ y in c..d, F x y) = (∫ y in c..d, G x y) := by
    intro x
    exact intervalIntegral.integral_congr (fun y _ => h x y)
  have e2 : (fun x : ℝ => ∫ y in c..d, F x y) = (fun x : ℝ => ∫ y in c..d, G x y) := funext e1
  rw [e2]

theorem int_congr_fin (s : Finset ℝ) (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ t : ℝ, a ≤ t → t ≤ b → t ∉ (s : Set ℝ) → f t = g t) :
    ∫ t in a..b, f t = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  refine MeasureTheory.ae_iff.mpr ?_
  have hsub : {t : ℝ | ¬(t ∈ Set.uIoc a b → f t = g t)} ⊆ (s : Set ℝ) := by
    intro t ht
    simp only [Set.mem_ofPred_eq, not_imp] at ht
    rcases ht with ⟨htmem, hne⟩
    rw [Set.uIoc_of_le hab] at htmem
    exact of_not_not (fun hn => hne (h t (le_of_lt htmem.1) htmem.2 hn))
  refine MeasureTheory.measure_mono_null hsub ?_
  exact Set.Finite.measure_zero (Finset.finite_toSet s) _

theorem int_zero_of_fin (s : Finset ℝ) (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ t : ℝ, a ≤ t → t ≤ b → t ∉ (s : Set ℝ) → f t = 0) :
    ∫ t in a..b, f t = 0 := by
  refine intervalIntegral.integral_zero_ae ?_
  refine MeasureTheory.ae_iff.mpr ?_
  have hsub : {t : ℝ | ¬(t ∈ Set.uIoc a b → f t = 0)} ⊆ (s : Set ℝ) := by
    intro t ht
    simp only [Set.mem_ofPred_eq, not_imp] at ht
    rcases ht with ⟨htmem, hne⟩
    rw [Set.uIoc_of_le hab] at htmem
    exact of_not_not (fun hn => hne (h t (le_of_lt htmem.1) htmem.2 hn))
  refine MeasureTheory.measure_mono_null hsub ?_
  exact Set.Finite.measure_zero (Finset.finite_toSet s) _

theorem cos_ne_zero_mid (θ : ℝ) (hθ1 : 0 < θ) (hθ2 : θ < Real.pi) (hθ3 : θ ≠ Real.pi / 2) :
    Real.cos θ ≠ 0 := by
  rcases lt_or_gt_of_ne hθ3 with h | h
  · have : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], h⟩
    exact ne_of_gt this
  · have hcos : Real.cos (Real.pi - θ) = -Real.cos θ := Real.cos_pi_sub θ
    have : 0 < Real.cos (Real.pi - θ) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ2, Real.pi_pos], by linarith [h]⟩
    rw [hcos] at this
    exact ne_of_lt (by linarith)

theorem fiber_square (A B C φ : ℝ) (h : A * Real.cos φ + B * Real.sin φ + C = 0) :
    (A ^ 2 + B ^ 2) * Real.sin φ + B * C
        = Real.sqrt ((B * C) ^ 2 - (A ^ 2 + B ^ 2) * (C ^ 2 - A ^ 2)) ∨
    (A ^ 2 + B ^ 2) * Real.sin φ + B * C
        = -Real.sqrt ((B * C) ^ 2 - (A ^ 2 + B ^ 2) * (C ^ 2 - A ^ 2)) := by
  have h1 : A * Real.cos φ = -(B * Real.sin φ + C) := by linear_combination h
  have h2 : (A * Real.cos φ) ^ 2 = (B * Real.sin φ + C) ^ 2 := by
    rw [h1]
    ring
  have h3 : (A * Real.cos φ) ^ 2 = A ^ 2 - A ^ 2 * Real.sin φ ^ 2 := by
    have e1 : (A * Real.cos φ) ^ 2 = A ^ 2 * Real.cos φ ^ 2 := by ring
    rw [e1, Real.cos_sq' φ]
    ring
  have key : (A ^ 2 + B ^ 2) * Real.sin φ ^ 2 + 2 * B * C * Real.sin φ + (C ^ 2 - A ^ 2) = 0 := by
    nlinarith [h2, h3]
  have hkey2 : ((A ^ 2 + B ^ 2) * Real.sin φ ^ 2 + 2 * B * C * Real.sin φ + (C ^ 2 - A ^ 2))
      * (A ^ 2 + B ^ 2) = 0 := by
    rw [key]
    ring
  have hsq : ((A ^ 2 + B ^ 2) * Real.sin φ + B * C) ^ 2
      = (B * C) ^ 2 - (A ^ 2 + B ^ 2) * (C ^ 2 - A ^ 2) := by
    nlinarith [hkey2]
  have hE : 0 ≤ (B * C) ^ 2 - (A ^ 2 + B ^ 2) * (C ^ 2 - A ^ 2) := by
    nlinarith [hsq]
  have hzz : ((A ^ 2 + B ^ 2) * Real.sin φ + B * C) ^ 2
      - (Real.sqrt ((B * C) ^ 2 - (A ^ 2 + B ^ 2) * (C ^ 2 - A ^ 2))) ^ 2 = 0 := by
    rw [Real.sq_sqrt hE]
    linarith
  have hfac : (((A ^ 2 + B ^ 2) * Real.sin φ + B * C)
        - Real.sqrt ((B * C) ^ 2 - (A ^ 2 + B ^ 2) * (C ^ 2 - A ^ 2))) *
      (((A ^ 2 + B ^ 2) * Real.sin φ + B * C)
        + Real.sqrt ((B * C) ^ 2 - (A ^ 2 + B ^ 2) * (C ^ 2 - A ^ 2))) = 0 := by
    nlinarith [hzz]
  rcases mul_eq_zero.mp hfac with h | h
  · left
    linarith
  · right
    linarith

theorem fiber_fin_one (w : Fin 3 → ℝ) (hw : w ≠ 0) (θ : ℝ) (hθ1 : 0 < θ) (hθ2 : θ < Real.pi)
    (hθ3 : θ ≠ Real.pi / 2) :
    ∃ s : Finset ℝ, ∀ φ : ℝ, φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      dotProduct w (SphereLib.Slepian.toSphere θ φ) = 0 → φ ∈ s := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2
  have hsinne : Real.sin θ ≠ 0 := ne_of_gt hsin
  have hcos : Real.cos θ ≠ 0 := cos_ne_zero_mid θ hθ1 hθ2 hθ3
  have hkey : ∀ φ : ℝ, dotProduct w (SphereLib.Slepian.toSphere θ φ)
      = (w 0 * Real.sin θ) * Real.cos φ + (w 1 * Real.sin θ) * Real.sin φ + w 2 * Real.cos θ := by
    intro φ
    rw [toSphere_dot]
    ring
  by_cases hw01 : w 0 = 0 ∧ w 1 = 0
  · refine ⟨∅, ?_⟩
    intro φ _ hdot
    have hz : (w 0 * Real.sin θ) * Real.cos φ + (w 1 * Real.sin θ) * Real.sin φ
        + w 2 * Real.cos θ = 0 := by
      rw [← hkey]
      exact hdot
    simp only [hw01.1, hw01.2, zero_mul, zero_add] at hz
    have hw2 : w 2 ≠ 0 := by
      intro h2
      apply hw
      funext i
      fin_cases i <;> simp_all
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hw2
    · exact absurd h hcos
  · have hw01' : w 0 ≠ 0 ∨ w 1 ≠ 0 := not_and_or.mp hw01
    set R := Real.sqrt ((w 1 * Real.sin θ * (w 2 * Real.cos θ)) ^ 2
      - ((w 0 * Real.sin θ) ^ 2 + (w 1 * Real.sin θ) ^ 2)
        * ((w 2 * Real.cos θ) ^ 2 - (w 0 * Real.sin θ) ^ 2)) with hR
    set D := (w 0 * Real.sin θ) ^ 2 + (w 1 * Real.sin θ) ^ 2 with hD
    set r1 := (R - w 1 * Real.sin θ * (w 2 * Real.cos θ)) / D with hr1
    set r2 := (-R - w 1 * Real.sin θ * (w 2 * Real.cos θ)) / D with hr2
    refine ⟨({Real.arcsin r1, Real.pi - Real.arcsin r1, Real.pi + Real.arcsin (-r1),
        2 * Real.pi - Real.arcsin (-r1)} : Finset ℝ)
        ∪ {Real.arcsin r2, Real.pi - Real.arcsin r2, Real.pi + Real.arcsin (-r2),
        2 * Real.pi - Real.arcsin (-r2)}, ?_⟩
    intro φ hφ hdot
    have hz : (w 0 * Real.sin θ) * Real.cos φ + (w 1 * Real.sin θ) * Real.sin φ
        + w 2 * Real.cos θ = 0 := by
      rw [← hkey]
      exact hdot
    have hAne : D ≠ 0 := by
      show (w 0 * Real.sin θ) ^ 2 + (w 1 * Real.sin θ) ^ 2 ≠ 0
      rcases hw01' with h | h
      · exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero h hsinne))
          (le_add_of_nonneg_right (sq_nonneg _)))
      · exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero h hsinne))
          (le_add_of_nonneg_left (sq_nonneg _)))
    rcases fiber_square (w 0 * Real.sin θ) (w 1 * Real.sin θ) (w 2 * Real.cos θ) φ hz with h | h
    · rw [← hR, ← hD] at h
      refine Finset.mem_union_left _ (sin_level_mem r1 φ hφ ?_)
      show Real.sin φ = (R - w 1 * Real.sin θ * (w 2 * Real.cos θ)) / D
      rw [eq_div_iff hAne]
      nlinarith [h]
    · rw [← hR, ← hD] at h
      refine Finset.mem_union_right _ (sin_level_mem r2 φ hφ ?_)
      show Real.sin φ = (-R - w 1 * Real.sin θ * (w 2 * Real.cos θ)) / D
      rw [eq_div_iff hAne]
      nlinarith [h]
theorem fiber_fin (M : ℕ) (w : Fin M → Fin 3 → ℝ) (hw : ∀ j : Fin M, w j ≠ 0)
    (θ : ℝ) (hθ1 : 0 < θ) (hθ2 : θ < Real.pi) (hθ3 : θ ≠ Real.pi / 2) :
    ∃ s : Finset ℝ, ∀ φ : ℝ, φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      (∃ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere θ φ) = 0) → φ ∈ s := by
  have hall : ∀ j : Fin M, ∃ s : Finset ℝ, ∀ φ : ℝ, φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      dotProduct (w j) (SphereLib.Slepian.toSphere θ φ) = 0 → φ ∈ s := by
    intro j
    exact fiber_fin_one (w j) (hw j) θ hθ1 hθ2 hθ3
  choose s hs using hall
  refine ⟨Finset.univ.biUnion s, ?_⟩
  intro φ hφ hdot
  obtain ⟨j, hj⟩ := hdot
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hs j φ hφ hj⟩

theorem congr4_fin (M : ℕ) (w : Fin M → Fin 3 → ℝ) (hw : ∀ j : Fin M, w j ≠ 0)
    (F G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h1 : ∀ θ φ θ' φ' : ℝ, Real.sin θ = 0 → F θ φ θ' φ' = G θ φ θ' φ')
    (h2 : ∀ θ φ θ' φ' : ℝ, Real.sin θ' = 0 → F θ φ θ' φ' = G θ φ θ' φ')
    (h3 : ∀ θ φ θ' φ' : ℝ, (∀ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere θ φ) ≠ 0) →
      (∀ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere θ' φ') ≠ 0) →
      F θ φ θ' φ' = G θ φ θ' φ') :
    ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ' =
    ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), G θ φ θ' φ' := by
  have h4 : ∀ θ φ θ' : ℝ, (∀ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere θ φ) ≠ 0) →
      θ' ∈ Set.Icc (0:ℝ) Real.pi → θ' ≠ Real.pi / 2 →
      (∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ') = (∫ φ' in (0:ℝ)..(2 * Real.pi), G θ φ θ' φ') := by
    intro θ φ θ' hgood hθ'mem hθ'
    by_cases hs : Real.sin θ' = 0
    · refine int_congr_fin ∅ _ _ 0 (2 * Real.pi) (by nlinarith [Real.pi_pos]) ?_
      intro t _ _ _
      exact h2 θ φ θ' t hs
    · have hθ'1 : 0 < θ' :=
        lt_of_le_of_ne hθ'mem.1 (fun hh => hs (by rw [← hh]; exact Real.sin_zero))
      have hθ'2 : θ' < Real.pi :=
        lt_of_le_of_ne hθ'mem.2 (fun hh => hs (by rw [hh]; exact Real.sin_pi))
      obtain ⟨s, hs'⟩ := fiber_fin M w hw θ' hθ'1 hθ'2 hθ'
      refine int_congr_fin s _ _ 0 (2 * Real.pi) (by nlinarith [Real.pi_pos]) ?_
      intro t ht1 ht2 htnot
      have hgood2 : ∀ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere θ' t) ≠ 0 := by
        intro j hj
        exact htnot (hs' t ⟨ht1, ht2⟩ ⟨j, hj⟩)
      exact h3 θ φ θ' t hgood hgood2
  have h3l : ∀ θ φ : ℝ, (∀ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere θ φ) ≠ 0) →
      (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ') =
      (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), G θ φ θ' φ') := by
    intro θ φ hgood
    refine int_congr_fin {Real.pi / 2} _ _ 0 Real.pi (by exact Real.pi_pos.le) ?_
    intro t ht1 ht2 htnot
    refine h4 θ φ t hgood ⟨ht1, ht2⟩ ?_
    intro hh
    exact htnot (by simp [hh])
  have h2l : ∀ θ : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → θ ≠ Real.pi / 2 →
      (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        F θ φ θ' φ') =
      (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        G θ φ θ' φ') := by
    intro θ hθmem hθ
    by_cases hs : Real.sin θ = 0
    · refine int_congr_fin ∅ _ _ 0 (2 * Real.pi) (by nlinarith [Real.pi_pos]) ?_
      intro t _ _ _
      exact int2_congr (fun θ' φ' => F θ t θ' φ') (fun θ' φ' => G θ t θ' φ')
        0 Real.pi 0 (2 * Real.pi) (fun θ' φ' => h1 θ t θ' φ' hs)
    · have hθ1 : 0 < θ :=
        lt_of_le_of_ne hθmem.1 (fun hh => hs (by rw [← hh]; exact Real.sin_zero))
      have hθ2 : θ < Real.pi :=
        lt_of_le_of_ne hθmem.2 (fun hh => hs (by rw [hh]; exact Real.sin_pi))
      obtain ⟨s, hs'⟩ := fiber_fin M w hw θ hθ1 hθ2 hθ
      refine int_congr_fin s _ _ 0 (2 * Real.pi) (by nlinarith [Real.pi_pos]) ?_
      intro t ht1 ht2 htnot
      have hgood : ∀ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere θ t) ≠ 0 := by
        intro j hj
        exact htnot (hs' t ⟨ht1, ht2⟩ ⟨j, hj⟩)
      exact h3l θ t hgood
  refine int_congr_fin {Real.pi / 2} _ _ 0 Real.pi (by exact Real.pi_pos.le) ?_
  intro t ht1 ht2 htnot
  exact h2l t ⟨ht1, ht2⟩ (fun hh => htnot (by simp [hh]))

theorem cmp_masks (M : ℕ) (w : Fin M → Fin 3 → ℝ) (hw : ∀ j : Fin M, w j ≠ 0)
    (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (Sg Z : Set ((ℝ × ℝ) × (ℝ × ℝ)))
    (hz : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), q ∈ Z →
      (∃ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere q.1.1 q.1.2) = 0) ∨
      (∃ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere q.2.1 q.2.2) = 0)) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          (1 - Sg.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') =
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          (1 - (Sg ∪ Z).indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') := by
  refine congr4_fin M w hw
    (fun θ φ θ' φ' => Ω.indicator (fun _ => (1:ℝ)) (θ, φ) *
      (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
      (1 - Sg.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
    (fun θ φ θ' φ' => Ω.indicator (fun _ => (1:ℝ)) (θ, φ) *
      (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
      (1 - (Sg ∪ Z).indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ?_ ?_ ?_
  · intro θ φ θ' φ' hs
    rw [hs]
    simp only [mul_zero, zero_mul]
  · intro θ φ θ' φ' hs
    rw [hs]
    simp only [mul_zero, zero_mul]
  · intro θ φ θ' φ' hg1 hg2
    have hq : ((θ, φ), (θ', φ')) ∉ Z := by
      intro hzz
      rcases hz _ hzz with h | h
      · obtain ⟨j, hj⟩ := h
        exact hg1 j hj
      · obtain ⟨j, hj⟩ := h
        exact hg2 j hj
    by_cases hsg : ((θ, φ), (θ', φ')) ∈ Sg
    · have hsgz : ((θ, φ), (θ', φ')) ∈ Sg ∪ Z := Set.mem_union_left Z hsg
      have e1 : Sg.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ')) = 1 := by
        rw [Set.indicator_of_mem hsg]
      have e2 : (Sg ∪ Z).indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ')) = 1 := by
        rw [Set.indicator_of_mem hsgz]
      simp only [e1, e2]
    · have hsgz : ((θ, φ), (θ', φ')) ∉ Sg ∪ Z := by
        intro hh
        rcases (Set.mem_union ((θ, φ), (θ', φ')) Sg Z).mp hh with hh | hh
        · exact hsg hh
        · exact hq hh
      have e1 : Sg.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ')) = 0 :=
        Set.indicator_apply_eq_zero.mpr (fun hh => absurd hh hsg)
      have e2 : (Sg ∪ Z).indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ')) = 0 :=
        Set.indicator_apply_eq_zero.mpr (fun hh => absurd hh hsgz)
      simp only [e1, e2]

theorem plane_pair_mem (M : ℕ) (w : Fin M → Fin 3 → ℝ) (θ φ θ' φ' : ℝ) :
    ((θ, φ), (θ', φ')) ∈
        ({q | (∃ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere q.1.1 q.1.2) = 0) ∨
          (∃ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere q.2.1 q.2.2) = 0)} :
          Set ((ℝ × ℝ) × (ℝ × ℝ))) ↔
      (∃ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere θ φ) = 0) ∨
        (∃ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere θ' φ') = 0) := Iff.rfl

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P →
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs.pnLayoutFeetG Ω P →
    ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition Ω P 0 τ C := by
  intro Ω P hΩ hPge hcb hfeet
  rcases hfeet with ⟨M, w, τ0, C0, hw0, hτ0, hdata⟩
  classical
  refine ⟨min τ0 Real.pi, max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / P), ?_, ?_⟩
  · exact lt_min hτ0 Real.pi_pos
  · intro δ hδ hδτ g hg hg0 hgB
    have hδ0 : δ < τ0 := lt_of_lt_of_le hδτ (min_le_left τ0 Real.pi)
    obtain ⟨m, e, cell, U, exc, N, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
      hdata δ hδ hδ0
    refine ⟨m, e, cell, U, exc, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans h7 (le_max_left C0 _)
    · exact le_trans h8 (le_max_left C0 _)
    · intro i
      exact le_trans (h9 i) (mul_le_mul_of_nonneg_right (le_max_left C0 _) (sq_nonneg δ))
    · intro i
      simp only [mul_zero, zero_mul]
      exact h10 i
    · set Sg : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
        {q | (∃ i, q.1 ∈ cell i ∧ q.2 ∈ cell i) ∨ (∃ i, q.1 ∈ exc i ∧ q.2 ∈ exc i)} with hSgdef
      set Z : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
        {q | (∃ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere q.1.1 q.1.2) = 0) ∨
          (∃ j : Fin M, dotProduct (w j) (SphereLib.Slepian.toSphere q.2.1 q.2.2) = 0)} with hZdef
      have hmask : ∀ (θ φ θ' φ' : ℝ),
          (if (∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)
            then (0:ℝ) else (1:ℝ)) = 1 - Sg.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ')) := by
        intro θ φ θ' φ'
        by_cases hc : (∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨
            (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)
        · simp [hc, hSgdef]
        · simp [hc, hSgdef]
      have hδpi : δ < Real.pi := lt_of_lt_of_le hδτ (min_le_right τ0 Real.pi)
      have hδhalf : δ / 2 ≤ Real.pi := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        nlinarith [hδpi, Real.pi_pos, Real.two_le_pi]
      simp_rw [hmask]
      have hnet : ∀ (θ φ θ' φ' : ℝ), 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
          (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
          SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
          ((θ, φ), (θ', φ')) ∉ Sg ∪ Z →
          ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ
            ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ' := by
        intro θ φ θ' φ' a1 a2 a3 a4 a5 a6 a7 a8
        refine h13 θ φ θ' φ' a1 a2 a3 a4 ?_ ?_ a5 a6 a7 ?_
        · intro j hj
          exact absurd (Set.mem_union_right Sg
            ((plane_pair_mem M w θ φ θ' φ').2 (Or.inl ⟨j, hj⟩))) a8
        · intro j hj
          exact absurd (Set.mem_union_right Sg
            ((plane_pair_mem M w θ φ θ' φ').2 (Or.inr ⟨j, hj⟩))) a8
        · intro hc
          exact absurd (Set.mem_union_left Z hc) a8
      have hcross := pn_cross Ω P δ C0
        hcb hΩ hPge hδ hδhalf g hg hg0 hgB m e cell exc N p (Sg ∪ Z) h11 h12 hnet
      refine le_trans (le_of_eq (cmp_masks M w hw0 Ω g Sg Z ?_)) hcross
      intro q hq
      rw [hZdef] at hq
      exact hq


end SphereLib.Internal.Region.PolygonVertexCellCondition.CrossingBoundToCellCondition
