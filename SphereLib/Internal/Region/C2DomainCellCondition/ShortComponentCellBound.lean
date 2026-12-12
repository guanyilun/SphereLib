import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_short of blueprint C2CELLS2_whole_c2_layout_c2_cells -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.ShortComponentCellBound

theorem cc_chi_one (Ω : Set (ℝ × ℝ)) (q : ℝ × ℝ) (hq : q ∈ Ω) : Ω.indicator (fun _ => (1:ℝ)) q = 1 :=
  Set.indicator_of_mem hq (fun _ : ℝ × ℝ => (1:ℝ))

theorem cc_chi_zero (Ω : Set (ℝ × ℝ)) (q : ℝ × ℝ) (hq : q ∉ Ω) : Ω.indicator (fun _ => (1:ℝ)) q = 0 :=
  Set.indicator_of_notMem hq (fun _ : ℝ × ℝ => (1:ℝ))

theorem cc_near_nonneg (N : ℕ) (pt : Fin N → ℝ × ℝ) (g : ℝ → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (θ φ θ' φ' : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) (hθ' : θ' ∈ Set.Icc (0:ℝ) Real.pi) :
    0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.subNear N pt g θ φ θ' φ' := by
  have hsum : (0:ℝ) ≤ ∑ k : Fin N, if SphereLib.Slepian.sphereDist (pt k).1 (pt k).2 θ φ ≤
      3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0 := by
    refine Finset.sum_nonneg (fun k _ => ?_)
    by_cases h : SphereLib.Slepian.sphereDist (pt k).1 (pt k).2 θ φ ≤
        3 * SphereLib.Slepian.sphereDist θ φ θ' φ' <;> simp [h, hg0]
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hs' : 0 ≤ Real.sin θ' := Real.sin_nonneg_of_mem_Icc hθ'
  exact mul_nonneg (mul_nonneg hsum hs) hs'

theorem cc_pt_nonneg (Ω : Set (ℝ × ℝ)) (δ : ℝ) (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (θ φ θ' φ' : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) (hθ' : θ' ∈ Set.Icc (0:ℝ) Real.pi) :
    0 ≤ Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
        (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
          (Classical.propDecidable _) (0:ℝ) 1) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' := by
  have a1 : 0 ≤ Ω.indicator (fun _ => (1:ℝ)) (θ, φ) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_ind_nonneg Ω (θ, φ)
  have a2 : 0 ≤ 1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ') :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_one_sub_ind_nonneg Ω (θ', φ')
  have a3 : 0 ≤ (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _)
      (0:ℝ) 1) := by
    by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' <;> simp [h]
  have a4 : 0 ≤ (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨
      (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)) (Classical.propDecidable _) (0:ℝ) 1) := by
    by_cases h : (∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨
        (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i) <;> simp [h]
  have a5 : 0 ≤ g (SphereLib.Slepian.sphereDist θ φ θ' φ') :=
    hg0 (SphereLib.Slepian.sphereDist θ φ θ' φ')
  have a6 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have a7 : 0 ≤ Real.sin θ' := Real.sin_nonneg_of_mem_Icc hθ'
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1 a2) a3) a4) a5) a6) a7

theorem cc_zero_le {a b : ℝ} (ha : a = 0) (hb : 0 ≤ b) : a ≤ b := by
  rw [ha]
  exact hb

theorem cc_pt_le (Ω : Set (ℝ × ℝ)) (δ : ℝ) (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (N : ℕ) (pt : Fin N → ℝ × ℝ)
    (hg0 : ∀ u, 0 ≤ g u)
    (hfeet : ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
        (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
        SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
        ¬ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)) →
        ∃ k : Fin N, SphereLib.Slepian.sphereDist (pt k).1 (pt k).2 θ φ ≤
          3 * SphereLib.Slepian.sphereDist θ φ θ' φ')
    (θ φ θ' φ' : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) (hθ' : θ' ∈ Set.Icc (0:ℝ) Real.pi) :
    Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
        (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
          (Classical.propDecidable _) (0:ℝ) 1) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' ≤
      SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.subNear N pt g θ φ θ' φ' := by
  have hnn : 0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.subNear N pt g θ φ θ' φ' :=
    cc_near_nonneg N pt g hg0 θ φ θ' φ' hθ hθ'
  have hF0 : Ω.indicator (fun _ => (1:ℝ)) (θ, φ) = 0 →
      Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
        (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
          (Classical.propDecidable _) (0:ℝ) 1) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' = 0 := by
    intro h
    rw [h]
    ring
  have hF1 : Ω.indicator (fun _ => (1:ℝ)) (θ', φ') = 1 →
      Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
        (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
          (Classical.propDecidable _) (0:ℝ) 1) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' = 0 := by
    intro h
    rw [h]
    ring
  by_cases hA : (θ, φ) ∈ Ω
  swap
  · exact cc_zero_le (hF0 (cc_chi_zero Ω (θ, φ) hA)) hnn
  by_cases hB : (θ', φ') ∈ Ω
  · exact cc_zero_le (hF1 (cc_chi_one Ω (θ', φ') hB)) hnn
  by_cases hS : δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ'
  · have hF : Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
        (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
          (Classical.propDecidable _) (0:ℝ) 1) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' = 0 := by
      rw [if_pos hS]
      ring
    exact cc_zero_le hF hnn
  by_cases hC : (∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)
  · have hF : Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
        (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
        (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
          (Classical.propDecidable _) (0:ℝ) 1) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' = 0 := by
      rw [if_pos hC]
      ring
    exact cc_zero_le hF hnn
  have hdist : SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 := lt_of_not_ge hS
  obtain ⟨k, hk⟩ := hfeet θ φ θ' φ' hθ.1 hθ.2 hθ'.1 hθ'.2 hA hB hdist hC
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hs' : 0 ≤ Real.sin θ' := Real.sin_nonneg_of_mem_Icc hθ'
  have hsum : g (SphereLib.Slepian.sphereDist θ φ θ' φ') ≤
      ∑ j : Fin N, if SphereLib.Slepian.sphereDist (pt j).1 (pt j).2 θ φ ≤
          3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0 := by
    have hterm : (if SphereLib.Slepian.sphereDist (pt k).1 (pt k).2 θ φ ≤
        3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) =
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') := if_pos hk
    have hle : (if SphereLib.Slepian.sphereDist (pt k).1 (pt k).2 θ φ ≤
        3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) ≤
        ∑ j : Fin N, if SphereLib.Slepian.sphereDist (pt j).1 (pt j).2 θ φ ≤
          3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0 :=
      Finset.single_le_sum
        (f := fun j : Fin N => if SphereLib.Slepian.sphereDist (pt j).1 (pt j).2 θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0)
        (s := Finset.univ)
        (fun j _ => by
          by_cases h : SphereLib.Slepian.sphereDist (pt j).1 (pt j).2 θ φ ≤
              3 * SphereLib.Slepian.sphereDist θ φ θ' φ' <;> simp [h, hg0])
        (Finset.mem_univ k)
    rw [hterm] at hle
    exact hle
  have hF : Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
      (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
      (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
        (Classical.propDecidable _) (0:ℝ) 1) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' =
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' := by
    rw [cc_chi_one Ω (θ, φ) hA, cc_chi_zero Ω (θ', φ') hB, if_neg hS, if_neg hC]
    ring
  rw [hF]
  have h1 : g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ ≤
      (∑ j : Fin N, if SphereLib.Slepian.sphereDist (pt j).1 (pt j).2 θ φ ≤
          3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) * Real.sin θ :=
    mul_le_mul_of_nonneg_right hsum hs
  have h2 : g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' ≤
      (∑ j : Fin N, if SphereLib.Slepian.sphereDist (pt j).1 (pt j).2 θ φ ≤
          3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) * Real.sin θ * Real.sin θ' :=
    mul_le_mul_of_nonneg_right h1 hs'
  exact h2

theorem cc_int1_zero (f : ℝ → ℝ) (a b : ℝ) (h : ∀ x, f x = 0) : (∫ x in a..b, f x) = 0 := by
  have step1 : (∫ x in a..b, f x) = (∫ x in a..b, (0:ℝ)) :=
    intervalIntegral.integral_congr (fun x _ => h x)
  have step2 : (∫ x in a..b, (0:ℝ)) = 0 := intervalIntegral.integral_zero
  exact step1.trans step2

theorem cc_int4_zero (F : ℝ → ℝ → ℝ → ℝ → ℝ) (h : ∀ θ φ θ' φ' : ℝ, F θ φ θ' φ' = 0) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ') = 0 := by
  have e4 : ∀ θ φ θ' : ℝ, (∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ') = 0 :=
    fun θ φ θ' => cc_int1_zero (fun φ' => F θ φ θ' φ') 0 (2 * Real.pi) (fun x => h θ φ θ' x)
  have e3 : ∀ θ φ : ℝ, (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ') = 0 :=
    fun θ φ => cc_int1_zero (fun θ' => ∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ') 0 Real.pi (e4 θ φ)
  have e2 : ∀ θ : ℝ, (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ θ' in (0:ℝ)..Real.pi,
      ∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ') = 0 :=
    fun θ => cc_int1_zero (fun φ => ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
      F θ φ θ' φ') 0 (2 * Real.pi) (e3 θ)
  exact cc_int1_zero (fun θ => ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ θ' in (0:ℝ)..Real.pi,
    ∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ') 0 Real.pi (e2)

theorem cc_arith (P δ C₀ : ℝ) (N : ℕ) (hδ : 0 < δ) (hP : 0 < P) (hN : (N:ℝ) ≤ C₀ / δ) :
    (N:ℝ) * 18 * Real.pi ^ 2 ≤ (max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) (0:ℝ)) * P / δ := by
  have hpow : (0:ℝ) ≤ Real.pi ^ 2 := sq_nonneg Real.pi
  have hX : 18 * Real.pi ^ 2 * C₀ / P ≤ max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) 0 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hXP : (18 * Real.pi ^ 2 * C₀ / P) * P = 18 * Real.pi ^ 2 * C₀ := by
    field_simp [ne_of_gt hP]
  have h3 : 18 * Real.pi ^ 2 * C₀ ≤ max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) 0 * P :=
    le_trans (le_of_eq hXP.symm) (mul_le_mul_of_nonneg_right hX (le_of_lt hP))
  have h2 : (C₀ / δ) * 18 * Real.pi ^ 2 = 18 * Real.pi ^ 2 * C₀ / δ := by
    field_simp [ne_of_gt hδ]
  have h5 : 18 * Real.pi ^ 2 * C₀ / δ ≤ max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) 0 * P / δ :=
    div_le_div_of_nonneg_right h3 (le_of_lt hδ)
  have h1 : (N:ℝ) * 18 * Real.pi ^ 2 ≤ (C₀ / δ) * 18 * Real.pi ^ 2 := by
    have a1 : (N:ℝ) * 18 ≤ (C₀ / δ) * 18 := mul_le_mul_of_nonneg_right hN (by norm_num)
    exact mul_le_mul_of_nonneg_right a1 hpow
  calc (N:ℝ) * 18 * Real.pi ^ 2 ≤ (C₀ / δ) * 18 * Real.pi ^ 2 := h1
    _ = 18 * Real.pi ^ 2 * C₀ / δ := h2
    _ ≤ max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) 0 * P / δ := h5

theorem cc_core (Ω : Set (ℝ × ℝ)) (P κ δ C₀ : ℝ) (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (N : ℕ) (pt : Fin N → ℝ × ℝ) (g : ℝ → ℝ)
    (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) (hgB : ∃ B, ∀ u, g u ≤ B)
    (hPge : 0 ≤ P) (hδ : 0 < δ) (hN : (N:ℝ) ≤ C₀ / δ)
    (hp : ∀ k, 0 < (pt k).1 ∧ (pt k).1 < Real.pi)
    (hfeet : ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
        (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
        SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
        ¬ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)) →
        ∃ k : Fin N, SphereLib.Slepian.sphereDist (pt k).1 (pt k).2 θ φ ≤
          3 * SphereLib.Slepian.sphereDist θ φ θ' φ')
    (hP0 : P = 0 → (∀ q : ℝ × ℝ, q ∈ Ω) ∨ (∀ q : ℝ × ℝ, q ∉ Ω)) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
          (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
            (Classical.propDecidable _) (0:ℝ) 1) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
      (max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) (0:ℝ)) * P / δ *
        ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
  by_cases hPz : P = 0
  · obtain hΩall | hΩnone := hP0 hPz
    · have hz : ∀ θ φ θ' φ' : ℝ,
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
            (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
              (Classical.propDecidable _) (0:ℝ) 1) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' = 0 := by
        intro θ φ θ' φ'
        rw [cc_chi_one Ω (θ', φ') (hΩall (θ', φ'))]
        ring
      have hL : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
            Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
              (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
              (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
                (Classical.propDecidable _) (0:ℝ) 1) *
              g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') = 0 :=
        cc_int4_zero _ hz
      have hR : (max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) (0:ℝ)) * P / δ *
          (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) = 0 := by
        simp [hPz]
      exact le_trans (le_of_eq hL) (le_of_eq hR.symm)
    · have hz : ∀ θ φ θ' φ' : ℝ,
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
            (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
              (Classical.propDecidable _) (0:ℝ) 1) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' = 0 := by
        intro θ φ θ' φ'
        rw [cc_chi_zero Ω (θ, φ) (hΩnone (θ, φ))]
        ring
      have hL : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
            Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
              (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
              (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
                (Classical.propDecidable _) (0:ℝ) 1) *
              g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') = 0 :=
        cc_int4_zero _ hz
      have hR : (max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) (0:ℝ)) * P / δ *
          (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) = 0 := by
        simp [hPz]
      exact le_trans (le_of_eq hL) (le_of_eq hR.symm)
  · have hP : 0 < P := lt_of_not_ge (fun h => hPz (le_antisymm h hPge))
    obtain ⟨B, hB⟩ := hgB
    have hB0 : 0 ≤ B := le_trans (hg0 0) (hB 0)
    have hgBd : ∀ u, |g u| ≤ B := fun u => abs_le.mpr ⟨by linarith [hg0 u, hB u], hB u⟩
    have hmono : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
            (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
              (Classical.propDecidable _) (0:ℝ) 1) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
        (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
            SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.subNear N pt g θ φ θ' φ') :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_mono4
        (F := fun θ φ θ' φ' =>
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0:ℝ) 1) *
            (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
              (Classical.propDecidable _) (0:ℝ) 1) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
        (G := fun θ φ θ' φ' =>
          SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.subNear N pt g θ φ θ' φ')
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_near_meas N pt g hg)
        ((N:ℝ) * B)
        (fun θ φ θ' φ' =>
          SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_near_bnd N pt g B hgBd hB0 θ φ θ' φ')
        (fun θ φ θ' φ' hθ hθ' => cc_pt_nonneg Ω δ m e cell exc g hg0 θ φ θ' φ' hθ hθ')
        (fun θ φ θ' φ' hθ hθ' => cc_pt_le Ω δ m e cell exc g N pt hg0 hfeet θ φ θ' φ' hθ hθ')
    have hnear : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.subNear N pt g θ φ θ' φ') ≤
        (N:ℝ) * 18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_near_stat N pt g hp hg hg0 ⟨B, hB⟩
    have hI0 : (0:ℝ) ≤ ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit.sub_ii_nonneg
        (f := fun u : ℝ => g u * u ^ 2 * Real.sin u) (a := 0) (b := Real.pi)
        (le_of_lt Real.pi_pos)
        (fun u hu => mul_nonneg (mul_nonneg (hg0 u) (sq_nonneg u))
          (Real.sin_nonneg_of_mem_Icc (Set.Ioc_subset_Icc_self hu)))
    have harith : (N:ℝ) * 18 * Real.pi ^ 2 ≤
        (max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) (0:ℝ)) * P / δ :=
      cc_arith P δ C₀ N hδ hP hN
    have hmul : ((N:ℝ) * 18 * Real.pi ^ 2) * (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) ≤
        ((max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) (0:ℝ)) * P / δ) *
          (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) :=
      mul_le_mul_of_nonneg_right harith hI0
    exact le_trans (le_trans hmono hnear) hmul

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (P κ : ℝ), 0 ≤ P → 0 ≤ κ →
(P = 0 → (∀ p : ℝ × ℝ, p ∈ Ω) ∨ (∀ p : ℝ × ℝ, p ∉ Ω)) →
c2FeetLayout Ω P κ → ∃ τ C : ℝ, 0 ≤ C ∧ 0 < τ ∧ c2ShortLayout Ω P κ τ C := by
  intro Ω P κ hPge hκ hP0 hf
  obtain ⟨τ₀, C₀, hτ0, hdata⟩ := hf
  refine ⟨τ₀, max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) (0:ℝ), le_max_right _ _, hτ0, ?_⟩
  intro δ hδ0 hδτ g hg hg0 hgB
  obtain ⟨m, e, cell, U, exc, N, pt, hcell, hexc, hdisj, hdisjE, hdisjCE, hU, hm, he, harea,
    hmask, hN, hp, hfeet⟩ := hdata δ hδ0 hδτ
  have hC0le : C₀ ≤ max (max C₀ (18 * Real.pi ^ 2 * C₀ / P)) (0:ℝ) :=
    le_trans (le_max_left C₀ _) (le_max_left _ 0)
  refine ⟨m, e, cell, U, exc, hcell, hexc, hdisj, hdisjE, hdisjCE, hU,
    le_trans hm hC0le, le_trans he hC0le,
    (fun i => le_trans (harea i) (mul_le_mul_of_nonneg_right hC0le (sq_nonneg δ))),
    (fun i => le_trans (hmask i) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC0le hκ) (pow_nonneg (le_of_lt hδ0) 3))), ?_⟩
  exact cc_core Ω P κ δ C₀ m e cell exc N pt g hg hg0 hgB hPge hδ0 hN hp hfeet hP0


end SphereLib.Internal.Region.C2DomainCellCondition.ShortComponentCellBound
