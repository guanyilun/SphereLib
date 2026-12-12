import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.RotationInvariantCrossingBound
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula
import SphereLib.Internal.Crossing.CapCrossingBound.CapCrossingEstimate
import SphereLib.Internal.Region.CapBoundaryCellCondition
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
import SphereLib.Internal.Region.UnionCrossingBound
import SphereLib.Internal.Region.SeparatedUnionCellCondition
import SphereLib.Internal.Region.RegionShellPlungeLaw
open Matrix

/-! leaf SEPCAPSLAW_whole of blueprint SEPCAPSLAW -/

namespace SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw

-- SEPCAPSLAW_whole: separated caps satisfy the shell law.
-- Route: each cap {p | cos Θ_i ≤ toSphere p · c_i} is a rotated polar cap (CAPCROSS / CAPCELLS
-- transported by ROTCROSS / ROTCELLS through the rotation with third column c_i); the caps are
-- pairwise ρ-separated (arccos triangle inequality), so UNIONCROSS / UNIONCELLS assemble the
-- union; SHELLLAW3 turns crossingBound + cellCondition into the eigenvalue count.

theorem ts_two (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 2 = Real.cos θ :=
  SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_two θ φ

theorem sd_dot (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.sphereDist θ φ θ' φ' =
      Real.arccos (SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ') :=
  SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot θ φ θ' φ'

theorem ts_norm (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 :=
  SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ φ

theorem polarMat_col2 (θ₀ φ₀ : ℝ) (j : Fin 3) :
    SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat θ₀ φ₀ j 2 =
      SphereLib.Slepian.toSphere θ₀ φ₀ j := by
  simp [SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat,
    SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarCols, SphereLib.Slepian.toSphere,
    Matrix.cons_val_two, Matrix.tail_cons]

theorem key_dot (θ₀ φ₀ : ℝ) (y : Fin 3 → ℝ) :
    ((SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat θ₀ φ₀).transpose *ᵥ y) 2 =
      y ⬝ᵥ SphereLib.Slepian.toSphere θ₀ φ₀ := by
  rw [Matrix.mulVec_apply]
  have hcol : ((SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat θ₀ φ₀).transpose).row 2
      = SphereLib.Slepian.toSphere θ₀ φ₀ := by
    funext j
    simp [Matrix.row, Matrix.transpose_apply, polarMat_col2]
  rw [hcol]
  exact dotProduct_comm _ _

theorem E_meas (Θ : ℝ) : MeasurableSet {v : Fin 3 → ℝ | Real.cos Θ ≤ v 2} :=
  measurableSet_le measurable_const (by fun_prop)

theorem preE_eq (Θ : ℝ) :
    {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ {v : Fin 3 → ℝ | Real.cos Θ ≤ v 2}} =
      {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} := by
  refine Set.ext fun p => ?_
  simp only [Set.mem_setOf_eq, ts_two]

theorem rotE_eq (Θ θc φc : ℝ) (c : Fin 3 → ℝ) (hsc : SphereLib.Slepian.toSphere θc φc = c) :
    {p : ℝ × ℝ | Real.cos Θ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c} =
      {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
        {v : Fin 3 → ℝ | (SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat θc φc).transpose *ᵥ v
          ∈ {w : Fin 3 → ℝ | Real.cos Θ ≤ w 2}}} := by
  refine Set.ext fun p => ?_
  simp only [Set.mem_setOf_eq]
  rw [key_dot, hsc]

theorem cap_cross (Θ θc φc : ℝ) (c : Fin 3 → ℝ) (hsc : SphereLib.Slepian.toSphere θc φc = c)
    (h0 : 0 < Θ) (hπ : Θ < Real.pi) :
    SphereLib.Slepian.crossingBound
      {p : ℝ × ℝ | Real.cos Θ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c} (2 * Real.pi * Real.sin Θ) := by
  have hE : MeasurableSet {v : Fin 3 → ℝ | Real.cos Θ ≤ v 2} := E_meas Θ
  have hSO : SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat θc φc
      ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat_SO θc φc
  have hbase : SphereLib.Slepian.crossingBound
      {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ {v : Fin 3 → ℝ | Real.cos Θ ≤ v 2}}
      (2 * Real.pi * Real.sin Θ) := by
    rw [preE_eq]
    exact SphereLib.Internal.Crossing.CapCrossingBound.CapCrossingEstimate.main Θ h0 hπ
  have htr := SphereLib.Internal.Crossing.RotationInvariantCrossingBound.main
      {v : Fin 3 → ℝ | Real.cos Θ ≤ v 2}
      (SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat θc φc) (2 * Real.pi * Real.sin Θ)
      hE hSO hbase
  rw [rotE_eq Θ θc φc c hsc]
  exact htr

theorem cap_cells (Θ θc φc : ℝ) (c : Fin 3 → ℝ) (hsc : SphereLib.Slepian.toSphere θc φc = c)
    (h0 : 0 < Θ) (hπ : Θ < Real.pi) :
    ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition
      {p : ℝ × ℝ | Real.cos Θ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c}
      (2 * Real.pi * Real.sin Θ) (|Real.cot Θ|) τ C := by
  obtain ⟨τ, C, hτ, hcell⟩ := SphereLib.Internal.Region.CapBoundaryCellCondition.main Θ h0 hπ
  have hE : MeasurableSet {v : Fin 3 → ℝ | Real.cos Θ ≤ v 2} := E_meas Θ
  have hSO : SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat θc φc
      ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat_SO θc φc
  have hbase : SphereLib.Slepian.cellCondition
      {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ {v : Fin 3 → ℝ | Real.cos Θ ≤ v 2}}
      (2 * Real.pi * Real.sin Θ) (|Real.cot Θ|) τ C := by
    rw [preE_eq]
    exact hcell
  have htr := SphereLib.Internal.Crossing.RotationInvariantCellCondition.main
      {v : Fin 3 → ℝ | Real.cos Θ ≤ v 2}
      (SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat θc φc) (2 * Real.pi * Real.sin Θ)
      (|Real.cot Θ|) τ C hE hSO hbase
  refine ⟨τ, C, hτ, ?_⟩
  rw [rotE_eq Θ θc φc c hsc]
  exact htr

theorem unit_sum (c : Fin 3 → ℝ) (hc : c ⬝ᵥ c = 1) : ∑ i : Fin 3, (c i) ^ 2 = 1 := by
  rw [← hc]
  simp only [dotProduct]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem capvec_main (Θ : ℝ) (c : Fin 3 → ℝ) (hc : c ⬝ᵥ c = 1) (h0 : 0 < Θ) (hπ : Θ < Real.pi) :
    SphereLib.Slepian.crossingBound
      {p : ℝ × ℝ | Real.cos Θ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c} (2 * Real.pi * Real.sin Θ) ∧
    (∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition
      {p : ℝ × ℝ | Real.cos Θ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c}
      (2 * Real.pi * Real.sin Θ) (|Real.cot Θ|) τ C) := by
  have hsum := unit_sum c hc
  have hsc : SphereLib.Slepian.toSphere
      (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart c).1
      (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart c).2 = c :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart_sphere c hsum
  exact ⟨cap_cross Θ _ _ c hsc h0 hπ, cap_cells Θ _ _ c hsc h0 hπ⟩

theorem gap_le_dist (Θi Θj : ℝ) (h0i : 0 ≤ Θi) (hπi : Θi ≤ Real.pi) (h0j : 0 ≤ Θj)
    (hπj : Θj ≤ Real.pi) (u w a b : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hui : Real.cos Θi ≤ u ⬝ᵥ a) (hwj : Real.cos Θj ≤ w ⬝ᵥ b) :
    Real.arccos (a ⬝ᵥ b) - Θi - Θj ≤ Real.arccos (u ⬝ᵥ w) := by
  have hai : Real.arccos (a ⬝ᵥ u) ≤ Θi := by
    have h : Real.arccos (u ⬝ᵥ a) ≤ Real.arccos (Real.cos Θi) :=
      Real.arccos_le_arccos hui
    rw [Real.arccos_cos h0i hπi, dotProduct_comm u a] at h
    exact h
  have hbh : Real.arccos (b ⬝ᵥ w) ≤ Θj := by
    have h : Real.arccos (w ⬝ᵥ b) ≤ Real.arccos (Real.cos Θj) :=
      Real.arccos_le_arccos hwj
    rw [Real.arccos_cos h0j hπj, dotProduct_comm w b] at h
    exact h
  have t1 : Real.arccos (a ⬝ᵥ b) ≤ Real.arccos (a ⬝ᵥ u) + Real.arccos (u ⬝ᵥ b) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle a b u ha hb hu
  have t2 : Real.arccos (u ⬝ᵥ b) ≤ Real.arccos (u ⬝ᵥ w) + Real.arccos (w ⬝ᵥ b) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle u b w hu hb hw
  have hswap : Real.arccos (w ⬝ᵥ b) = Real.arccos (b ⬝ᵥ w) := by
    rw [dotProduct_comm w b]
  linarith

theorem gap_le_sd {k : ℕ} (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ)
    (hunit : ∀ t : Fin k, c t ⬝ᵥ c t = 1) (hΘ : ∀ t : Fin k, 0 < Θ t ∧ Θ t < Real.pi)
    (i j : Fin k) (p q : ℝ × ℝ)
    (hp : Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i)
    (hq : Real.cos (Θ j) ≤ SphereLib.Slepian.toSphere q.1 q.2 ⬝ᵥ c j) :
    Real.arccos (c i ⬝ᵥ c j) - Θ i - Θ j ≤ SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2 := by
  rw [sd_dot]
  exact gap_le_dist (Θ i) (Θ j) (le_of_lt (hΘ i).1) (le_of_lt (hΘ i).2)
    (le_of_lt (hΘ j).1) (le_of_lt (hΘ j).2)
    (SphereLib.Slepian.toSphere p.1 p.2) (SphereLib.Slepian.toSphere q.1 q.2) (c i) (c j)
    (ts_norm p.1 p.2) (ts_norm q.1 q.2) (hunit i) (hunit j) hp hq

theorem omegak_meas (k : ℕ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ) :
    MeasurableSet {p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i} := by
  have h : {p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i}
      = ⋃ i : Fin k, {p : ℝ × ℝ | Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i} := by
    refine Set.ext fun p => ?_
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [h]
  refine MeasurableSet.iUnion fun i => ?_
  refine IsClosed.measurableSet ?_
  refine isClosed_le continuous_const ?_
  exact Continuous.dotProduct
    (SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere) continuous_const

theorem exists_fin_one {P : Fin 1 → Prop} : (∃ i : Fin 1, P i) ↔ P 0 :=
  ⟨fun ⟨i, hi⟩ => by rw [Fin.fin_one_eq_zero i] at hi; exact hi, fun h => ⟨0, h⟩⟩

theorem union_main : ∀ (k : ℕ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ),
    (∀ i : Fin k, c i ⬝ᵥ c i = 1) →
    (∀ i : Fin k, 0 < Θ i ∧ Θ i < Real.pi) →
    (∀ i j : Fin k, i ≠ j → Θ i + Θ j < Real.arccos (c i ⬝ᵥ c j)) →
    0 < k →
    SphereLib.Slepian.crossingBound
      {p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i}
      (∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i)) ∧
    (∃ κ τ C : ℝ, 0 ≤ κ ∧ 0 < τ ∧ SphereLib.Slepian.cellCondition
      {p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i}
      (∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i)) κ τ C) := by
  intro k
  induction k with
  | zero =>
    intro c Θ _ _ _ hk
    exact absurd hk (Nat.not_lt_zero 0)
  | succ k ih =>
    intro c Θ hunit hΘ hsep hk
    by_cases hk0 : k = 0
    · subst hk0
      have hcross := (capvec_main (Θ 0) (c 0) (hunit 0) (hΘ 0).1 (hΘ 0).2).1
      have hcells := (capvec_main (Θ 0) (c 0) (hunit 0) (hΘ 0).1 (hΘ 0).2).2
      have hset : {p : ℝ × ℝ | ∃ i : Fin 1, Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i}
          = {p : ℝ × ℝ | Real.cos (Θ 0) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c 0} := by
        refine Set.ext fun p => ?_
        simp only [Set.mem_setOf_eq]
        rw [exists_fin_one]
      have hsum1 : (∑ i : Fin 1, 2 * Real.pi * Real.sin (Θ i)) = 2 * Real.pi * Real.sin (Θ 0) := by
        rw [Fin.sum_univ_one]
      obtain ⟨τ, C, hτ, hcell⟩ := hcells
      rw [hset, hsum1]
      exact ⟨hcross, ⟨|Real.cot (Θ 0)|, τ, C, abs_nonneg _, hτ, hcell⟩⟩
    · have hk1 : 0 < k := Nat.pos_of_ne_zero hk0
      have ih' := ih (fun i => c i.castSucc) (fun i => Θ i.castSucc)
        (fun i => hunit i.castSucc) (fun i => hΘ i.castSucc)
        (fun i j hij => hsep i.castSucc j.castSucc
          (fun he => hij (Fin.castSucc_injective k he))) hk1
      have hrest_set :
          {p : ℝ × ℝ | ∃ i : Fin (k + 1), Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i}
          = {p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i.castSucc) ≤
              SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i.castSucc}
            ∪ {p : ℝ × ℝ | Real.cos (Θ (Fin.last k)) ≤
              SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c (Fin.last k)} := by
        refine Set.ext fun p => ?_
        simp only [Set.mem_setOf_eq, Set.mem_union]
        rw [Fin.exists_fin_succ']
      have hsumk : (∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i.castSucc))
          + 2 * Real.pi * Real.sin (Θ (Fin.last k))
          = ∑ i : Fin (k + 1), 2 * Real.pi * Real.sin (Θ i) := by
        rw [Fin.sum_univ_castSucc]
      have hrestM : MeasurableSet
          {p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i.castSucc) ≤
            SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i.castSucc} :=
        omegak_meas k (fun i => c i.castSucc) (fun i => Θ i.castSucc)
      have hheadM : MeasurableSet
          {p : ℝ × ℝ | Real.cos (Θ (Fin.last k)) ≤
            SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c (Fin.last k)} := by
        refine IsClosed.measurableSet ?_
        refine isClosed_le continuous_const ?_
        exact Continuous.dotProduct
          (SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere) continuous_const
      have hPpos : 0 < ∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i.castSucc) := by
        refine Finset.sum_pos (fun i _ => ?_) ?_
        · exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
            (Real.sin_pos_of_pos_of_lt_pi (hΘ i.castSucc).1 (hΘ i.castSucc).2)
        · exact ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
      have hPhead : 0 < 2 * Real.pi * Real.sin (Θ (Fin.last k)) :=
        mul_pos (mul_pos (by norm_num) Real.pi_pos)
          (Real.sin_pos_of_pos_of_lt_pi (hΘ (Fin.last k)).1 (hΘ (Fin.last k)).2)
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
      set gaps : Finset ℝ := (Finset.univ : Finset (Fin k)).image
        (fun i => Real.arccos (c i.castSucc ⬝ᵥ c (Fin.last k)) - Θ i.castSucc - Θ (Fin.last k))
        with hgaps
      have hgapsne : gaps.Nonempty := by
        rw [hgaps]
        exact Finset.image_nonempty.mpr hne
      set ρ : ℝ := gaps.min' hgapsne with hρ
      have hρpos : 0 < ρ := by
        have hmem : ρ ∈ gaps := Finset.min'_mem _ _
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        rw [← hi]
        have hsepik : Θ i.castSucc + Θ (Fin.last k)
            < Real.arccos (c i.castSucc ⬝ᵥ c (Fin.last k)) :=
          hsep i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
        linarith
      have hρle : ∀ i : Fin k,
          ρ ≤ Real.arccos (c i.castSucc ⬝ᵥ c (Fin.last k)) - Θ i.castSucc - Θ (Fin.last k) := by
        intro i
        refine Finset.min'_le _ _ ?_
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hcross_r : SphereLib.Slepian.crossingBound
          {p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i.castSucc) ≤
            SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i.castSucc}
          (∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i.castSucc)) := ih'.1
      obtain ⟨κr, τr, Cr, hκr, hτr, hcellr⟩ := ih'.2
      have hcap := capvec_main (Θ (Fin.last k)) (c (Fin.last k)) (hunit (Fin.last k))
        (hΘ (Fin.last k)).1 (hΘ (Fin.last k)).2
      have hcross_h : SphereLib.Slepian.crossingBound
          {p : ℝ × ℝ | Real.cos (Θ (Fin.last k)) ≤
            SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c (Fin.last k)}
          (2 * Real.pi * Real.sin (Θ (Fin.last k))) := hcap.1
      obtain ⟨τh, Ch, hτh, hcellh⟩ := hcap.2
      have hsep_both : ∀ p ∈ ({p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i.castSucc) ≤
            SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i.castSucc} : Set (ℝ × ℝ)),
          ∀ q ∈ ({p : ℝ × ℝ | Real.cos (Θ (Fin.last k)) ≤
            SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c (Fin.last k)} : Set (ℝ × ℝ)),
          ρ ≤ SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2 := by
        intro p hp q hq
        obtain ⟨i, hi⟩ := hp
        have hgap := @gap_le_sd (k + 1) c Θ hunit hΘ i.castSucc (Fin.last k) p q hi hq
        have := hρle i
        linarith
      have hunion_cross := SphereLib.Internal.Region.UnionCrossingBound.main
        {p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i.castSucc) ≤
          SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i.castSucc}
        {p : ℝ × ℝ | Real.cos (Θ (Fin.last k)) ≤
          SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c (Fin.last k)}
        (∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i.castSucc))
        (2 * Real.pi * Real.sin (Θ (Fin.last k)))
        hrestM hheadM hcross_r hcross_h
      have hunion_cells := SphereLib.Internal.Region.SeparatedUnionCellCondition.main
        {p : ℝ × ℝ | ∃ i : Fin k, Real.cos (Θ i.castSucc) ≤
          SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i.castSucc}
        {p : ℝ × ℝ | Real.cos (Θ (Fin.last k)) ≤
          SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c (Fin.last k)}
        (∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i.castSucc))
        (2 * Real.pi * Real.sin (Θ (Fin.last k)))
        κr (|Real.cot (Θ (Fin.last k))|) τr τh Cr Ch ρ
        hrestM hheadM hPpos hPhead hκr (abs_nonneg _) hτr hτh hρpos
        hcross_r hcross_h hcellr hcellh hsep_both
      obtain ⟨τ, C, hτ, hcell⟩ := hunion_cells
      refine ⟨?_, max κr (|Real.cot (Θ (Fin.last k))|), τ, C, le_max_of_le_left hκr, hτ, ?_⟩
      · rw [hrest_set, ← hsumk]
        exact hunion_cross
      · rw [hrest_set, ← hsumk]
        exact hcell

theorem main : ∀ (k : ℕ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ), 0 < k → (∀ i, c i ⬝ᵥ c i = 1) →
  (∀ i, 0 < Θ i ∧ Θ i < Real.pi) → (∀ i j, i ≠ j → Θ i + Θ j < Real.arccos (c i ⬝ᵥ c j)) →
  let Ω : Set (ℝ × ℝ) := {p | ∃ i, Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i}
  let P : ℝ := ∑ i, 2 * Real.pi * Real.sin (Θ i)
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by
  intro k c Θ hk hunit hΘ hsep Ω P hH ε hε0 hε1
  have hU := union_main k c Θ hunit hΘ hsep hk
  obtain ⟨hcross, κ, τ, C, _, hτ, hcell⟩ := hU
  have hM : MeasurableSet Ω := omegak_meas k c Θ
  have hP : 0 < P := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ =>
      mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (Real.sin_pos_of_pos_of_lt_pi (hΘ i).1 (hΘ i).2)) hne
  exact SphereLib.Internal.Region.RegionShellPlungeLaw.main Ω P κ τ C hM hP hτ hcross hcell hH ε hε0 hε1


end SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw
