import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs

/-! leaf PGCELLS_whole_pn_layout_pn_pole of blueprint PGCELLS_whole_pn_layout -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonPoleGeometry

/-! POLYCELLS2_pl_pole: pole avoidance for the polygon layout feet.
    Statement: ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v → SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plPole n v
    Plan: on edge `i` the feet `SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i (start + kδ)` move along a great circle; a great
    circle contains at most the two coordinate poles, so for each sign only one shift
    `σ i ∈ [0, δ/4]` is bad; three candidate shifts `0, δ/8, δ/4` therefore contain a good one. -/

/-! ## Part 1: dot-product identities for the edge frames -/

def cr (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) : Fin 3 → ℝ :=
  crossProduct (v i) (v (finRotate (n + 3) i))

theorem pgNrm_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = (Real.sqrt (cr n v i ⬝ᵥ cr n v i))⁻¹ • cr n v i := rfl

theorem pgLen_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i = Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) := rfl

theorem cross_t_dot_zero (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ v i = 0 := by
  show crossProduct (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) ⬝ᵥ v i = 0
  rw [dotProduct_comm]
  exact dot_cross_self (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i)

theorem v_dot_cross_t (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i = 0 := by
  show v i ⬝ᵥ crossProduct (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) = 0
  exact dot_cross_self (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i)

theorem dot_self_nonneg3 (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u := by
  rw [vec3_dotProduct]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

theorem cr_dot_self_nonneg (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    0 ≤ cr n v i ⬝ᵥ cr n v i := dot_self_nonneg3 (cr n v i)

theorem nn_sq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i =
      (Real.sqrt (cr n v i ⬝ᵥ cr n v i))⁻¹ * (Real.sqrt (cr n v i ⬝ᵥ cr n v i))⁻¹ *
        (cr n v i ⬝ᵥ cr n v i) := by
  rw [pgNrm_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem nrm_dot_v_zero (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ v i = 0 := by
  rw [pgNrm_eq, smul_dotProduct, smul_eq_mul]
  have huv : cr n v i ⬝ᵥ v i = 0 := by
    show crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ v i = 0
    rw [dotProduct_comm]
    exact dot_self_cross (v i) (v (finRotate (n + 3) i))
  rw [huv, mul_zero]

theorem nrm_dot_v_zero' (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 0 := by
  rw [dotProduct_comm]
  exact nrm_dot_v_zero n v i

theorem tt_eq_nn (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i := by
  have h := cross_dot_cross (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i)
  have hvv : v i ⬝ᵥ v i = 1 := hunit i
  have hnn : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ v i = 0 := nrm_dot_v_zero n v i
  have hnv : v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 0 := nrm_dot_v_zero' n v i
  show crossProduct (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) ⬝ᵥ crossProduct (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) = _
  rw [h, hnn, hnv, hvv, mul_one, mul_zero, sub_zero]

theorem nn_sq_le_one (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ≤ 1 := by
  by_cases hq0 : cr n v i ⬝ᵥ cr n v i = 0
  · have h1 : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 0 := by
      rw [nn_sq, hq0, Real.sqrt_zero, _root_.inv_zero, zero_mul, zero_mul]
    rw [h1]
    exact zero_le_one
  · have hq0le : 0 ≤ cr n v i ⬝ᵥ cr n v i := cr_dot_self_nonneg n v i
    have h1 : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 1 := by
      rw [nn_sq, ← mul_inv, inv_mul_eq_div, Real.mul_self_sqrt hq0le, div_self hq0]
    rw [h1]

theorem tt_le_one (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ≤ 1 := by
  rw [tt_eq_nn n v hunit i]
  exact nn_sq_le_one n v i

/-! ## Part 2: the feet and the two poles -/

theorem dot_smul_add (a b : ℝ) (p q : Fin 3 → ℝ) :
    (a • p + b • q) ⬝ᵥ (a • p + b • q) =
      a * a * (p ⬝ᵥ p) + a * b * (p ⬝ᵥ q) + b * a * (q ⬝ᵥ p) + b * b * (q ⬝ᵥ q) := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem dot_smul_add_cross (a b a' b' : ℝ) (p q : Fin 3 → ℝ) :
    (a • p + b • q) ⬝ᵥ (a' • p + b' • q) =
      a * a' * (p ⬝ᵥ p) + a * b' * (p ⬝ᵥ q) + b * a' * (q ⬝ᵥ p) + b * b' * (q ⬝ᵥ q) := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem pt_two (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (s : ℝ) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2 = Real.cos s * v i 2 + Real.sin s * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i 2 := by
  show (Real.cos s • v i + Real.sin s • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) 2 = _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem pt_dot (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) (s : ℝ) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s = Real.cos s ^ 2 + (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s ^ 2 := by
  have h := dot_smul_add (Real.cos s) (Real.sin s) (v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i)
  have hvt : v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i = 0 := v_dot_cross_t n v i
  have htv : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ v i = 0 := cross_t_dot_zero n v i
  have hvv : v i ⬝ᵥ v i = 1 := hunit i
  show (Real.cos s • v i + Real.sin s • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) ⬝ᵥ
      (Real.cos s • v i + Real.sin s • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) = _
  rw [h, hvv, hvt, htv]
  ring

theorem pt_cross (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) (s s' : ℝ) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' =
      Real.cos s * Real.cos s' + (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s * Real.sin s' := by
  have h := dot_smul_add_cross (Real.cos s) (Real.sin s) (Real.cos s') (Real.sin s') (v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i)
  have hvt : v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i = 0 := v_dot_cross_t n v i
  have htv : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ v i = 0 := cross_t_dot_zero n v i
  have hvv : v i ⬝ᵥ v i = 1 := hunit i
  show (Real.cos s • v i + Real.sin s • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) ⬝ᵥ
      (Real.cos s' • v i + Real.sin s' • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) = _
  rw [h, hvv, hvt, htv]
  ring

theorem pt_two_sq_le (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (s : ℝ) :
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2) ^ 2 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s := by
  rw [vec3_dotProduct]
  nlinarith [sq_nonneg (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 0), sq_nonneg (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 1)]

theorem pt_dot_le_one (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) (s : ℝ) : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ≤ 1 := by
  have hts : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s ^ 2 ≤ Real.sin s ^ 2 := by
    have h1 : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s ^ 2 ≤ (1 : ℝ) * Real.sin s ^ 2 :=
      mul_le_mul_of_nonneg_right (tt_le_one n v hunit i) (sq_nonneg (Real.sin s))
    rw [one_mul] at h1
    exact h1
  rw [pt_dot n v hunit i s]
  have h2 : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
  linarith

theorem pt_two_le_one (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) (s : ℝ) : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2| ≤ 1 := by
  have h1 : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2) ^ 2 ≤ 1 := by
    have h2 := pt_two_sq_le n v i s
    have h3 := pt_dot_le_one n v hunit i s
    linarith
  exact (sq_le_one_iff_abs_le_one (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2)).mp h1

theorem pole_norm (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) (s : ℝ) (h : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2| = 1) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s = 1 := by
  have hsq : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2) ^ 2 = 1 := by
    rw [← sq_abs, h]
    norm_num
  have h2 := pt_two_sq_le n v i s
  have h3 := pt_dot_le_one n v hunit i s
  linarith

theorem pole_two_comp (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) (s : ℝ) (h : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2| = 1) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 0 = 0 ∧ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 1 = 0 := by
  have hn := pole_norm n v hunit i s h
  have hsq : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2) ^ 2 = 1 := by
    rw [← sq_abs, h]
    norm_num
  have hsum : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 0) ^ 2 + (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 1) ^ 2 = 0 := by
    rw [vec3_dotProduct] at hn
    nlinarith
  have e0 : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 0) ^ 2 = 0 := by nlinarith [sq_nonneg (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 1)]
  have e1 : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 1) ^ 2 = 0 := by nlinarith [sq_nonneg (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 0)]
  exact ⟨sq_eq_zero_iff.mp e0, sq_eq_zero_iff.mp e1⟩

theorem pole_cos_sub (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) (s s' : ℝ)
    (h : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2| = 1) (h' : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' 2| = 1)
    (heq : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2 = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' 2) : Real.cos (s - s') = 1 := by
  have hA := pt_cross n v hunit i s s'
  have hB := pt_dot n v hunit i s
  have hC := pt_dot n v hunit i s'
  have hnorm : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s = 1 := pole_norm n v hunit i s h
  have hnorm' : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' = 1 := pole_norm n v hunit i s' h'
  have hcross : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' = 1 := by
    obtain ⟨ha0, ha1⟩ := pole_two_comp n v hunit i s h
    obtain ⟨hb0, hb1⟩ := pole_two_comp n v hunit i s' h'
    have hxy : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2 * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' 2 := by
      rw [vec3_dotProduct, ha0, ha1, hb0, hb1]
      ring
    have hz2 : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' 2) ^ 2 = 1 := by
      rw [← sq_abs, h']
      norm_num
    have hmul : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2 * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' 2 = 1 := by
      rw [heq, ← pow_two]
      exact hz2
    rw [hxy, hmul]
  have hA' : Real.cos s * Real.cos s' + (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s * Real.sin s'
      = 1 := by
    rw [← hA]
    exact hcross
  have hB' : Real.cos s ^ 2 + (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s ^ 2 = 1 := by
    rw [← hB]
    exact hnorm
  have hC' : Real.cos s' ^ 2 + (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s' ^ 2 = 1 := by
    rw [← hC]
    exact hnorm'
  have h1 : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s ^ 2 = 0 := by
    calc (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s ^ 2
        = (Real.cos s ^ 2 + (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s ^ 2) -
            (Real.cos s ^ 2 + Real.sin s ^ 2) := by ring
      _ = (1 : ℝ) - 1 := by rw [hB', Real.cos_sq_add_sin_sq s]
      _ = 0 := by ring
  have h2 : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s' ^ 2 = 0 := by
    calc (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s' ^ 2
        = (Real.cos s' ^ 2 + (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s' ^ 2) -
            (Real.cos s' ^ 2 + Real.sin s' ^ 2) := by ring
      _ = (1 : ℝ) - 1 := by rw [hC', Real.cos_sq_add_sin_sq s']
      _ = 0 := by ring
  have h3 : ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s * Real.sin s') ^ 2 = 0 := by
    have hzz : ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s * Real.sin s') ^ 2 =
        ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s ^ 2) *
          ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s' ^ 2) := by ring
    rw [hzz, h1, h2]
    ring
  have h4 : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s * Real.sin s' = 0 :=
    sq_eq_zero_iff.mp h3
  rw [Real.cos_sub]
  calc Real.cos s * Real.cos s' + Real.sin s * Real.sin s'
      = (Real.cos s * Real.cos s' + (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) * Real.sin s * Real.sin s') -
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s * Real.sin s' := by ring
    _ = (1 : ℝ) - (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i - 1) * Real.sin s * Real.sin s' := by rw [hA']
    _ = (1 : ℝ) - 0 := by rw [h4]
    _ = 1 := by ring

theorem pole_diff_2pi (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) (s s' : ℝ) (h : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2| = 1) (h' : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' 2| = 1)
    (heq : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s 2 = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s' 2) : ∃ j : ℤ, (j : ℝ) * (2 * Real.pi) = s - s' :=
  Real.cos_eq_one_iff (s - s') |>.mp (pole_cos_sub n v hunit i s s' h h' heq)

/-! ## Part 3: the cell count and the vertex radius -/

theorem pgK_nonneg (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : 0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v := by
  have hterm : ∀ i : Fin (n + 3),
      0 ≤ 1 / Real.sin ((Real.pi - Real.arccos (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i)) / 2) := by
    intro i
    set x := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i
    have hx0 : 0 ≤ Real.arccos x := Real.arccos_nonneg x
    have hx1 : Real.arccos x ≤ Real.pi := Real.arccos_le_pi x
    have ht0 : 0 ≤ (Real.pi - Real.arccos x) / 2 := by nlinarith [Real.pi_pos]
    have ht1 : (Real.pi - Real.arccos x) / 2 ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hs : 0 ≤ Real.sin ((Real.pi - Real.arccos x) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht1
    exact one_div_nonneg.mpr hs
  have hsum : 0 ≤ ∑ i : Fin (n + 3),
      1 / Real.sin ((Real.pi - Real.arccos (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i)) / 2) :=
    Finset.sum_nonneg (fun i _ => hterm i)
  show 0 ≤ 2 + ∑ i : Fin (n + 3),
      1 / Real.sin ((Real.pi - Real.arccos (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i)) / 2)
  linarith

theorem count_delta_le (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (i : Fin (n + 3)) : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i : ℝ) * δ ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i := by
  have hk : 0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v := pgK_nonneg n v
  have hR : 0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ := mul_nonneg hk (le_of_lt hδ)
  have hq0 : 0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i := Real.arccos_nonneg _
  set x := (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i - 2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ)) / δ with hx
  have hcount : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i = Nat.floor x := rfl
  by_cases hx0 : 0 ≤ x
  · have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
    have hmul : (Nat.floor x : ℝ) * δ ≤ x * δ := mul_le_mul_of_nonneg_right hfl (le_of_lt hδ)
    have hxe : x * δ = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i - 2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) := by
      rw [hx]
      exact div_mul_cancel₀ _ (ne_of_gt hδ)
    rw [hcount]
    nlinarith
  · have hxn : x < 0 := lt_of_not_ge hx0
    have hfl : Nat.floor x = 0 := Nat.floor_eq_zero.mpr (lt_trans hxn zero_lt_one)
    rw [hcount, hfl]
    push_cast
    nlinarith

/-! ## Part 4: at most one bad shift per sign -/

theorem shift_uniq (δ a b : ℝ) (k₁ k₂ c : ℕ) (j : ℤ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ δ / 4) (hb0 : 0 ≤ b) (hb1 : b ≤ δ / 4)
    (hk₁ : k₁ ≤ c) (hk₂ : k₂ ≤ c)
    (hcle : (c : ℝ) * δ ≤ Real.pi)
    (heq : (a - b) + ((k₁ : ℝ) - k₂) * δ = (j : ℝ) * (2 * Real.pi)) : a = b := by
  have hab : |a - b| ≤ δ / 4 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  have hk : |((k₁ : ℝ) - k₂) * δ| ≤ Real.pi := by
    have h1 : |((k₁ : ℝ) - k₂)| ≤ (c : ℝ) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have : (k₂ : ℝ) ≤ c := by exact_mod_cast hk₂
        linarith
      · have : (k₁ : ℝ) ≤ c := by exact_mod_cast hk₁
        linarith
    rw [abs_mul, abs_of_pos hδ]
    have : |((k₁ : ℝ) - k₂)| * δ ≤ (c : ℝ) * δ := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ)
    linarith
  by_cases hj : j = 0
  · subst hj
    have heq0 : (a - b) + ((k₁ : ℝ) - k₂) * δ = 0 := by
      push_cast at heq
      rw [zero_mul] at heq
      exact heq
    by_contra hc
    have hne : (k₁ : ℝ) - k₂ ≠ 0 := by
      intro hh
      apply hc
      exact sub_eq_zero.mp (by nlinarith [heq0])
    have h1 : (1 : ℝ) ≤ |((k₁ : ℝ) - k₂)| := by
      have hint : ((k₁ : ℤ) - (k₂ : ℤ) : ℤ) ≠ 0 := by
        intro hh
        apply hne
        exact_mod_cast hh
      exact_mod_cast (Int.one_le_abs hint)
    have h2 : (1 : ℝ) * δ ≤ |((k₁ : ℝ) - k₂)| * δ := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ)
    have h0 : a - b = -(((k₁ : ℝ) - k₂) * δ) := by nlinarith [heq0]
    have hkey : |a - b| = |((k₁ : ℝ) - k₂) * δ| := by
      rw [h0, abs_neg]
    have hkey2 : |((k₁ : ℝ) - k₂) * δ| = |((k₁ : ℝ) - k₂)| * δ := by
      rw [abs_mul, abs_of_pos hδ]
    have hle : |((k₁ : ℝ) - k₂)| * δ ≤ δ / 4 := by
      rw [← hkey2, ← hkey]
      exact hab
    nlinarith
  · have hjne : (j : ℝ) ≠ 0 := by
      rw [Int.cast_ne_zero]
      exact hj
    have hje : (1 : ℝ) ≤ |(j : ℝ)| := by
      have h2 := Int.one_le_abs hj
      rw [← Int.cast_abs]
      exact_mod_cast h2
    have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hbig : (2 : ℝ) * Real.pi ≤ |(j : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_nonneg (le_of_lt h2pi)]
      nlinarith [hje, Real.pi_pos]
    have hle2 : |(j : ℝ) * (2 * Real.pi)| ≤ |a - b| + |((k₁ : ℝ) - k₂) * δ| := by
      rw [← heq]
      exact abs_add_le _ _
    have hmid : (2 : ℝ) * Real.pi ≤ δ / 4 + Real.pi := by
      have := le_trans hbig hle2
      nlinarith [hab, hk]
    exfalso
    nlinarith [Real.pi_gt_three, hδ1]

/-! ## Part 5: one good shift per edge -/

theorem edge_good (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (i : Fin (n + 3)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ δ / 4 ∧
      ∀ k ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i,
        |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i - (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i : ℝ) * δ) / 2 + c + (k : ℝ) * δ) 2| < 1 := by
  set q := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i with hq
  set u := (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i - (q : ℝ) * δ) / 2 with hu
  have hqle : (q : ℝ) * δ ≤ Real.pi := by
    have h1 := count_delta_le n v δ hδ i
    have h2 : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i ≤ Real.pi := Real.arccos_le_pi (v i ⬝ᵥ v (finRotate (n + 3) i))
    rw [hq]
    linarith
  have huniq : ∀ (a b ε : ℝ), (ε = 1 ∨ ε = -1) → 0 ≤ a → a ≤ δ / 4 → 0 ≤ b → b ≤ δ / 4 →
      (∃ k ≤ q, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i (u + a + (k : ℝ) * δ) 2 = ε) →
      (∃ k ≤ q, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i (u + b + (k : ℝ) * δ) 2 = ε) → a = b := by
    intro a b ε hε ha0 ha1 hb0 hb1 hka hkb
    obtain ⟨k₁, hk₁, hz₁⟩ := hka
    obtain ⟨k₂, hk₂, hz₂⟩ := hkb
    have hz1' : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i (u + a + (k₁ : ℝ) * δ) 2| = 1 := by
      rw [hz₁]
      rcases hε with h | h <;> rw [h] <;> norm_num
    have hz2' : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i (u + b + (k₂ : ℝ) * δ) 2| = 1 := by
      rw [hz₂]
      rcases hε with h | h <;> rw [h] <;> norm_num
    obtain ⟨j, hj⟩ := pole_diff_2pi n v hunit i _ _ hz1' hz2' (hz₁.trans hz₂.symm)
    have heq : (a - b) + ((k₁ : ℝ) - k₂) * δ = (j : ℝ) * (2 * Real.pi) := by
      rw [hj]
      ring
    exact shift_uniq δ a b k₁ k₂ q j hδ hδ1 ha0 ha1 hb0 hb1 hk₁ hk₂ hqle heq
  have hδp : (0 : ℝ) < δ := hδ
  have hd8 : 0 ≤ δ / 8 := div_nonneg (le_of_lt hδ) (by norm_num)
  have hd4 : 0 ≤ δ / 4 := div_nonneg (le_of_lt hδ) (by norm_num)
  have hd84 : δ / 8 ≤ δ / 4 :=
    div_le_div_of_nonneg_left (le_of_lt hδ) (by norm_num) (by norm_num)
  have hne01 : (0 : ℝ) ≠ δ / 8 := by
    intro h
    have hpos : (0 : ℝ) < δ / 8 := div_pos hδ (by norm_num)
    rw [← h] at hpos
    exact lt_irrefl 0 hpos
  have hne02 : (0 : ℝ) ≠ δ / 4 := by
    intro h
    have hpos : (0 : ℝ) < δ / 4 := div_pos hδ (by norm_num)
    rw [← h] at hpos
    exact lt_irrefl 0 hpos
  have hne12 : δ / 8 ≠ δ / 4 := by
    intro h
    have hz := (div_eq_div_iff (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)).mp h
    ring_nf at hz
    linarith [hδ]
  by_contra hc
  push Not at hc
  -- hc : ∀ c, 0 ≤ c → c ≤ δ / 4 → ∃ k ≤ q, 1 ≤ |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt ...|
  have hb : ∀ c : ℝ, 0 ≤ c → c ≤ δ / 4 →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ k ≤ q, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i (u + c + (k : ℝ) * δ) 2 = ε := by
    intro c hc0 hc1
    obtain ⟨k, hk, hge⟩ := hc c hc0 hc1
    have hle : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i (u + c + (k : ℝ) * δ) 2| ≤ 1 := pt_two_le_one n v hunit i _
    have heq : |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i (u + c + (k : ℝ) * δ) 2| = 1 := le_antisymm hle hge
    rcases (abs_eq (zero_le_one' ℝ)).mp heq with h | h
    · exact ⟨1, Or.inl rfl, k, hk, h⟩
    · exact ⟨-1, Or.inr rfl, k, hk, h⟩
  obtain ⟨ε0, he0, k0, hk0, z0⟩ := hb 0 (le_refl 0) hd4
  obtain ⟨ε1, he1, k1, hk1, z1⟩ := hb (δ / 8) hd8 hd84
  obtain ⟨ε2, he2, k2, hk2, z2⟩ := hb (δ / 4) hd4 (le_refl (δ / 4))
  have hs : ε0 = ε1 ∨ ε0 = ε2 ∨ ε1 = ε2 := by
    rcases he0 with h | h <;> rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2 <;> simp [h, h1, h2]
  rcases hs with e | e | e
  · subst e
    exact hne01 (huniq 0 (δ / 8) ε0 he0 (le_refl 0) hd4 hd8 hd84 ⟨k0, hk0, z0⟩ ⟨k1, hk1, z1⟩)
  · subst e
    exact hne02 (huniq 0 (δ / 4) ε0 he0 (le_refl 0) hd4 hd4 (le_refl (δ / 4)) ⟨k0, hk0, z0⟩ ⟨k2, hk2, z2⟩)
  · subst e
    exact hne12 (huniq (δ / 8) (δ / 4) ε1 he1 hd8 hd84 hd4 (le_refl (δ / 4)) ⟨k1, hk1, z1⟩ ⟨k2, hk2, z2⟩)

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
    let nx : Fin (n + 3) → Fin (n + 3) := finRotate (n + 3)
    let cone : Fin (n + 3) → Set (Fin 3 → ℝ) := fun i => {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v i + t • v (nx i)}
    (∀ i, v i ⬝ᵥ v i = 1) → (∀ i, -1 < v i ⬝ᵥ v (nx i) ∧ v i ⬝ᵥ v (nx i) < 1) →
    (∀ i j, i ≠ j → j ≠ nx i → i ≠ nx j → cone i ∩ cone j = {0}) →
    (∀ i, cone i ∩ cone (nx i) = {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • v (nx i)}) →
    (∀ i, Matrix.det ![q, v i, v (nx i)] ≠ 0) →
    let crosses : (Fin 3 → ℝ) → Fin (n + 3) → Prop := fun x i =>
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) + b • v i + c • v (nx i)
    let Ω : Set (ℝ × ℝ) := {p | Odd (Nat.card {i // crosses (SphereLib.Slepian.toSphere p.1 p.2) i})}
    let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (nx i))
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plPole n v := by
  intro n v q nx cone hunit hdot hcone hadj hdet crosses Ω P
  refine ⟨1, by norm_num, ?_⟩
  intro δ hδ hδ1
  have hex : ∀ i : Fin (n + 3), ∃ c : ℝ, 0 ≤ c ∧ c ≤ δ / 4 ∧
      ∀ k ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i,
        |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i
            ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i -
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
                (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i : ℝ) * δ) / 2 +
            c + (k : ℝ) * δ) 2| < 1 :=
    fun i => edge_good n v hunit δ hδ hδ1 i
  refine ⟨fun i => Classical.choose (hex i), ?_, ?_⟩
  · intro i
    have hs := Classical.choose_spec (hex i)
    exact ⟨hs.1, hs.2.1⟩
  · intro i k hk
    have hs := Classical.choose_spec (hex i)
    exact hs.2.2 k hk


end SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonPoleGeometry
