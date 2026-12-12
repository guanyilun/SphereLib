import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.C2DomainCrossingBound
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_frame of blueprint POLYCELLS2_pl_core -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates

-- POLYCELLS2_pl_core_pc_frame : a cell point p = toSphere θ φ with
-- (θ,φ) ∈ pgCell n v δ R σ i k is cos h • pgPt n v i s + sin h • pgNrm n v i with
-- |s - centre| ≤ δ/2, |h| < δ.  Centre c := pgStart n v δ R σ i + ((k:ℝ)+1/2)·δ,
-- frame coordinates y := (pgFrame n v i c)ᵀ *ᵥ p.  The cell conditions give
-- 0 < y 0, |arctan (y 1 / y 0)| ≤ δ/2, |arcsin (y 2)| < δ.  Since the frame is a
-- rotation (plFrame), p = y 0 • pgPt i c + y 1 • dir + y 2 • pgNrm i and y 0²+y 1²+y 2² = 1.
-- With t := arctan (y 1 / y 0), h := arcsin (y 2): y 0 = cos h cos t, y 1 = cos h sin t,
-- y 2 = sin h, and the angle-addition formulas give the claim with s := c + t.

-- ===== frame norm preservation =====
theorem fc_norm (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c : ℝ)
    (hframe : plFrame n v) (p : Fin 3 → ℝ) (hp : p ⬝ᵥ p = 1) :
    ((pgFrame n v i c).transpose *ᵥ p) ⬝ᵥ ((pgFrame n v i c).transpose *ᵥ p) = 1 := by
  have hF : pgFrame n v i c ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := hframe i c
  have horth : pgFrame n v i c ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hF).1
  have hFF : pgFrame n v i c * (pgFrame n v i c).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp horth
  have h2 : pgFrame n v i c *ᵥ ((pgFrame n v i c).transpose *ᵥ p) = p := by
    rw [Matrix.mulVec_mulVec, hFF, Matrix.one_mulVec]
  have h1 : ((pgFrame n v i c).transpose *ᵥ p) ⬝ᵥ ((pgFrame n v i c).transpose *ᵥ p) = p ⬝ᵥ p := by
    have h := Matrix.dotProduct_mulVec ((pgFrame n v i c).transpose *ᵥ p)
      ((pgFrame n v i c).transpose) p
    rw [Matrix.vecMul_transpose, h2] at h
    exact h
  rw [h1, hp]

-- ===== frame expansion =====
theorem fc_exp (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c : ℝ)
    (hframe : plFrame n v) (p : Fin 3 → ℝ) :
    p = ((pgFrame n v i c).transpose *ᵥ p) 0 • pgPt n v i c +
        ((pgFrame n v i c).transpose *ᵥ p) 1 • (-Real.sin c • v i + Real.cos c • pgTng n v i) +
        ((pgFrame n v i c).transpose *ᵥ p) 2 • pgNrm n v i := by
  have hF : pgFrame n v i c ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := hframe i c
  have horth : pgFrame n v i c ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hF).1
  have hFF : pgFrame n v i c * (pgFrame n v i c).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp horth
  have hpexp : pgFrame n v i c *ᵥ ((pgFrame n v i c).transpose *ᵥ p) = p := by
    rw [Matrix.mulVec_mulVec, hFF, Matrix.one_mulVec]
  funext r
  have hrow : p r = (pgFrame n v i c *ᵥ ((pgFrame n v i c).transpose *ᵥ p)) r := by rw [hpexp]
  rw [hrow, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  have hc0 : pgFrame n v i c r 0 = pgPt n v i c r := rfl
  have hc1 : pgFrame n v i c r 1 = (-Real.sin c • v i + Real.cos c • pgTng n v i) r := rfl
  have hc2 : pgFrame n v i c r 2 = pgNrm n v i r := rfl
  simp only [hc0, hc1, hc2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- ===== scalar trig decomposition of a cell point =====
theorem cell_trig (y0 y1 y2 t h : ℝ) (hy0 : 0 < y0)
    (hsq : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1)
    (ht : Real.arctan (y1 / y0) = t) (hh : Real.arcsin y2 = h) :
    y0 = Real.cos h * Real.cos t ∧ y1 = Real.cos h * Real.sin t ∧ y2 = Real.sin h := by
  have hy2sq : y2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg y0, sq_nonneg y1]
  have hy2 : |y2| ≤ 1 := (sq_le_one_iff_abs_le_one y2).mp hy2sq
  have hnn : (0:ℝ) ≤ y0 ^ 2 + y1 ^ 2 := by positivity
  have hR : 0 < Real.sqrt (y0 ^ 2 + y1 ^ 2) := by
    rw [Real.sqrt_pos]
    nlinarith [sq_pos_of_pos hy0]
  have h1 : (1:ℝ) - y2 ^ 2 = y0 ^ 2 + y1 ^ 2 := by nlinarith [hsq]
  have hy0ne : y0 ≠ 0 := ne_of_gt hy0
  have hcos : Real.cos h = Real.sqrt (y0 ^ 2 + y1 ^ 2) := by
    rw [← hh, Real.cos_arcsin, h1]
  have hkey : (1:ℝ) + (y1 / y0) ^ 2 = (y0 ^ 2 + y1 ^ 2) / y0 ^ 2 := by
    field_simp [hy0ne]
  have hden : Real.sqrt (1 + (y1 / y0) ^ 2) = Real.sqrt (y0 ^ 2 + y1 ^ 2) / y0 := by
    rw [hkey, Real.sqrt_div hnn (y0 ^ 2), Real.sqrt_sq (le_of_lt hy0)]
  have hcos_t : Real.cos t = y0 / Real.sqrt (y0 ^ 2 + y1 ^ 2) := by
    rw [← ht, Real.cos_arctan, hden, one_div_div]
  have hsin_t : Real.sin t = y1 / Real.sqrt (y0 ^ 2 + y1 ^ 2) := by
    rw [← ht, Real.sin_arctan, hden]
    field_simp [hy0ne, ne_of_gt hR]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcos, hcos_t]
    field_simp [ne_of_gt hR]
  · rw [hcos, hsin_t]
    field_simp [ne_of_gt hR]
  · rw [← hh]
    exact (Real.sin_arcsin (neg_le_of_abs_le hy2) (le_of_abs_le hy2)).symm

-- ===== the leaf =====
theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v →
    ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ) (θ φ : ℝ), 0 < δ →
      (θ, φ) ∈ pgCell n v δ R σ i k →
      ∃ s h : ℝ, |s - (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 ∧ |h| < δ ∧
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i := by
  intro n v hpoly hframe δ R σ i k θ φ hδ hmem
  have hmem' : (let y := (pgFrame n v i (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)).transpose *ᵥ
        SphereLib.Slepian.toSphere θ φ
      0 < y 0 ∧ -(δ / 2) ≤ Real.arctan (y 1 / y 0) ∧ Real.arctan (y 1 / y 0) < δ / 2 ∧
        |Real.arcsin (y 2)| < δ) := hmem
  obtain ⟨hy0, hlo, hhi, harc⟩ := hmem'
  generalize hc : pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ = c at hy0 hlo hhi harc
  generalize hy : (pgFrame n v i c).transpose *ᵥ SphereLib.Slepian.toSphere θ φ = y at hy0 hlo hhi harc
  generalize ht : Real.arctan (y 1 / y 0) = t at hlo hhi
  generalize hh : Real.arcsin (y 2) = h at harc
  have hnorm : y ⬝ᵥ y = 1 := by
    rw [← hy]
    exact fc_norm n v i c hframe (SphereLib.Slepian.toSphere θ φ)
      (SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ φ)
  have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have hh' := hnorm
    simp only [dotProduct] at hh'
    rw [Fin.sum_univ_three] at hh'
    nlinarith
  obtain ⟨hy0e, hy1e, hy2e⟩ := cell_trig (y 0) (y 1) (y 2) t h hy0 hsq ht hh
  refine ⟨c + t, h, ?_, harc, ?_⟩
  · rw [add_sub_cancel_left]
    exact abs_le.mpr ⟨hlo, le_of_lt hhi⟩
  · have hexp := fc_exp n v i c hframe (SphereLib.Slepian.toSphere θ φ)
    rw [hy] at hexp
    rw [hexp]
    have hPt : pgPt n v i c = Real.cos c • v i + Real.sin c • pgTng n v i := rfl
    have hPt2 : pgPt n v i (c + t)
        = Real.cos (c + t) • v i + Real.sin (c + t) • pgTng n v i := rfl
    rw [hPt, hPt2]
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy0e, hy1e, hy2e, Real.cos_add, Real.sin_add]
    ring


end SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates
