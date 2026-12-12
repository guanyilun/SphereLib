import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet2_pf_cases2_fc_foot of blueprint POLYCELLS2_pl_feet2_pf_cases2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound

-- POLYCELLS2_pl_feet2_pf_cases2_fc_foot
--
--   ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h t : ℝ),
--     Real.arccos (pgPt n v j t ⬝ᵥ (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j))
--       ≤ |s - t| + |h|
--
-- Geometry (the "foot" case of the crossing analysis): on the great circle of edge j the
-- point e(x) = pgPt n v j x = cos x • v j + sin x • pgTng n v j is a unit vector with
--   e(a) ⬝ᵥ e(b) = cos(a - b),   e(a) ⬝ᵥ pgNrm n v j = 0,
-- because v j, pgTng n v j, pgNrm n v j is an orthonormal frame (pgPoly gives unit v j, the
-- strict turn gives pgNrm unit; pgTng = pgNrm ⨯ v j is unit and ⟂ to both).
-- The vector y = cos h • e(s) + sin h • N is unit, e(t)·y = cos h · cos(t - s), e(s)·y = cos h.
-- The arccos triangle inequality (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle)
-- at the middle point e(s) gives
--   arccos(e(t)·y) ≤ arccos(e(t)·e(s)) + arccos(e(s)·y) = arccos(cos(t-s)) + arccos(cos h)
--                  ≤ |t - s| + |h| = |s - t| + |h|,
-- using arccos(cos u) ≤ |u|.

-- arccos(cos u) ≤ |u| for all real u (equality for |u| ≤ π, and arccos ≤ π beyond).
theorem arccos_cos_le (u : ℝ) : Real.arccos (Real.cos u) ≤ |u| := by
  by_cases h : |u| ≤ Real.pi
  · have hc : Real.cos u = Real.cos |u| := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_nonpos hu, Real.cos_neg]
    rw [hc, Real.arccos_cos (abs_nonneg u) h]
  · exact (Real.arccos_le_pi (Real.cos u)).trans (le_of_lt (not_le.mp h))

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h t : ℝ),
      Real.arccos (pgPt n v j t ⬝ᵥ (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j)) ≤
        |s - t| + |h| := by
  intro n v hpoly j s h t
  obtain ⟨_, huni, _, hturn, _⟩ := hpoly
  -- the edge normal is a unit vector: strict turn ⇒ v j ⨯ v (j+1) ≠ 0
  have hne : crossProduct (v j) (v (finRotate (n + 3) j)) ≠ 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v j hturn
  have hNN : pgNrm n v j ⬝ᵥ pgNrm n v j = 1 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_self n v j hne
  have hTT : pgTng n v j ⬝ᵥ pgTng n v j = 1 := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.tt_eq_nn n v huni j, hNN]
  -- the tangent (a meridian direction at v j) is ⟂ to the normal
  have hTN : pgTng n v j ⬝ᵥ pgNrm n v j = 0 := by
    show crossProduct (pgNrm n v j) (v j) ⬝ᵥ pgNrm n v j = 0
    rw [dotProduct_comm]
    exact dot_self_cross (pgNrm n v j) (v j)
  -- every edge point pairs to zero with the normal
  have hPN : ∀ a : ℝ, pgPt n v j a ⬝ᵥ pgNrm n v j = 0 := by
    intro a
    have hNV : v j ⬝ᵥ pgNrm n v j = 0 :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.nrm_dot_v_zero' n v j
    show (Real.cos a • v j + Real.sin a • pgTng n v j) ⬝ᵥ pgNrm n v j = 0
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hNV, hTN, smul_zero, smul_zero,
        add_zero]
  -- edge points are unit, and e(a)·e(b) = cos(a - b)
  have hPunit : ∀ a : ℝ, pgPt n v j a ⬝ᵥ pgPt n v j a = 1 := by
    intro a
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.pt_dot n v huni j a, hTT, one_mul,
        add_comm]
    exact Real.sin_sq_add_cos_sq a
  have hPP : ∀ a b : ℝ, pgPt n v j a ⬝ᵥ pgPt n v j b = Real.cos (a - b) := by
    intro a b
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.pt_cross n v huni j a b, hTT, one_mul]
    exact (Real.cos_sub a b).symm
  -- y = cos h • e(s) + sin h • N is a unit vector
  have hy : (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) ⬝ᵥ
      (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) = 1 := by
    have hPNs : pgPt n v j s ⬝ᵥ pgNrm n v j = 0 := hPN s
    have hNP : pgNrm n v j ⬝ᵥ pgPt n v j s = 0 := by rw [dotProduct_comm, hPNs]
    have h1 : pgPt n v j s ⬝ᵥ pgPt n v j s = 1 := hPunit s
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul]
    rw [h1, hPNs, hNP, hNN]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
    nlinarith [Real.sin_sq_add_cos_sq h]
  -- e(s) pairs with y to cos h
  have hzy : pgPt n v j s ⬝ᵥ (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) = Real.cos h := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hPunit s, hPN s, smul_eq_mul,
        smul_eq_mul, mul_one, mul_zero, add_zero]
  -- arccos triangle inequality through the middle point e(s)
  have tri := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle
      (pgPt n v j t) (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) (pgPt n v j s)
      (hPunit t) hy (hPunit s)
  rw [hPP t s, hzy] at tri
  calc Real.arccos (pgPt n v j t ⬝ᵥ (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j))
      ≤ Real.arccos (Real.cos (t - s)) + Real.arccos (Real.cos h) := tri
    _ ≤ |t - s| + |h| := add_le_add (arccos_cos_le (t - s)) (arccos_cos_le h)
    _ = |s - t| + |h| := by rw [abs_sub_comm]


end SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound
