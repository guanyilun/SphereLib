import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet2_pf_cases2_fc_cell of blueprint POLYCELLS2_pl_feet2_pf_cases2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates

-- POLYCELLS2_pl_feet2_pf_cases2_fc_cell
--
-- Characterization of `pgCell` for points written in the frame parametrization
-- x = cos h • pgPt n v j s + sin h • pgNrm n v j with |h| < 1 and |s - C| < 1,
-- C := pgStart n v δ R σ j + ((k:ℝ) + 1/2) * δ the arclength of the cell centre.
--
-- With V := v j, T := pgTng n v j, N := pgNrm n v j the triple (V, T, N) is
-- orthonormal (pgPoly gives V·V = 1; the strict turn gives N·N = 1;
-- T = N ⨯ V is unit and orthogonal to both).  The point e(x) = pgPt n v j x
-- = cos x • V + sin x • T then satisfies e(a)·e(b) = cos(a - b),
-- e(a)·(d c) = sin(a - c) with d c := -sin c • V + cos c • T, e(a)·N = 0,
-- d c·N = 0.  Hence x has frame coordinates (cos h cos(s - C), cos h sin(s - C),
-- sin h), and the cell box 0 < y 0, -(δ/2) ≤ arctan(y 1 / y 0) < δ/2,
-- |arcsin(y 2)| < δ becomes exactly -(δ/2) ≤ s - C < δ/2 and |h| < δ, because
-- arctan(tan(s - C)) = s - C and arcsin(sin h) = h on (-1, 1) ⊂ (-π/2, π/2),
-- and y 0 = cos h cos(s - C) > 0 is automatic.

-- ===== 1. frame coordinates: column i of pgFrame dotted with x =====
theorem fcs_frame_coords (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (j : Fin (n + 3)) (c : ℝ)
    (x : Fin 3 → ℝ) :
    ((pgFrame n v j c).transpose *ᵥ x) 0 = pgPt n v j c ⬝ᵥ x ∧
      ((pgFrame n v j c).transpose *ᵥ x) 1 = (-Real.sin c • v j + Real.cos c • pgTng n v j) ⬝ᵥ x ∧
      ((pgFrame n v j c).transpose *ᵥ x) 2 = pgNrm n v j ⬝ᵥ x := by
  have h0 : ∀ r : Fin 3, pgFrame n v j c r 0 = pgPt n v j c r := fun _ => rfl
  have h1 : ∀ r : Fin 3, pgFrame n v j c r 1 = (-Real.sin c • v j + Real.cos c • pgTng n v j) r := fun _ => rfl
  have h2 : ∀ r : Fin 3, pgFrame n v j c r 2 = pgNrm n v j r := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]
    simp only [h0]
    show (∑ r : Fin 3, pgPt n v j c r * x r) = pgPt n v j c ⬝ᵥ x
    rfl
  · simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]
    simp only [h1]
    show (∑ r : Fin 3, (-Real.sin c • v j + Real.cos c • pgTng n v j) r * x r)
        = (-Real.sin c • v j + Real.cos c • pgTng n v j) ⬝ᵥ x
    rfl
  · simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]
    simp only [h2]
    show (∑ r : Fin 3, pgNrm n v j r * x r) = pgNrm n v j ⬝ᵥ x
    rfl

-- ===== 2. dot products of the edge frame =====
theorem fcs_frame_dots (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ i : Fin (n + 3), 0 < Matrix.det ![v i, v (finRotate (n + 3) i),
      v (finRotate (n + 3) (finRotate (n + 3) i))])
    (j : Fin (n + 3)) (a b c : ℝ) :
    pgPt n v j a ⬝ᵥ pgPt n v j b = Real.cos (a - b) ∧
      pgPt n v j a ⬝ᵥ (-Real.sin c • v j + Real.cos c • pgTng n v j) = Real.sin (a - c) ∧
      pgPt n v j a ⬝ᵥ pgNrm n v j = 0 ∧
      (-Real.sin c • v j + Real.cos c • pgTng n v j) ⬝ᵥ pgNrm n v j = 0 ∧
      pgNrm n v j ⬝ᵥ pgNrm n v j = 1 := by
  have hne : crossProduct (v j) (v (finRotate (n + 3) j)) ≠ 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v j hturn
  have hNN : pgNrm n v j ⬝ᵥ pgNrm n v j = 1 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_self n v j hne
  have hTT : pgTng n v j ⬝ᵥ pgTng n v j = 1 := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.tt_eq_nn n v hunit j, hNN]
  have hVT : v j ⬝ᵥ pgTng n v j = 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.v_dot_cross_t n v j
  have hTV : pgTng n v j ⬝ᵥ v j = 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.cross_t_dot_zero n v j
  have hVN : v j ⬝ᵥ pgNrm n v j = 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.nrm_dot_v_zero' n v j
  have hTN : pgTng n v j ⬝ᵥ pgNrm n v j = 0 := by
    show crossProduct (pgNrm n v j) (v j) ⬝ᵥ pgNrm n v j = 0
    rw [dotProduct_comm]
    exact dot_self_cross (pgNrm n v j) (v j)
  have hVV : v j ⬝ᵥ v j = 1 := hunit j
  have hPP : pgPt n v j a ⬝ᵥ pgPt n v j b = Real.cos (a - b) := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.pt_cross n v hunit j a b, hTT, one_mul]
    exact (Real.cos_sub a b).symm
  have hPD : pgPt n v j a ⬝ᵥ (-Real.sin c • v j + Real.cos c • pgTng n v j) = Real.sin (a - c) := by
    have key := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.dot_smul_add_cross
      (Real.cos a) (Real.sin a) (-Real.sin c) (Real.cos c) (v j) (pgTng n v j)
    show (Real.cos a • v j + Real.sin a • pgTng n v j) ⬝ᵥ
        (-Real.sin c • v j + Real.cos c • pgTng n v j) = _
    rw [key, hVV, hVT, hTV, hTT, Real.sin_sub a c]
    ring
  have hPN : pgPt n v j a ⬝ᵥ pgNrm n v j = 0 := by
    show (Real.cos a • v j + Real.sin a • pgTng n v j) ⬝ᵥ pgNrm n v j = 0
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hVN, hTN, smul_zero, smul_zero,
      add_zero]
  have hDN : (-Real.sin c • v j + Real.cos c • pgTng n v j) ⬝ᵥ pgNrm n v j = 0 := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hVN, hTN, smul_zero, smul_zero,
      add_zero]
  exact ⟨hPP, hPD, hPN, hDN, hNN⟩

-- ===== 3. frame coordinates of cos h • pgPt j s + sin h • pgNrm j =====
theorem fcs_y (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ i : Fin (n + 3), 0 < Matrix.det ![v i, v (finRotate (n + 3) i),
      v (finRotate (n + 3) (finRotate (n + 3) i))])
    (j : Fin (n + 3)) (C s h θ φ : ℝ)
    (hxy : SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) :
    ((pgFrame n v j C).transpose *ᵥ SphereLib.Slepian.toSphere θ φ) 0 = Real.cos h * Real.cos (s - C) ∧
      ((pgFrame n v j C).transpose *ᵥ SphereLib.Slepian.toSphere θ φ) 1 = Real.cos h * Real.sin (s - C) ∧
      ((pgFrame n v j C).transpose *ᵥ SphereLib.Slepian.toSphere θ φ) 2 = Real.sin h := by
  obtain ⟨hPP, hPD, hPN, hDN, hNN⟩ := fcs_frame_dots n v hunit hturn j s C C
  obtain ⟨_, _, hPC, _, _⟩ := fcs_frame_dots n v hunit hturn j C C C
  have hc := fcs_frame_coords n v j C
    (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j)
  obtain ⟨c0, c1, c2⟩ := hc
  rw [hxy]
  refine ⟨?_, ?_, ?_⟩
  · rw [c0, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have e1 : pgPt n v j C ⬝ᵥ pgPt n v j s = Real.cos (s - C) := by
      rw [dotProduct_comm, hPP]
    rw [e1, hPC, mul_zero, add_zero]
  · rw [c1, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have e1 : (-Real.sin C • v j + Real.cos C • pgTng n v j) ⬝ᵥ pgPt n v j s = Real.sin (s - C) := by
      rw [dotProduct_comm, hPD]
    rw [e1, hDN, mul_zero, add_zero]
  · rw [c2, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have e1 : pgNrm n v j ⬝ᵥ pgPt n v j s = 0 := by
      rw [dotProduct_comm, hPN]
    rw [e1, hNN, mul_zero, zero_add, mul_one]

-- ===== 4. scalar trig: the box conditions for the coordinates =====
theorem fcs_trig (δ C s h : ℝ) (hh : |h| < 1) (hs : |s - C| < 1) :
    (0 < Real.cos h * Real.cos (s - C) ∧
      -(δ / 2) ≤ Real.arctan ((Real.cos h * Real.sin (s - C)) / (Real.cos h * Real.cos (s - C))) ∧
      Real.arctan ((Real.cos h * Real.sin (s - C)) / (Real.cos h * Real.cos (s - C))) < δ / 2 ∧
      |Real.arcsin (Real.sin h)| < δ) ↔
    (-(δ / 2) ≤ s - C ∧ s - C < δ / 2 ∧ |h| < δ) := by
  have hpi : (1:ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hhh : |h| < Real.pi / 2 := lt_trans hh hpi
  have hss : |s - C| < Real.pi / 2 := lt_trans hs hpi
  have hcos : 0 < Real.cos h :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hhh).1, (abs_lt.mp hhh).2⟩
  have hcosu : 0 < Real.cos (s - C) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hss).1, (abs_lt.mp hss).2⟩
  have hcosne : Real.cos h ≠ 0 := ne_of_gt hcos
  have hq : (Real.cos h * Real.sin (s - C)) / (Real.cos h * Real.cos (s - C))
      = Real.sin (s - C) / Real.cos (s - C) := by
    rw [mul_div_mul_left _ _ hcosne]
  have harc : Real.arctan ((Real.cos h * Real.sin (s - C)) / (Real.cos h * Real.cos (s - C)))
      = s - C := by
    rw [hq, ← Real.tan_eq_sin_div_cos (s - C)]
    exact Real.arctan_tan (abs_lt.mp hss).1 (abs_lt.mp hss).2
  have harc2 : |Real.arcsin (Real.sin h)| = |h| :=
    congrArg abs (Real.arcsin_sin (abs_lt.mp hhh).1.le (abs_lt.mp hhh).2.le)
  constructor
  · intro H
    obtain ⟨H0, H1, H2, H3⟩ := H
    rw [harc] at H1 H2
    rw [harc2] at H3
    exact ⟨H1, H2, H3⟩
  · intro H
    obtain ⟨H1, H2, H3⟩ := H
    rw [harc, harc2]
    exact ⟨mul_pos hcos hcosu, H1, H2, H3⟩


-- ===== 5. the leaf =====
theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (j : Fin (n + 3)) (k : ℕ) (s h θ φ : ℝ),
        0 < δ → δ < 1 → |h| < 1 →
        |s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)| < 1 →
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j →
        ((θ, φ) ∈ pgCell n v δ R σ j k ↔
          (-(δ / 2) ≤ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) ∧
            s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2 ∧ |h| < δ)) := by
  intro n v hpoly δ R σ j k s h θ φ _hδ _hδ1 hh hs hxy
  obtain ⟨_, huni, _, hturn, _⟩ := hpoly
  have hy := fcs_y n v huni hturn j (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) s h θ φ hxy
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have htrig := fcs_trig δ (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) s h hh hs
  have hbridge : ((θ, φ) ∈ pgCell n v δ R σ j k) ↔
      (0 < ((pgFrame n v j (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)).transpose *ᵥ
          SphereLib.Slepian.toSphere θ φ) 0 ∧
        -(δ / 2) ≤ Real.arctan (((pgFrame n v j (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)).transpose *ᵥ
            SphereLib.Slepian.toSphere θ φ) 1 /
          ((pgFrame n v j (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)).transpose *ᵥ
            SphereLib.Slepian.toSphere θ φ) 0) ∧
        Real.arctan (((pgFrame n v j (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)).transpose *ᵥ
            SphereLib.Slepian.toSphere θ φ) 1 /
          ((pgFrame n v j (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)).transpose *ᵥ
            SphereLib.Slepian.toSphere θ φ) 0) < δ / 2 ∧
        |Real.arcsin (((pgFrame n v j (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)).transpose *ᵥ
          SphereLib.Slepian.toSphere θ φ) 2)| < δ) := Iff.rfl
  rw [hy0, hy1, hy2] at hbridge
  exact hbridge.trans htrig



end SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates
