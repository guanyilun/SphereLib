import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
import SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness
import SphereLib.Internal.Region.PolygonVertexCellCondition.BoundaryCrossingFootpoint
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
import SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs

/-! leaf PGCELLS_whole_pn_layout_pn_feet_pf_rest of blueprint PGCELLS_whole_pn_layout_pn_feet -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointCoordinates

abbrev V3 := Fin 3 → ℝ
abbrev Ix (n : ℕ) := Fin (n + 3)

noncomputable abbrev pgn (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v
noncomputable abbrev pgt (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v
noncomputable abbrev pgl (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v
noncomputable abbrev pgp (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v
noncomputable abbrev pgk (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v
noncomputable abbrev pgct (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v
noncomputable abbrev pgs (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgStart n v
noncomputable abbrev pgcel (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v
noncomputable abbrev pgex (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v
noncomputable abbrev pgfr (n : ℕ) (v : Ix n → V3) := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v
noncomputable abbrev tosph := SphereLib.Slepian.toSphere
noncomputable abbrev sdst := SphereLib.Slepian.sphereDist

theorem my_tng_self (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Fin (n + 3)) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v j ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v j = 1 :=
  (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he j).2.2.1

theorem my_nrm_self (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Fin (n + 3)) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j = 1 :=
  (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he j).1

theorem my_pt_cross (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Fin (n + 3)) (s s' : ℝ) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s' = Real.cos (s - s') := by
  have h := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.pt_cross n v hu j s s'
  rw [my_tng_self n v hu he j] at h
  have hcos : Real.cos s * Real.cos s' + Real.sin s * Real.sin s' = Real.cos (s - s') := by
    rw [← Real.cos_sub]
  linarith

theorem my_foot (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Fin (n + 3)) (s h t : ℝ) :
    Real.arccos (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j t ⬝ᵥ
      (Real.cos h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s +
        Real.sin h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j)) ≤ |s - t| + |h| := by
  have hnn : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j = 1 := my_nrm_self n v hu he j
  have hpn : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j t ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j = 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.pt_dot_nrm n v j t
  have hnp : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s = 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.nrm_dot_pt n v j s
  have hdot : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j t) ⬝ᵥ
      (Real.cos h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s +
        Real.sin h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j)
      = Real.cos h * Real.cos (s - t) := by
    have := SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.dot_add_smul4
      (1 : ℝ) 0 (Real.cos h) (Real.sin h)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j t)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j)
    simp only [one_smul, zero_smul, zero_add, add_zero, mul_one, mul_zero, zero_mul] at this
    rw [this, my_pt_cross n v hu he j t s, hpn]
    have hct : Real.cos (t - s) = Real.cos (s - t) := by
      rw [show (t - s) = -(s - t) by ring, Real.cos_neg]
    rw [hct]
    ring
  have hfin : Real.arccos (Real.cos (|s - t| + |h|)) ≤ |s - t| + |h| :=
    le_trans (SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound.arccos_cos_le
      (|s - t| + |h|))
      (le_of_eq (abs_of_nonneg (add_nonneg (abs_nonneg (s - t)) (abs_nonneg h))))
  by_cases hπ : |s - t| + |h| ≤ Real.pi
  · have hhπ : |h| ≤ Real.pi := le_trans (le_add_of_nonneg_left (abs_nonneg (s - t))) hπ
    have hsπ : |s - t| ≤ Real.pi := le_trans (le_add_of_nonneg_right (abs_nonneg h)) hπ
    have hkey : Real.cos (|s - t| + |h|) ≤ Real.cos h * Real.cos (s - t) := by
      have hca : Real.cos (|s - t| + |h|) =
          Real.cos |h| * Real.cos |s - t| - Real.sin |h| * Real.sin |s - t| := by
        rw [add_comm (|s - t|) |h|]
        exact Real.cos_add |h| |s - t|
      have hcp : Real.cos |h| * Real.cos |s - t| = Real.cos h * Real.cos (s - t) := by
        rw [Real.cos_abs, Real.cos_abs]
      have hsn : 0 ≤ Real.sin |h| * Real.sin |s - t| :=
        mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg h) hhπ)
          (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg (s - t)) hsπ)
      nlinarith [hca, hcp, hsn]
    have harc : Real.arccos (Real.cos h * Real.cos (s - t))
        ≤ Real.arccos (Real.cos (|s - t| + |h|)) := Real.arccos_le_arccos hkey
    rw [hdot]
    exact le_trans harc hfin
  · push_neg at hπ
    have hle : Real.pi ≤ |s - t| + |h| := le_of_lt hπ
    rw [hdot]
    exact le_trans (Real.arccos_le_pi _) hle


theorem my_lon (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Fin (n + 3)) (s h s' h' : ℝ) : |s - s'| ≤ 1 → |h| ≤ 1 / 4 → |h'| ≤ 1 / 4 →
    |s - s'| ≤ 11 / 10 * Real.arccos
      ((Real.cos h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s +
          Real.sin h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j) ⬝ᵥ
        (Real.cos h' • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s' +
          Real.sin h' • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j)) := by
  intro hss hh hh'
  have hnn : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j = 1 := my_nrm_self n v hu he j
  have htt : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v j ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v j = 1 := my_tng_self n v hu he j
  have hpq : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s' = Real.cos (s - s') :=
    my_pt_cross n v hu he j s s'
  set X : ℝ := ((Real.cos h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s +
      Real.sin h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j) ⬝ᵥ
      (Real.cos h' • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v j s' +
        Real.sin h' • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j)) with hXdf
  have hX : X = Real.cos h * Real.cos h' * Real.cos (s - s') + Real.sin h * Real.sin h' := by
    rw [hXdf, SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.dot_add_smul4,
      hpq, SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.pt_dot_nrm n v j s,
      SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.nrm_dot_pt n v j s', hnn]
    ring
  have hcs : Real.sin h * Real.sin h' = Real.cos (h - h') - Real.cos h * Real.cos h' := by
    have := Real.cos_sub h h'
    linarith
  have hcs1 : Real.sin h * Real.sin h' = Real.cos h * Real.cos h' - Real.cos (h + h') := by
    have := Real.cos_add h h'
    linarith
  have hX2 : 1 - X = Real.cos h * Real.cos h' * (1 - Real.cos (s - s')) + (1 - Real.cos (h - h')) := by
    rw [hX, show Real.sin h * Real.sin h' = Real.cos (h - h') - Real.cos h * Real.cos h' from hcs]
    ring
  have hX1 : X = Real.cos h * Real.cos h' * (1 + Real.cos (s - s')) - Real.cos (h + h') := by
    rw [hX, show Real.sin h * Real.sin h' = Real.cos h * Real.cos h' - Real.cos (h + h') from hcs1]
    ring
  have hhh : h ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq.mpr (by
    rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)])
  have hhh' : h' ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq.mpr (by
    rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)])
  have hcos : (31 / 32 : ℝ) ≤ Real.cos h := by
    have h1 : (1 : ℝ) - h ^ 2 / 2 ≤ Real.cos h := Real.one_sub_sq_div_two_le_cos
    have h2 : (31 / 32 : ℝ) ≤ 1 - h ^ 2 / 2 := by nlinarith
    linarith
  have hcos' : (31 / 32 : ℝ) ≤ Real.cos h' := by
    have h1 : (1 : ℝ) - h' ^ 2 / 2 ≤ Real.cos h' := Real.one_sub_sq_div_two_le_cos
    have h2 : (31 / 32 : ℝ) ≤ 1 - h' ^ 2 / 2 := by nlinarith
    linarith
  have hcpos : (0 : ℝ) ≤ Real.cos h := by have := hcos; norm_num at this; linarith
  have hcpos' : (0 : ℝ) ≤ Real.cos h' := by have := hcos'; norm_num at this; linarith
  have hprod : (961 / 1024 : ℝ) ≤ Real.cos h * Real.cos h' := by
    have h1 : (31 / 32 : ℝ) * (31 / 32) ≤ Real.cos h * Real.cos h' :=
      mul_le_mul hcos hcos' (by norm_num) hcpos
    norm_num at h1
    exact h1
  have hlower : (508369 / 1179648 : ℝ) * (s - s') ^ 2 ≤ 1 - X :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.key_bound X
      (Real.cos h * Real.cos h') (1 - Real.cos (s - s')) (1 - Real.cos (h - h'))
      (s - s') hX2 hprod
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.one_sub_cos_lower
        (s - s') hss)
      (sub_nonneg.mpr (Real.cos_le_one (h - h')))
  have hAB : 0 ≤ Real.cos h * Real.cos h' * (1 - Real.cos (s - s')) + (1 - Real.cos (h - h')) :=
    add_nonneg (mul_nonneg (mul_nonneg hcpos hcpos') (sub_nonneg.mpr (Real.cos_le_one (s - s'))))
      (sub_nonneg.mpr (Real.cos_le_one (h - h')))
  have hXle1 : X ≤ 1 := by linarith [hX2, hAB]
  have hC : 0 ≤ Real.cos h * Real.cos h' * (1 + Real.cos (s - s')) :=
    mul_nonneg (mul_nonneg hcpos hcpos')
      (by have := Real.neg_one_le_cos (s - s'); linarith)
  have hD : Real.cos (h + h') ≤ 1 := Real.cos_le_one (h + h')
  have hXge1 : -1 ≤ X := by linarith [hX1, hC, hD]
  have hδ : (0:ℝ) ≤ Real.arccos X := Real.arccos_nonneg X
  have hcosδ : Real.cos (Real.arccos X) = X := Real.cos_arccos hXge1 hXle1
  have hupper : 1 - X ≤ (Real.arccos X) ^ 2 / 2 := by
    have h := SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.one_sub_cos_upper
      (Real.arccos X) hδ
    rw [hcosδ] at h
    exact h
  have hkey : (508369 / 589824 : ℝ) * (s - s') ^ 2 ≤ (Real.arccos X) ^ 2 := by nlinarith
  have hs : (s - s') ^ 2 ≤ (121 / 100 : ℝ) * (Real.arccos X) ^ 2 := by nlinarith
  have hfin : (0:ℝ) ≤ 11 / 10 * Real.arccos X := mul_nonneg (by norm_num) hδ
  rw [← abs_of_nonneg hfin]
  rw [← sq_le_sq]
  have he : ((11 / 10 : ℝ) * Real.arccos X) ^ 2 = (121 / 100) * Real.arccos X ^ 2 := by ring
  rw [he]
  exact hs


theorem u_sph_norm (θ φ : ℝ) : tosph θ φ ⬝ᵥ tosph θ φ = 1 :=
  SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ φ

theorem u_tri (x y z : V3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1) :
    Real.arccos (x ⬝ᵥ y) ≤ Real.arccos (x ⬝ᵥ z) + Real.arccos (z ⬝ᵥ y) :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle x y z hx hy hz

theorem u_dot_comm (x y : V3) : x ⬝ᵥ y = y ⬝ᵥ x :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm x y

theorem u_abs_dot (x y : V3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) : |x ⬝ᵥ y| ≤ 1 :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_abs_le_one x y hx hy

theorem u_dadd (x y w : V3) : (x + y) ⬝ᵥ w = x ⬝ᵥ w + y ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply]; ring

theorem u_daddr (x y w : V3) : x ⬝ᵥ (y + w) = x ⬝ᵥ y + x ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply]; ring

theorem u_dsub (x y w : V3) : (x - y) ⬝ᵥ w = x ⬝ᵥ w - y ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring

theorem u_dsmul (a : ℝ) (x w : V3) : (a • x) ⬝ᵥ w = a * (x ⬝ᵥ w) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring

theorem u_dsmulr (a : ℝ) (x w : V3) : x ⬝ᵥ (a • w) = a * (x ⬝ᵥ w) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring

theorem u_dot_chord (x y w : V3) (d : ℝ) (hd : 0 ≤ d) (hw : w ⬝ᵥ w = 1)
    (hch : Real.sqrt ((x - y) ⬝ᵥ (x - y)) ≤ d) : |(x - y) ⬝ᵥ w| ≤ d :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.dot_chord_le x y w d hd hw hch

theorem u_pt_nrm (n : ℕ) (v : Ix n → V3) (j : Ix n) (s : ℝ) :
    pgp n v j s ⬝ᵥ pgn n v j = 0 :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.pt_dot_nrm n v j s

theorem u_nrm_pt (n : ℕ) (v : Ix n → V3) (j : Ix n) (s : ℝ) :
    pgn n v j ⬝ᵥ pgp n v j s = 0 :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.nrm_dot_pt n v j s

theorem u_pt_eq (n : ℕ) (v : Ix n → V3) (j : Ix n) (s : ℝ) :
    pgp n v j s = Real.cos s • v j + Real.sin s • pgt n v j := rfl

theorem u_fd (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1) (j : Ix n) :
    pgn n v j ⬝ᵥ pgn n v j = 1 ∧ pgn n v j ⬝ᵥ v j = 0 ∧ pgt n v j ⬝ᵥ pgt n v j = 1 ∧
      pgt n v j ⬝ᵥ v j = 0 ∧ pgt n v j ⬝ᵥ pgn n v j = 0 :=
  SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he j

theorem u_v_tng (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1) (j : Ix n) :
    v j ⬝ᵥ pgt n v j = 0 ∧ v j ⬝ᵥ pgn n v j = 0 := by
  have h := u_fd n v hu he j
  exact ⟨by rw [u_dot_comm]; exact h.2.2.2.1, by rw [u_dot_comm]; exact h.2.1⟩

theorem u_v_pt (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (s : ℝ) : v j ⬝ᵥ pgp n v j s = Real.cos s := by
  have hvt := u_v_tng n v hu he j
  rw [u_pt_eq, u_daddr, u_dsmulr, u_dsmulr, hu j, hvt.1]
  ring

theorem u_tng_pt (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (s : ℝ) : pgt n v j ⬝ᵥ pgp n v j s = Real.sin s := by
  have h := u_fd n v hu he j
  rw [u_pt_eq, u_daddr, u_dsmulr, u_dsmulr, h.2.2.2.1, h.2.2.1]
  ring

theorem u_dec_dot (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (s h t : ℝ) :
    pgp n v j t ⬝ᵥ (Real.cos h • pgp n v j s + Real.sin h • pgn n v j)
      = Real.cos h * Real.cos (s - t) := by
  rw [u_daddr, u_dsmulr, u_dsmulr, my_pt_cross n v hu he j t s, u_pt_nrm n v j t,
    show (t - s) = -(s - t) by ring, Real.cos_neg]
  ring

theorem u_dec_nrm (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (s h : ℝ) :
    pgn n v j ⬝ᵥ (Real.cos h • pgp n v j s + Real.sin h • pgn n v j) = Real.sin h := by
  rw [u_daddr, u_dsmulr, u_dsmulr, u_nrm_pt n v j s, my_nrm_self n v hu he j]
  ring

theorem u_dir_pt (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (c s : ℝ) :
    (-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ pgp n v j s = Real.sin (s - c) := by
  rw [u_dadd, u_dsmul, u_dsmul, u_v_pt n v hu he j s, u_tng_pt n v hu he j s, Real.sin_sub]
  ring

theorem u_dir_nrm (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (c : ℝ) :
    (-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ pgn n v j = 0 := by
  have h := u_fd n v hu he j
  rw [u_dadd, u_dsmul, u_dsmul, (u_v_tng n v hu he j).2, h.2.2.2.2]
  ring

theorem u_dec_dir (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (c s h : ℝ) :
    (-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ
        (Real.cos h • pgp n v j s + Real.sin h • pgn n v j)
      = Real.cos h * Real.sin (s - c) := by
  rw [u_daddr, u_dsmulr, u_dsmulr, u_dir_pt n v hu he j c s, u_dir_nrm n v hu he j c]
  ring

theorem u_h_min (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (s h t : ℝ) (hc : 0 ≤ Real.cos h) (hh : |h| ≤ Real.pi) :
    |h| ≤ Real.arccos (pgp n v j t ⬝ᵥ (Real.cos h • pgp n v j s + Real.sin h • pgn n v j)) := by
  have hd := u_dec_dot n v hu he j s h t
  have hle : pgp n v j t ⬝ᵥ (Real.cos h • pgp n v j s + Real.sin h • pgn n v j) ≤ Real.cos h := by
    rw [hd]
    have := Real.cos_le_one (s - t)
    nlinarith
  have harc : Real.arccos (Real.cos h) ≤
      Real.arccos (pgp n v j t ⬝ᵥ (Real.cos h • pgp n v j s + Real.sin h • pgn n v j)) :=
    Real.arccos_le_arccos hle
  have heq : Real.arccos (Real.cos h) = |h| := by
    rw [← Real.cos_abs]
    exact Real.arccos_cos (abs_nonneg h) hh
  rw [← heq]
  exact harc

theorem u_col0 (n : ℕ) (v : Ix n → V3) (j : Ix n) (c : ℝ) :
    (pgfr n v j c).transpose 0 = pgp n v j c := by
  funext r
  simp only [Matrix.transpose_apply,
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame, Matrix.of_apply]
  rfl

theorem u_col1 (n : ℕ) (v : Ix n → V3) (j : Ix n) (c : ℝ) :
    (pgfr n v j c).transpose 1 = -Real.sin c • v j + Real.cos c • pgt n v j := by
  funext r
  simp only [Matrix.transpose_apply,
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame, Matrix.of_apply]
  rfl

theorem u_col2 (n : ℕ) (v : Ix n → V3) (j : Ix n) (c : ℝ) :
    (pgfr n v j c).transpose 2 = pgn n v j := by
  funext r
  simp only [Matrix.transpose_apply,
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame, Matrix.of_apply]
  rfl


theorem u_mulvec (M : Matrix (Fin 3) (Fin 3) ℝ) (w : V3) (i : Fin 3) :
    (M *ᵥ w) i = M i ⬝ᵥ w := rfl

theorem u_arctan_tan (u : ℝ) (hu : |u| < Real.pi / 2) : Real.arctan (Real.tan u) = u :=
  Real.arctan_tan (by linarith [abs_lt.mp hu]) (by linarith [abs_lt.mp hu])

theorem u_arcsin_sin (u : ℝ) (hu : |u| < Real.pi / 2) : Real.arcsin (Real.sin u) = u :=
  Real.arcsin_sin (by linarith [abs_lt.mp hu]) (by linarith [abs_lt.mp hu])

theorem u_one_lt_pihalf : (1:ℝ) < Real.pi / 2 := by nlinarith [Real.pi_gt_three]

theorem u_cell_of (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (δ R : ℝ) (σ : Ix n → ℝ) (j : Ix n) (k : ℕ) (θ φ s h : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hu1 : -(δ / 2) ≤ s - (pgs n v δ R σ j + ((k : ℝ) + 1 / 2) * δ))
    (hu2 : s - (pgs n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2)
    (hh : |h| < δ)
    (hdec : tosph θ φ = Real.cos h • pgp n v j s + Real.sin h • pgn n v j) :
    (θ, φ) ∈ pgcel n v δ R σ j k := by
  set c := pgs n v δ R σ j + ((k : ℝ) + 1 / 2) * δ
  have hhπ : |h| < Real.pi / 2 :=
    abs_lt.mpr ⟨by linarith [u_one_lt_pihalf, abs_lt.mp hh], by linarith [u_one_lt_pihalf, abs_lt.mp hh]⟩
  have hsc : |s - c| ≤ δ / 2 := abs_le.mpr ⟨hu1, le_of_lt hu2⟩
  have hscπ : |s - c| < Real.pi / 2 := by
    obtain ⟨ha, hb⟩ := abs_le.mp hsc
    exact abs_lt.mpr ⟨by linarith [u_one_lt_pihalf], by linarith [u_one_lt_pihalf]⟩
  have hcos : 0 < Real.cos h := by
    rcases abs_lt.mp hhπ with ⟨h1, h2⟩
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hcosu : 0 < Real.cos (s - c) := by
    rcases abs_lt.mp hscπ with ⟨h1, h2⟩
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hy0 : ((pgfr n v j c).transpose *ᵥ tosph θ φ) 0 = Real.cos h * Real.cos (s - c) := by
    rw [u_mulvec, u_col0, hdec, u_dec_dot n v hu he j s h c]
  have hy1 : ((pgfr n v j c).transpose *ᵥ tosph θ φ) 1 = Real.cos h * Real.sin (s - c) := by
    rw [u_mulvec, u_col1, hdec, u_dec_dir n v hu he j c s h]
  have hy2 : ((pgfr n v j c).transpose *ᵥ tosph θ φ) 2 = Real.sin h := by
    rw [u_mulvec, u_col2, hdec, u_dec_nrm n v hu he j s h]
  have hcosne : Real.cos h * Real.cos (s - c) ≠ 0 := ne_of_gt (mul_pos hcos hcosu)
  have hdiv : Real.cos h * Real.sin (s - c) / (Real.cos h * Real.cos (s - c))
      = Real.tan (s - c) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have htan : Real.arctan (((pgfr n v j c).transpose *ᵥ tosph θ φ) 1 /
        ((pgfr n v j c).transpose *ᵥ tosph θ φ) 0) = s - c := by
    rw [hy0, hy1, hdiv]
    exact u_arctan_tan (s - c) hscπ
  have harcs : Real.arcsin (((pgfr n v j c).transpose *ᵥ tosph θ φ) 2) = h := by
    rw [hy2]
    exact u_arcsin_sin h hhπ
  refine Set.mem_ofPred.mpr ?_
  change 0 < ((pgfr n v j c).transpose *ᵥ tosph θ φ) 0 ∧
    -(δ / 2) ≤ Real.arctan (((pgfr n v j c).transpose *ᵥ tosph θ φ) 1 /
        ((pgfr n v j c).transpose *ᵥ tosph θ φ) 0) ∧
    Real.arctan (((pgfr n v j c).transpose *ᵥ tosph θ φ) 1 /
        ((pgfr n v j c).transpose *ᵥ tosph θ φ) 0) < δ / 2 ∧
    |Real.arcsin (((pgfr n v j c).transpose *ᵥ tosph θ φ) 2)| < δ
  rw [htan, harcs, hy0]
  exact ⟨mul_pos hcos hcosu, hu1, hu2, hh⟩

theorem u_acos_dec_self (n : ℕ) (v : Ix n → V3) (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (s h : ℝ) (hh : |h| ≤ Real.pi) :
    Real.arccos (pgp n v j s ⬝ᵥ (Real.cos h • pgp n v j s + Real.sin h • pgn n v j))
      = |h| := by
  have hd := u_dec_dot n v hu he j s h s
  rw [hd, sub_self, Real.cos_zero, mul_one, ← Real.cos_abs]
  exact Real.arccos_cos (abs_nonneg h) hh


theorem u_hdiv (a r : ℝ) (hr0 : r ≠ 0) : r * (a / r) = a := by
  rw [mul_comm]
  exact div_mul_cancel₀ a hr0

theorem u_circle (a b : ℝ) :
    ∃ t ρ : ℝ, |t| ≤ Real.pi ∧ ρ = Real.sqrt (a * a + b * b) ∧
      a = ρ * Real.cos t ∧ b = ρ * Real.sin t := by
  set r := Real.sqrt (a * a + b * b) with hrdef
  have hr : r * r = a * a + b * b := by
    rw [hrdef]; exact Real.mul_self_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b])
  by_cases hr0 : r = 0
  · have ha0 : a * a = 0 := by nlinarith [sq_nonneg b]
    have hb0 : b * b = 0 := by nlinarith [sq_nonneg a]
    have ha : a = 0 := mul_self_eq_zero.mp ha0
    have hb : b = 0 := mul_self_eq_zero.mp hb0
    exact ⟨0, r, by rw [abs_zero]; exact Real.pi_nonneg, rfl, by rw [ha, hr0]; ring,
      by rw [hb, hr0]; ring⟩
  · have hrp : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hle : |a / r| ≤ 1 := by
      have h1 : a * a ≤ r * r := by nlinarith [sq_nonneg b]
      have h2 : |a| ≤ r := by
        have h3 : a ^ 2 ≤ r ^ 2 := by rw [pow_two, pow_two]; exact h1
        have := sq_le_sq.mp h3
        rwa [abs_of_nonneg (le_of_lt hrp)] at this
      rw [abs_div, abs_of_nonneg (le_of_lt hrp)]
      exact div_le_one_of_le₀ h2 (le_of_lt hrp)
    have hcos0 : Real.cos (Real.arccos (a / r)) = a / r :=
      Real.cos_arccos (by nlinarith [abs_le.mp hle]) (by nlinarith [abs_le.mp hle])
    have hsin0 : Real.sin (Real.arccos (a / r)) = Real.sqrt (1 - (a / r) ^ 2) := Real.sin_arccos _
    have hkey : 1 - (a / r) ^ 2 = (b / r) ^ 2 := by field_simp [hr0]; nlinarith
    have hpi : |Real.arccos (a / r)| ≤ Real.pi := by
      rw [abs_of_nonneg (Real.arccos_nonneg _)]
      exact Real.arccos_le_pi _
    have hdiva : r * (a / r) = a := u_hdiv a r hr0
    have hdivb : r * (b / r) = b := u_hdiv b r hr0
    by_cases hb : 0 ≤ b
    · refine ⟨Real.arccos (a / r), r, hpi, rfl, ?_, ?_⟩
      · rw [hcos0, hdiva]
      · rw [hsin0, hkey, Real.sqrt_sq_eq_abs, abs_div, abs_of_nonneg (le_of_lt hrp),
          abs_of_nonneg hb, hdivb]
    · push_neg at hb
      refine ⟨-Real.arccos (a / r), r, ?_, rfl, ?_, ?_⟩
      · rw [abs_of_nonpos (by nlinarith [Real.arccos_nonneg (a / r)] : -Real.arccos (a / r) ≤ 0)]
        nlinarith [Real.arccos_le_pi (a / r)]
      · rw [Real.cos_neg, hcos0, hdiva]
      · rw [Real.sin_neg, hsin0, hkey, Real.sqrt_sq_eq_abs, abs_div,
          abs_of_nonneg (le_of_lt hrp), abs_of_neg hb]
        rw [show (-((-b) / r)) = b / r by ring, hdivb]

theorem u_sph_surj (u : V3) (hu : u ⬝ᵥ u = 1) : ∃ θ φ : ℝ, tosph θ φ = u := by
  have hsum : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, pow_two] using hu
  have habs : |u 2| ≤ 1 := (sq_le_one_iff_abs_le_one (u 2)).mp (by nlinarith)
  obtain ⟨t, ρ, ht, hρ, h0, h1⟩ := u_circle (u 0) (u 1)
  refine ⟨Real.arccos (u 2), t, ?_⟩
  have hcos : Real.cos (Real.arccos (u 2)) = u 2 :=
    Real.cos_arccos (by nlinarith [abs_le.mp habs]) (by nlinarith [abs_le.mp habs])
  have hsin : Real.sin (Real.arccos (u 2)) = ρ := by
    rw [Real.sin_arccos, hρ]
    congr 1
    nlinarith
  funext i
  fin_cases i
  · show Real.sin (Real.arccos (u 2)) * Real.cos t = u 0
    rw [hsin, ← h0]
  · show Real.sin (Real.arccos (u 2)) * Real.sin t = u 1
    rw [hsin, ← h1]
  · show Real.cos (Real.arccos (u 2)) = u 2
    exact hcos

theorem u_exp (n : ℕ) (v : Ix n → V3) (hf : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plFrame n v)
    (j : Ix n) (c : ℝ) (w : V3) :
    w = (pgp n v j c ⬝ᵥ w) • pgp n v j c +
      ((-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ w) •
        (-Real.sin c • v j + Real.cos c • pgt n v j) +
      (pgn n v j ⬝ᵥ w) • pgn n v j := by
  have h := SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.fc_exp n v j c hf w
  rw [u_mulvec, u_col0 n v j c, u_mulvec, u_col1 n v j c, u_mulvec, u_col2 n v j c] at h
  exact h

theorem u_frame_sq (n : ℕ) (v : Ix n → V3)
    (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (j : Ix n) (c : ℝ) :
    pgp n v j c ⬝ᵥ pgp n v j c = 1 ∧
      (-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ
        (-Real.sin c • v j + Real.cos c • pgt n v j) = 1 ∧
      pgn n v j ⬝ᵥ pgn n v j = 1 ∧
      pgp n v j c ⬝ᵥ (-Real.sin c • v j + Real.cos c • pgt n v j) = 0 ∧
      pgp n v j c ⬝ᵥ pgn n v j = 0 ∧
      (-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ pgn n v j = 0 := by
  refine ⟨?_, ?_, my_nrm_self n v hu he j, ?_, u_pt_nrm n v j c, u_dir_nrm n v hu he j c⟩
  · rw [my_pt_cross n v hu he j c c, sub_self, Real.cos_zero]
  · simp only [u_dadd, u_daddr, u_dsmul, u_dsmulr]
    rw [hu j, (u_v_tng n v hu he j).1, (u_fd n v hu he j).2.2.2.1, my_tng_self n v hu he j]
    ring_nf
    nlinarith [Real.sin_sq_add_cos_sq c]
  · simp only [u_daddr, u_dsmulr]
    rw [u_dot_comm (pgp n v j c) (v j), u_v_pt n v hu he j c,
      u_dot_comm (pgp n v j c) (pgt n v j), u_tng_pt n v hu he j c]
    ring

theorem u_dec_any (n : ℕ) (v : Ix n → V3)
    (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (hf : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plFrame n v)
    (j : Ix n) (c : ℝ) (w : V3) (hw : w ⬝ᵥ w = 1) :
    ∃ s h : ℝ, w = Real.cos h • pgp n v j s + Real.sin h • pgn n v j ∧
      Real.sin h = pgn n v j ⬝ᵥ w ∧ 0 ≤ Real.cos h ∧ |h| ≤ Real.pi / 2 ∧ |s - c| ≤ Real.pi := by
  have hfs := u_frame_sq n v hu he j c
  have hexp := u_exp n v hf j c w
  have hwd : w ⬝ᵥ w = (pgp n v j c ⬝ᵥ w) * (pgp n v j c ⬝ᵥ w) +
      ((-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ w) *
        ((-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ w) +
      (pgn n v j ⬝ᵥ w) * (pgn n v j ⬝ᵥ w) := by
    have h1 : w ⬝ᵥ w = ((pgp n v j c ⬝ᵥ w) • pgp n v j c +
        ((-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ w) •
          (-Real.sin c • v j + Real.cos c • pgt n v j) +
        (pgn n v j ⬝ᵥ w) • pgn n v j) ⬝ᵥ w :=
      congrArg (fun z : V3 => z ⬝ᵥ w) hexp
    rw [h1, u_dadd, u_dadd, u_dsmul, u_dsmul, u_dsmul]
  have hsq : (pgp n v j c ⬝ᵥ w) * (pgp n v j c ⬝ᵥ w) +
      ((-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ w) *
        ((-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ w) +
      (pgn n v j ⬝ᵥ w) * (pgn n v j ⬝ᵥ w) = 1 := by linarith [hw, hwd]
  obtain ⟨t, ρ, ht, hρ, ha, hb⟩ := u_circle (pgp n v j c ⬝ᵥ w)
    ((-Real.sin c • v j + Real.cos c • pgt n v j) ⬝ᵥ w)
  set h := Real.arcsin (pgn n v j ⬝ᵥ w) with hdef
  have hdabs : |pgn n v j ⬝ᵥ w| ≤ 1 := (sq_le_one_iff_abs_le_one (pgn n v j ⬝ᵥ w)).mp (by nlinarith)
  have hsin : Real.sin h = pgn n v j ⬝ᵥ w :=
    Real.sin_arcsin (by linarith [abs_le.mp hdabs]) (by linarith [abs_le.mp hdabs])
  have hcos : Real.cos h = ρ := by
    rw [Real.cos_arcsin, hρ]
    congr 1
    nlinarith
  have hcosnn : 0 ≤ Real.cos h := by
    rw [hcos, hρ]; exact Real.sqrt_nonneg _
  refine ⟨c + t, h, ?_, hsin, hcosnn, ?_, ?_⟩
  · rw [hexp, ha, hb, mul_smul, mul_smul, ← smul_add,
      ← SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.pt_add n v j c t,
      ← hcos, ← hsin]
  · have hmem := Set.mem_Icc.mp (Real.arcsin_mem_Icc (pgn n v j ⬝ᵥ w))
    have h1 : -(Real.pi / 2) ≤ Real.arcsin (pgn n v j ⬝ᵥ w) := hmem.1
    have h2 : Real.arcsin (pgn n v j ⬝ᵥ w) ≤ Real.pi / 2 := hmem.2
    rw [hdef, abs_le]
    exact ⟨h1, h2⟩
  · have : c + t - c = t := by ring
    rw [this]
    exact ht


theorem u_dsubr (x y w : V3) : x ⬝ᵥ (y - w) = x ⬝ᵥ y - x ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring

theorem u_chord (x w : V3) (hx : x ⬝ᵥ x = 1) (hw : w ⬝ᵥ w = 1) :
    Real.sqrt ((x - w) ⬝ᵥ (x - w)) ≤ Real.arccos (x ⬝ᵥ w) := by
  have h2 : (x - w) ⬝ᵥ (x - w) = 2 - 2 * (x ⬝ᵥ w) := by
    rw [u_dsub x w (x - w), u_dsubr x x w, u_dsubr w x w, hx, hw, u_dot_comm w x]
    ring
  rw [h2]
  have habs := abs_le.mp (u_abs_dot x w hx hw)
  refine SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.chord_le_arccos (x ⬝ᵥ w) ?_ ?_
  · linarith
  · linarith

theorem u_dec_at (n : ℕ) (v : Ix n → V3)
    (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (hf : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plFrame n v)
    (m : Ix n) (s₀ : ℝ) (x : V3) (d : ℝ) (hd1 : d ≤ 1 / 10) (hx : x ⬝ᵥ x = 1)
    (harc : Real.arccos (pgp n v m s₀ ⬝ᵥ x) ≤ d) :
    ∃ s h : ℝ, x = Real.cos h • pgp n v m s + Real.sin h • pgn n v m ∧
      0 ≤ Real.cos h ∧ |h| ≤ 24 / 23 * d ∧ |s - s₀| ≤ d ∧ |s - s₀| ≤ Real.pi := by
  have hd0 : 0 ≤ d := by
    have h0 := Real.arccos_nonneg (pgp n v m s₀ ⬝ᵥ x); linarith
  obtain ⟨s, h, hdec, hsin, hcosnn, hhp, hspi⟩ := u_dec_any n v hu he hf m s₀ x hx
  have hhp' := abs_le.mp hhp
  have hunit : pgp n v m s₀ ⬝ᵥ pgp n v m s₀ = 1 := by
    rw [my_pt_cross n v hu he m s₀ s₀, sub_self, Real.cos_zero]
  have hnn : pgn n v m ⬝ᵥ pgn n v m = 1 := my_nrm_self n v hu he m
  have harc' : Real.arccos (x ⬝ᵥ pgp n v m s₀) ≤ d := by rw [u_dot_comm]; exact harc
  have hch : Real.sqrt ((x - pgp n v m s₀) ⬝ᵥ (x - pgp n v m s₀)) ≤ d :=
    le_trans (u_chord x (pgp n v m s₀) hx hunit) harc'
  have hdg : |pgn n v m ⬝ᵥ x| ≤ d := by
    have hcd := u_dot_chord x (pgp n v m s₀) (pgn n v m) d hd0 hnn hch
    rw [u_dsub, u_pt_nrm, sub_zero] at hcd
    rw [u_dot_comm] at hcd
    exact hcd
  have heq : h = Real.arcsin (pgn n v m ⬝ᵥ x) := by
    rw [← hsin]
    exact (Real.arcsin_sin (by linarith) (by linarith)).symm
  have hh : |h| ≤ 24 / 23 * d := by
    rw [heq]
    exact le_trans
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.abs_arcsin_le_2423
        (pgn n v m ⬝ᵥ x) (by have := abs_le.mp hdg; linarith)) (by nlinarith)
  have hcosd : Real.cos d ≤ x ⬝ᵥ pgp n v m s₀ := by
    have h1 : Real.cos d ≤ Real.cos (Real.arccos (x ⬝ᵥ pgp n v m s₀)) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by nlinarith [Real.pi_gt_three]) ?_
      have habs := abs_le.mp (u_abs_dot x (pgp n v m s₀) hx hunit)
      linarith
    rw [Real.cos_arccos] at h1
    · exact h1
    · have habs := abs_le.mp (u_abs_dot x (pgp n v m s₀) hx hunit); linarith
    · have habs := abs_le.mp (u_abs_dot x (pgp n v m s₀) hx hunit); linarith
  have hcosd' : 0 < Real.cos d := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_gt_three]
  have hdot2 : x ⬝ᵥ pgp n v m s₀ = Real.cos h * Real.cos (s - s₀) := by
    rw [u_dot_comm x (pgp n v m s₀), hdec, u_dec_dot n v hu he m s h s₀]
  have hge : Real.cos d ≤ Real.cos (s - s₀) := by
    have hcd0 := hcosd'
    have hΔ0 : 0 ≤ Real.cos (s - s₀) := by nlinarith
    have h1 : Real.cos h ≤ 1 := Real.cos_le_one h
    calc
      Real.cos d ≤ Real.cos h * Real.cos (s - s₀) := by linarith
      _ ≤ Real.cos (s - s₀) := by nlinarith
  have hΔ : |s - s₀| ≤ d := by
    by_contra! hc
    have hcosle : Real.cos (s - s₀) < Real.cos d := by
      rw [← Real.cos_abs]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hd0 hspi (by nlinarith)
    linarith
  exact ⟨s, h, hdec, hcosnn, hh, hΔ, hspi⟩

noncomputable def u_aff (x y : V3) (t : ℝ) : V3 := (1-t) • x + t • y
noncomputable def u_normal (w : V3) : V3 := (Real.sqrt (w ⬝ᵥ w))⁻¹ • w
noncomputable def u_path (x y : V3) (t : ℝ) : V3 := u_normal (u_aff x y t)
noncomputable def u_ang (x y : V3) : ℝ := Real.arccos (x ⬝ᵥ y)

theorem u_aff_ne (x y : V3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hb : -1 < x ⬝ᵥ y) (t : ℝ) : u_aff x y t ≠ 0 := by
  have he : u_aff x y t ⬝ᵥ (x + y) = 1 + x ⬝ᵥ y := by
    simp only [u_aff, u_dadd, u_dsmul, u_daddr, hx, hy, u_dot_comm y x]; ring
  intro h
  rw [h, zero_dotProduct] at he
  linarith

theorem u_norm_pos (w : V3) (h : w ≠ 0) : 0 < Real.sqrt (w ⬝ᵥ w) :=
  Real.sqrt_pos.2 (SphereLib.Internal.Region.PolygonVertexCellCondition.BoundaryCrossingFootpoint.dot_self_pos_of_ne h)

theorem u_normal_unit (w : V3) (h : w ≠ 0) : u_normal w ⬝ᵥ u_normal w = 1 := by
  have hp := u_norm_pos w h
  have hs : (Real.sqrt (w ⬝ᵥ w)) ^ 2 = w ⬝ᵥ w :=
    Real.sq_sqrt (SphereLib.Internal.Region.PolygonVertexCellCondition.BoundaryCrossingFootpoint.dot_self_pos_of_ne h).le
  rw [u_normal, u_dsmul, u_dsmulr]
  field_simp
  linarith

theorem u_normal_eq (w : V3) (h : w ⬝ᵥ w = 1) : u_normal w = w := by
  simp [u_normal, h]

theorem u_cont_dot {α : Type*} [TopologicalSpace α] {f g : α → V3}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => f t ⬝ᵥ g t) := by
  simp only [dotProduct]
  exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hf).mul ((continuous_apply j).comp hg)

theorem u_cont_path (x y : V3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hb : -1 < x ⬝ᵥ y) : Continuous (u_path x y) := by
  have hf : Continuous (u_aff x y) := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  exact ((Real.continuous_sqrt.comp (u_cont_dot hf hf)).inv₀
    (fun t => (u_norm_pos _ (u_aff_ne x y hx hy hb t)).ne')).smul hf

theorem u_close_path (x y : V3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hb : -1 < x ⬝ᵥ y) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    u_ang (u_path x y t) x ≤ u_ang x y ∧ u_ang (u_path x y t) y ≤ u_ang x y := by
  have oneSide (a b : V3) (ha : a ⬝ᵥ a = 1) (hb' : b ⬝ᵥ b = 1) (hab : -1 < a ⬝ᵥ b)
      (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : u_ang (u_path a b r) a ≤ u_ang a b := by
    apply Real.arccos_le_arccos
    rw [u_path, u_normal, u_dsmul, ← div_eq_inv_mul]
    exact (le_div_iff₀ (u_norm_pos _ (u_aff_ne a b ha hb' hab r))).2
      (by simpa only [u_aff, mul_comm (a ⬝ᵥ b)] using
        SphereLib.Internal.Region.PolygonVertexCellCondition.BoundaryCrossingFootpoint.chord_dot a b ha hb' r hr hr')
  have hr : u_path y x (1-t) = u_path x y t := by
    simp only [u_path, u_aff, sub_sub_cancel, add_comm]
  refine ⟨oneSide x y hx hy hb t ht.1 ht.2, ?_⟩
  rw [← hr, show u_ang x y = u_ang y x by simp only [u_ang, u_dot_comm x y]]
  exact oneSide y x hy hx (by rwa [u_dot_comm y x]) (1-t) (by linarith [ht.2]) (by linarith [ht.1])

theorem u_aff_dense (n : ℕ) (v : Ix n → V3) (q x y : V3)
    (hqx : ∀ i, Matrix.det ![q,v i,x] ≠ 0) :
    Dense {t : ℝ | ∀ i, Matrix.det ![q,v i,u_aff x y t] ≠ 0} := by
  have hde (i : Ix n) (t : ℝ) : Matrix.det ![q,v i,u_aff x y t] =
      Matrix.det ![q,v i,x] + t * (Matrix.det ![q,v i,y] - Matrix.det ![q,v i,x]) := by
    rw [u_aff, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_last_affine]
    ring
  simp_rw [hde, Set.setOf_forall]
  exact dense_iInter_of_isOpen
    (fun i => (isClosed_eq (f := fun t : ℝ => Matrix.det ![q,v i,x] +
      t * (Matrix.det ![q,v i,y] - Matrix.det ![q,v i,x])) (g := fun _ => 0)
      (by fun_prop) continuous_const).isOpen_compl)
    (fun i => SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_dense_affine_ne _ _ (hqx i))

theorem u_norm_off (q v w : V3) (h : Matrix.det ![q,v,w] ≠ 0) (hw : w ≠ 0) :
    Matrix.det ![q,v,u_normal w] ≠ 0 := by
  have he := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_last_affine
    q v w w 0 (Real.sqrt (w ⬝ᵥ w))⁻¹
  rw [zero_smul, zero_add, zero_mul, zero_add] at he
  rw [u_normal, he]
  exact mul_ne_zero (inv_ne_zero (u_norm_pos w hw).ne') h

theorem u_closure_labels (G A B : Set ℝ) (hG : Dense G)
    (hcover : Set.Icc (0:ℝ) 1 ∩ G ⊆ A ∪ B) (hA : 0 ∈ A) (hB : 1 ∈ B) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, t ∈ closure A ∧ t ∈ closure B := by
  have hsub : Set.Icc (0:ℝ) 1 ⊆ closure (Set.Icc (0:ℝ) 1 ∩ G) := by
    conv_lhs => rw [← closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    apply closure_minimal _ isClosed_closure
    intro t ht
    apply mem_closure_iff.2
    intro U hU htU
    obtain ⟨w, ⟨hwU, hwI⟩, hwG⟩ := hG.inter_open_nonempty (U ∩ Set.Ioo (0:ℝ) 1)
      (hU.inter isOpen_Ioo) ⟨t, htU, ht⟩
    exact ⟨w, hwU, Set.Ioo_subset_Icc_self hwI, hwG⟩
  have hc := hsub.trans (closure_mono hcover)
  rw [closure_union] at hc
  exact isPreconnected_closed_iff.1 isPreconnected_Icc _ _ isClosed_closure isClosed_closure hc
    ⟨0, by norm_num, subset_closure hA⟩ ⟨1, by norm_num, subset_closure hB⟩

theorem u_rel_closed (n : ℕ) (v : Ix n → V3) (z : ℝ → V3) (hz : Continuous z) :
    IsClosed {p : ℝ × ℝ | ∃ i s, 0 ≤ s ∧ s ≤ pgl n v i ∧
      u_ang (pgp n v i s) (z p.1) ≤ u_ang (z p.1) (z p.2)} := by
  let C (i : Ix n) := {p : ℝ × ℝ | ∃ s, 0 ≤ s ∧ s ≤ pgl n v i ∧
      u_ang (pgp n v i s) (z p.1) ≤ u_ang (z p.1) (z p.2)}
  have hc (i : Ix n) : IsClosed (C i) := by
    let I := Set.Icc (0:ℝ) (pgl n v i)
    haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    let T : Set ((ℝ × ℝ) × I) := {p | u_ang (pgp n v i p.2.val) (z p.1.1) ≤ u_ang (z p.1.1) (z p.1.2)}
    have ha : Continuous (pgp n v i) := by
      exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hT : IsClosed T := isClosed_le
      (Real.continuous_arccos.comp (u_cont_dot (ha.comp (continuous_subtype_val.comp continuous_snd))
        (hz.comp (continuous_fst.comp continuous_fst))))
      (Real.continuous_arccos.comp (u_cont_dot (hz.comp (continuous_fst.comp continuous_fst))
        (hz.comp (continuous_snd.comp continuous_fst))))
    have hi : C i = Prod.fst '' T := by
      ext p
      constructor
      · rintro ⟨s, hs, hs', hp⟩
        exact ⟨(p, ⟨s, hs, hs'⟩), hp, rfl⟩
      · rintro ⟨⟨p, s⟩, hp, rfl⟩
        exact ⟨s.val, s.property.1, s.property.2, hp⟩
    rw [hi]
    exact isClosedMap_fst_of_compactSpace _ hT
  convert isClosed_iUnion_of_finite hc using 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, C]

theorem u_ang_eq_zero (x y : V3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (h : u_ang x y ≤ 0) : x = y := by
  by_contra hne
  have hp := u_norm_pos (x-y) (sub_ne_zero.mpr hne)
  have hl := u_chord x y hx hy
  change Real.arccos (x ⬝ᵥ y) ≤ 0 at h
  linarith

theorem u_flip (n : ℕ) (v : Ix n → V3) (q : V3) (Ω : Set (ℝ × ℝ))
    (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (hc : pfCrossG n v q Ω) (θ φ θ' φ' : ℝ)
    (hxoff : ∀ j, Matrix.det ![q, v j, tosph θ φ] ≠ 0)
    (hyoff : ∀ j, Matrix.det ![q, v j, tosph θ' φ'] ≠ 0)
    (hxΩ : (θ,φ) ∈ Ω) (hyΩ : (θ',φ') ∉ Ω) (hd : sdst θ φ θ' φ' < Real.pi) :
    ∃ i s, 0 ≤ s ∧ s ≤ pgl n v i ∧
      u_ang (pgp n v i s) (tosph θ φ) ≤ sdst θ φ θ' φ' ∧
      u_ang (pgp n v i s) (tosph θ' φ') ≤ sdst θ φ θ' φ' := by
  let x := tosph θ φ
  let y := tosph θ' φ'
  have hx : x ⬝ᵥ x = 1 := u_sph_norm θ φ
  have hy : y ⬝ᵥ y = 1 := u_sph_norm θ' φ'
  have hd' : sdst θ φ θ' φ' = u_ang x y :=
    SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot θ φ θ' φ'
  have hb : -1 < x ⬝ᵥ y := by
    by_contra! hb
    have := Real.arccos_le_arccos hb
    rw [Real.arccos_neg_one] at this
    exact (not_le_of_gt hd) (by rwa [hd'])
  let z := u_path x y
  have hz := u_cont_path x y hx hy hb
  have hz0 : z 0 = x := by simpa [z, u_path, u_aff] using u_normal_eq x hx
  have hz1 : z 1 = y := by simpa [z, u_path, u_aff] using u_normal_eq y hy
  have hzU (t : ℝ) : z t ⬝ᵥ z t = 1 := u_normal_unit _ (u_aff_ne x y hx hy hb t)
  let G : Set ℝ := {t | ∀ i, Matrix.det ![q,v i,u_aff x y t] ≠ 0}
  let A : Set ℝ := {t | (∀ i, Matrix.det ![q,v i,z t] ≠ 0) ∧
    ∃ a b : ℝ, tosph a b = z t ∧ (a,b) ∈ Ω}
  let B : Set ℝ := {t | (∀ i, Matrix.det ![q,v i,z t] ≠ 0) ∧
    ∃ a b : ℝ, tosph a b = z t ∧ (a,b) ∉ Ω}
  have hA : 0 ∈ A := ⟨by simpa [hz0] using hxoff, θ, φ, hz0.symm, hxΩ⟩
  have hB : 1 ∈ B := ⟨by simpa [hz1] using hyoff, θ', φ', hz1.symm, hyΩ⟩
  have hcover : Set.Icc (0:ℝ) 1 ∩ G ⊆ A ∪ B := by
    rintro t ⟨_, ht⟩
    obtain ⟨a,b,hab⟩ := u_sph_surj (z t) (hzU t)
    have hOff (i : Ix n) : Matrix.det ![q,v i,z t] ≠ 0 :=
      u_norm_off q (v i) _ (ht i) (u_aff_ne x y hx hy hb t)
    by_cases hm : (a,b) ∈ Ω
    · exact Or.inl ⟨hOff,a,b,hab,hm⟩
    · exact Or.inr ⟨hOff,a,b,hab,hm⟩
  obtain ⟨t, ht, htA, htB⟩ := u_closure_labels G A B (u_aff_dense n v q x y hxoff) hcover hA hB
  let C : Set (ℝ × ℝ) := {p | ∃ i s, 0 ≤ s ∧ s ≤ pgl n v i ∧
    u_ang (pgp n v i s) (z p.1) ≤ u_ang (z p.1) (z p.2)}
  have habC : A ×ˢ B ⊆ C := by
    rintro ⟨r,s⟩ ⟨⟨hr, a,b,hab,ha⟩,⟨hs,c,e,hce,hc'⟩⟩
    obtain ⟨i,l,hl,hl',hang⟩ := hc a b c e (fun j => by change Matrix.det ![q, v j, tosph a b] ≠ 0; rw [hab]; exact hr j)
      (fun j => by change Matrix.det ![q, v j, tosph c e] ≠ 0; rw [hce]; exact hs j) ha hc'
    rw [SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot] at hang
    change u_ang (pgp n v i l) (tosph a b) ≤ u_ang (tosph a b) (tosph c e) at hang
    rw [hab, hce] at hang
    exact ⟨i,l,hl,hl',hang⟩
  have htt : (t,t) ∈ closure (A ×ˢ B) := by rw [closure_prod_eq]; exact ⟨htA,htB⟩
  have hmem := closure_minimal habC (u_rel_closed n v z hz) htt
  rcases hmem with ⟨i,s,hs,hs',hangle⟩
  change u_ang (pgp n v i s) (z t) ≤ u_ang (z t) (z t) at hangle
  have hzZ : u_ang (z t) (z t) = 0 := by simp [u_ang, hzU]
  rw [hzZ] at hangle
  have hunit : pgp n v i s ⬝ᵥ pgp n v i s = 1 := by
    rw [my_pt_cross n v hu he, sub_self, Real.cos_zero]
  have hpoint := u_ang_eq_zero _ _ hunit (hzU t) hangle
  refine ⟨i,s,hs,hs',?_⟩
  rw [hd', hpoint]
  exact u_close_path x y hx hy hb t ht

abbrev u_unit (n : ℕ) (v : Ix n → V3) := ∀ i, v i ⬝ᵥ v i = 1
abbrev u_edges (n : ℕ) (v : Ix n → V3) :=
  ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1
abbrev u_frame := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plFrame
noncomputable abbrev u_sph (p : ℝ × ℝ) := tosph p.1 p.2
noncomputable abbrev u_rad (n : ℕ) (v : Ix n → V3) (δ : ℝ) := pgk n v * δ
noncomputable abbrev u_count (n : ℕ) (v : Ix n → V3) (δ : ℝ) := pgct n v δ (u_rad n v δ)
noncomputable abbrev u_start (n : ℕ) (v : Ix n → V3) (δ : ℝ) (σ : Ix n → ℝ) :=
  pgs n v δ (u_rad n v δ) σ
noncomputable abbrev u_cell (n : ℕ) (v : Ix n → V3) (δ : ℝ) (σ : Ix n → ℝ) :=
  pgcel n v δ (u_rad n v δ) σ
noncomputable abbrev u_exc (n : ℕ) (v : Ix n → V3) (δ : ℝ) (σ : Ix n → ℝ) :=
  pgex n v δ (u_rad n v δ) σ
noncomputable abbrev u_foot_pt (n : ℕ) (v : Ix n → V3) (δ : ℝ) (σ : Ix n → ℝ) (i : Ix n) (k : ℕ) :=
  pgp n v i (u_start n v δ σ i + (k : ℝ) * δ)
noncomputable abbrev u_lat (n : ℕ) (v : Ix n → V3) (i : Ix n) (s h : ℝ) : V3 :=
  Real.cos h • pgp n v i s + Real.sin h • pgn n v i

theorem u_ang_comm (x y : V3) : u_ang x y = u_ang y x := by
  rw [u_ang, u_ang, u_dot_comm x y]

theorem u_lat_dot (n : ℕ) (v : Ix n → V3) (hu : u_unit n v) (he : u_edges n v)
    (i : Ix n) (s h t g : ℝ) :
    u_lat n v i s h ⬝ᵥ u_lat n v i t g =
      Real.cos h * Real.cos g * Real.cos (s - t) + Real.sin h * Real.sin g := by
  change (Real.cos h • pgp n v i s + Real.sin h • pgn n v i) ⬝ᵥ
      (Real.cos g • pgp n v i t + Real.sin g • pgn n v i) = _
  rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.dot_add_smul4,
    my_pt_cross n v hu he, u_pt_nrm, u_nrm_pt, my_nrm_self n v hu he]
  ring

theorem u_small_cos (h : ℝ) (hb : |h| ≤ 1 / 4) : 3 / 4 ≤ Real.cos h := by
  have hsq := (sq_le_sq).2 (show |h| ≤ |(1/4 : ℝ)| by simpa using hb)
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := h)]

theorem u_lon_close (n : ℕ) (v : Ix n → V3) (hu : u_unit n v) (he : u_edges n v) (i : Ix n)
    (x y : V3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (s h t g : ℝ)
    (hs : x = u_lat n v i s h) (ht : y = u_lat n v i t g)
    (hπ : |s - t| ≤ Real.pi) (hh : |h| ≤ 1/4) (hg : |g| ≤ 1/4)
    (hd : u_ang x y ≤ 1/10) : |s - t| ≤ 11/10 * u_ang x y := by
  have hsg : |s - t| ≤ 1 := by
    by_contra! hlarge
    have hcl : Real.cos (s - t) ≤ 5/9 := by
      rw [← Real.cos_abs]
      exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hπ hlarge.le).trans Real.cos_one_le
    have hnon : 1/2 ≤ Real.cos h * Real.cos g := by
      have hh' := u_small_cos h hh
      have hg' := u_small_cos g hg
      have hm := mul_le_mul hh' hg' (by norm_num) (show 0 ≤ Real.cos h by linarith)
      norm_num at hm
      linarith
    have hprod := mul_le_mul hnon (show 4/9 ≤ 1 - Real.cos (s-t) by linarith)
      (by norm_num) (show 0 ≤ Real.cos h * Real.cos g by linarith)
    have hdot : 1 - x ⬝ᵥ y = Real.cos h * Real.cos g * (1 - Real.cos (s-t)) +
        (1 - Real.cos (h-g)) := by
      rw [hs, ht, u_lat_dot n v hu he, Real.cos_sub h g]
      ring
    have hpos : 0 ≤ u_ang x y := Real.arccos_nonneg _
    have hsqd := sq_le_sq.2 (show |u_ang x y| ≤ |(1/10 : ℝ)| by
      rw [abs_of_nonneg hpos]; simpa using hd)
    have hcos := Real.one_sub_sq_div_two_le_cos (x := u_ang x y)
    have habs := abs_le.mp (u_abs_dot x y hx hy)
    have hce : Real.cos (u_ang x y) = x ⬝ᵥ y := Real.cos_arccos habs.1 habs.2
    rw [hce] at hcos
    linarith [Real.cos_le_one (h-g)]
  rw [hs, ht, u_ang]
  exact my_lon n v hu he i s h t g hsg hh hg

theorem u_band_mem (n : ℕ) (v : Ix n → V3) (hu : u_unit n v) (he : u_edges n v)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (σ : Ix n → ℝ) (i : Ix n) (k : ℕ)
    (p : ℝ × ℝ) (s h : ℝ) (hp : u_sph p = u_lat n v i s h) (hh : |h| < δ)
    (hl : u_start n v δ σ i + (k : ℝ) * δ ≤ s)
    (hr : s < u_start n v δ σ i + ((k : ℝ) + 1) * δ) : p ∈ u_cell n v δ σ i k := by
  rcases p with ⟨a,b⟩
  apply u_cell_of n v hu he δ (u_rad n v δ) σ i k a b s h hδ hδ1 _ _ hh hp
  · change -(δ / 2) ≤ s - (u_start n v δ σ i + ((k : ℝ) + 1 / 2) * δ)
    linarith
  · change s - (u_start n v δ σ i + ((k : ℝ) + 1 / 2) * δ) < δ / 2
    linarith

theorem u_band_exit (a b s t : ℝ) (hl : a ≤ s) (hr : s ≤ b) (hout : ¬ (a ≤ t ∧ t < b)) :
    ∃ e, (e = a ∨ e = b) ∧ |s - e| ≤ |s - t| ∧ |t - e| ≤ |s - t| := by
  by_cases ht : a ≤ t
  · have hbt : b ≤ t := le_of_not_gt (fun h => hout ⟨ht,h⟩)
    refine ⟨b, Or.inr rfl, ?_, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hr), abs_of_nonpos (sub_nonpos.mpr (hr.trans hbt))]
    · linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hbt), abs_of_nonpos (sub_nonpos.mpr (hr.trans hbt))]
    linarith
  · have hta : t ≤ a := le_of_not_ge ht
    refine ⟨a, Or.inl rfl, ?_, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr (hta.trans hl))]
    · linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hta), abs_of_nonneg (sub_nonneg.mpr (hta.trans hl))]
    linarith

theorem u_cell_exit (n : ℕ) (v : Ix n → V3) (hu : u_unit n v) (he : u_edges n v)
    (hf : u_frame n v) (δ : ℝ) (hδ : 0 < δ) (hδlim : δ ≤ 1/20) (σ : Ix n → ℝ)
    (i : Ix n) (k : ℕ) (hk : k < u_count n v δ i) (p p' : ℝ × ℝ)
    (hp : p ∈ u_cell n v δ σ i k) (hp' : p' ∉ u_cell n v δ σ i k)
    (hd : u_ang (u_sph p) (u_sph p') < δ/2) (s₀ : ℝ)
    (ha : u_ang (pgp n v i s₀) (u_sph p) ≤ u_ang (u_sph p) (u_sph p'))
    (hb : u_ang (pgp n v i s₀) (u_sph p') ≤ u_ang (u_sph p) (u_sph p')) :
    ∃ l ≤ u_count n v δ i,
      u_ang (u_foot_pt n v δ σ i l) (u_sph p) ≤ 3 * u_ang (u_sph p) (u_sph p') ∧
      u_ang (u_foot_pt n v δ σ i l) (u_sph p') ≤ 3 * u_ang (u_sph p) (u_sph p') := by
  let d := u_ang (u_sph p) (u_sph p')
  have hd0 : 0 ≤ d := Real.arccos_nonneg _
  have hd' : d < δ/2 := hd
  have hx := u_sph_norm p.1 p.2
  have hy := u_sph_norm p'.1 p'.2
  obtain ⟨s,h,hs,hh,hxdec⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.cell_coords hf hp
  change u_sph p = u_lat n v i s h at hxdec
  obtain ⟨t,g,hydec,_,hgcos,hgπ,htπ⟩ := u_dec_any n v hu he hf i s (u_sph p') hy
  change u_sph p' = u_lat n v i t g at hydec
  have hhcos := u_small_cos h (show |h| ≤ 1/4 by linarith)
  have hhd : |h| ≤ d := by
    change u_ang (pgp n v i s₀) (u_sph p) ≤ d at ha
    rw [hxdec] at ha
    exact (u_h_min n v hu he i s h s₀ (by linarith) (by linarith [Real.pi_gt_three])).trans ha
  have hgd : |g| ≤ d := by
    change u_ang (pgp n v i s₀) (u_sph p') ≤ d at hb
    rw [hydec] at hb
    exact (u_h_min n v hu he i t g s₀ hgcos (by linarith [Real.pi_gt_three])).trans hb
  have hst := u_lon_close n v hu he i (u_sph p) (u_sph p') hx hy s h t g hxdec hydec
    (by rwa [abs_sub_comm]) (by linarith) (by linarith) (by change d ≤ 1/10; linarith)
  let a := u_start n v δ σ i + (k : ℝ) * δ
  let b := u_start n v δ σ i + ((k : ℝ) + 1) * δ
  change |s - (u_start n v δ σ i + ((k : ℝ) + 1/2) * δ)| ≤ δ/2 at hs
  have hout : ¬ (a ≤ t ∧ t < b) := by
    rintro ⟨hl,hr⟩
    exact hp' (u_band_mem n v hu he δ hδ (by linarith) σ i k p' t g hydec (by linarith) hl hr)
  obtain ⟨e,he',hse,hte⟩ := u_band_exit a b s t
    (by dsimp [a]; linarith [(abs_le.mp hs).1]) (by dsimp [b]; linarith [(abs_le.mp hs).2]) hout
  have he1 : u_ang (pgp n v i e) (u_sph p) ≤ 3*d := by
    rw [hxdec]
    exact (my_foot n v hu he i s h e).trans (by change |s-t| ≤ 11/10*d at hst; linarith)
  have he2 : u_ang (pgp n v i e) (u_sph p') ≤ 3*d := by
    rw [hydec]
    exact (my_foot n v hu he i t g e).trans (by change |s-t| ≤ 11/10*d at hst; linarith)
  rcases he' with rfl | rfl
  · exact ⟨k, hk.le, he1, he2⟩
  · refine ⟨k+1, Nat.succ_le_of_lt hk, ?_⟩
    change u_ang (pgp n v i (u_start n v δ σ i + ((k+1 : ℕ) : ℝ)*δ)) (u_sph p) ≤ 3*d ∧ _
    have heq : u_foot_pt n v δ σ i (k+1) = pgp n v i b := by
      change pgp n v i (u_start n v δ σ i + ((k+1 : ℕ) : ℝ)*δ) = _
      rw [Nat.cast_succ]
    exact ⟨by rw [← heq] at he1; exact he1, by rw [heq]; exact he2⟩

abbrev u_shift := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgShift

def u_in_cells (n : ℕ) (v : Ix n → V3) (δ : ℝ) (σ : Ix n → ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ i k, k < u_count n v δ i ∧ p ∈ u_cell n v δ σ i k

theorem u_gap_of_no_cell (n : ℕ) (v : Ix n → V3) (hu : u_unit n v) (he : u_edges n v)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (σ : Ix n → ℝ) (i : Ix n)
    (p : ℝ × ℝ) (s h : ℝ) (hp : u_sph p = u_lat n v i s h) (hh : |h| < δ)
    (hno : ¬ u_in_cells n v δ σ p) :
    s < u_start n v δ σ i ∨ u_start n v δ σ i + (u_count n v δ i : ℝ) * δ ≤ s := by
  let a := u_start n v δ σ i
  have hgap := SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound.arith_gap
    (s-a) δ (u_count n v δ i) hδ (by
      intro k hk hband
      exact hno ⟨i,k,hk,u_band_mem n v hu he δ hδ hδ1 σ i k p s h hp hh
        (by change a + (k : ℝ) * δ ≤ s; linarith [hband.1])
        (by change s < a + ((k : ℝ)+1)*δ; linarith [hband.2])⟩)
  rcases hgap with h | h
  · exact Or.inl (by change s < a; linarith)
  · exact Or.inr (by change a + _ ≤ s; linarith)

theorem u_vertex_close (n : ℕ) (v : Ix n → V3) (hu : u_unit n v) (he : u_edges n v)
    (hf : u_frame n v) (δ : ℝ) (hδ : 0 < δ) (hδlim : δ ≤ 1/20)
    (σ : Ix n → ℝ) (hσ : u_shift n δ σ) (p : ℝ × ℝ) (hno : ¬ u_in_cells n v δ σ p)
    (d : ℝ) (hd : d < δ/2) (i : Ix n) (s₀ : ℝ) (hs₀ : 0 ≤ s₀) (hsL : s₀ ≤ pgl n v i)
    (ha : u_ang (pgp n v i s₀) (u_sph p) ≤ d) :
    ∃ j, u_ang (v j) (u_sph p) ≤ u_rad n v δ + 3/4*δ + 24/23*d := by
  obtain ⟨s,h,hdec,_,hh,hs,_⟩ := u_dec_at n v hu he hf i s₀ (u_sph p) d
    (by linarith) (u_sph_norm p.1 p.2) ha
  have hheight : |h| < δ := by linarith
  have hgap := u_gap_of_no_cell n v hu he δ hδ (by linarith) σ i p s h hdec hheight hno
  let R := u_rad n v δ
  let L := pgl n v i
  let c := u_start n v δ σ i
  let N := (u_count n v δ i : ℝ)
  have hcnt : L - N * δ ≤ 2*R + δ :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound.count_gap n v i δ hδ
  have hR : 0 ≤ R := mul_nonneg (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.pgK_nonneg n v) hδ.le
  have hc : c = (L - N * δ)/2 + σ i := rfl
  have hslo : -d ≤ s - s₀ := (abs_le.mp hs).1
  have hshi : s - s₀ ≤ d := (abs_le.mp hs).2
  change s < c ∨ c + N * δ ≤ s at hgap
  change s₀ ≤ L at hsL
  change ∃ j, u_ang (v j) (u_sph p) ≤ R + 3/4*δ + 24/23*d
  rcases hgap with hleft | hright
  · have hs' : |s| ≤ R + 3/4*δ := abs_le.mpr
      ⟨by linarith, by linarith [(hσ i).2]⟩
    have heq : pgp n v i 0 = v i := by rw [u_pt_eq]; simp
    refine ⟨i, ?_⟩
    rw [← heq, hdec]
    exact (my_foot n v hu he i s h 0).trans (by rw [sub_zero]; linarith)
  · have hs' : |s-L| ≤ R + 3/4*δ := abs_le.mpr
      ⟨by linarith [(hσ i).1], by linarith⟩
    have heq : pgp n v i L = v (finRotate (n+3) i) :=
      SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_end hu he i
    refine ⟨finRotate (n+3) i, ?_⟩
    rw [← heq, hdec]
    exact (my_foot n v hu he i s h L).trans (by linarith)

theorem u_exception_of (n : ℕ) (v : Ix n → V3) (δ : ℝ) (σ : Ix n → ℝ) (j : Ix n)
    (p : ℝ × ℝ) (hno : ¬ u_in_cells n v δ σ p)
    (ha : u_ang (v j) (u_sph p) < u_rad n v δ + 2*δ) :
    p ∈ u_exc n v δ σ j := by
  refine ⟨ha, ?_⟩
  intro hm
  simp only [Set.mem_iUnion] at hm
  obtain ⟨i,k,hk,hcell⟩ := hm
  exact hno ⟨i,k,hk,hcell⟩

theorem u_both_exception (n : ℕ) (v : Ix n → V3) (hu : u_unit n v) (he : u_edges n v)
    (hf : u_frame n v) (δ : ℝ) (hδ : 0 < δ) (hδlim : δ ≤ 1/20)
    (σ : Ix n → ℝ) (hσ : u_shift n δ σ) (p p' : ℝ × ℝ)
    (hn : ¬ u_in_cells n v δ σ p) (hn' : ¬ u_in_cells n v δ σ p')
    (hd : u_ang (u_sph p) (u_sph p') < δ/2) (i : Ix n) (s₀ : ℝ)
    (hs₀ : 0 ≤ s₀) (hsL : s₀ ≤ pgl n v i)
    (ha : u_ang (pgp n v i s₀) (u_sph p) ≤ u_ang (u_sph p) (u_sph p')) :
    ∃ j, p ∈ u_exc n v δ σ j ∧ p' ∈ u_exc n v δ σ j := by
  let d := u_ang (u_sph p) (u_sph p')
  change d < δ/2 at hd
  have hd0 : 0 ≤ d := Real.arccos_nonneg _
  obtain ⟨j,hj⟩ := u_vertex_close n v hu he hf δ hδ hδlim σ hσ p hn d hd i s₀ hs₀ hsL ha
  have htri : u_ang (v j) (u_sph p') ≤ u_ang (v j) (u_sph p) + d :=
    u_tri _ _ _ (hu j) (u_sph_norm p'.1 p'.2) (u_sph_norm p.1 p.2)
  refine ⟨j, u_exception_of n v δ σ j p hn ?_, u_exception_of n v δ σ j p' hn' ?_⟩ <;> linarith

theorem main (n : ℕ) (v : Ix n → V3) (q : V3) (Ω : Set (ℝ × ℝ))
    (hu : u_unit n v) (he : u_edges n v) (hf : u_frame n v)
    (hc : pfCrossG n v q Ω) (hsep : pfSep n v) : pnFeetG n v q Ω := by
  obtain ⟨τ, hτ, hS⟩ := hsep
  refine ⟨min τ (1/20), lt_min hτ (by norm_num), ?_⟩
  intro δ hδ hδlim σ hσ θ φ θ' φ' _ _ _ _ hxoff hyoff hxΩ hyΩ hd hno
  let p : ℝ × ℝ := (θ,φ)
  let p' : ℝ × ℝ := (θ',φ')
  have hτ' : δ < τ := hδlim.trans_le (min_le_left _ _)
  have hlim : δ ≤ 1/20 := hδlim.le.trans (min_le_right _ _)
  have hdπ : sdst θ φ θ' φ' < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨i,s,hs,hs',ha,hb⟩ := u_flip n v q Ω hu he hc θ φ θ' φ' hxoff hyoff hxΩ hyΩ hdπ
  have hdist : sdst θ φ θ' φ' = u_ang (u_sph p) (u_sph p') :=
    SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot θ φ θ' φ'
  change u_ang (pgp n v i s) (u_sph p) ≤ sdst θ φ θ' φ' at ha
  change u_ang (pgp n v i s) (u_sph p') ≤ sdst θ φ θ' φ' at hb
  change sdst θ φ θ' φ' < δ / 2 at hd
  rw [hdist] at ha hb hd
  change ∃ j k, k ≤ u_count n v δ j ∧
    u_ang (u_foot_pt n v δ σ j k) (u_sph p) ≤ 3 * sdst θ φ θ' φ'
  rw [hdist]
  by_cases hcell : u_in_cells n v δ σ p
  · obtain ⟨j,k,hk,hp⟩ := hcell
    have hij : i = j := by
      by_contra hne
      have hh := hS δ hδ hτ' σ hσ j k hk θ φ hp i hne s hs hs'
      change δ/2 < u_ang (pgp n v i s) (u_sph p) at hh
      linarith
    subst j
    have hp' : p' ∉ u_cell n v δ σ i k := fun h => hno (Or.inl ⟨i,k,hk,hp,h⟩)
    obtain ⟨l, hl, hf₁, _⟩ := u_cell_exit n v hu he hf δ hδ hlim σ i k hk p p' hp hp' hd s ha hb
    exact ⟨i,l,hl,hf₁⟩
  · by_cases hcell' : u_in_cells n v δ σ p'
    · obtain ⟨j,k,hk,hp'⟩ := hcell'
      have hij : i = j := by
        by_contra hne
        have hh := hS δ hδ hτ' σ hσ j k hk θ' φ' hp' i hne s hs hs'
        change δ/2 < u_ang (pgp n v i s) (u_sph p') at hh
        linarith
      subst j
      have hp : p ∉ u_cell n v δ σ i k := fun h => hcell ⟨i,k,hk,h⟩
      rw [u_ang_comm (u_sph p) (u_sph p')] at ha hb hd ⊢
      obtain ⟨l,hl,_,hf₂⟩ := u_cell_exit n v hu he hf δ hδ hlim σ i k hk p' p hp' hp hd s hb ha
      exact ⟨i,l,hl,hf₂⟩
    · have hexc := u_both_exception n v hu he hf δ hδ hlim σ hσ p p' hcell hcell' hd i s hs hs' ha
      exact (hno (Or.inr hexc)).elim


end SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointCoordinates
