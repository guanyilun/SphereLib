import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.MaskDefs
import SphereLib.Internal.Crossing.RotationInvariantCrossingBound
import SphereLib.Internal.Region.CapSliverCrossingBound
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
import SphereLib.Internal.Crossing.HemisphereCellCondition
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
import SphereLib.Internal.Region.C2DomainCellCondition.RegionMeasurability
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.MaskDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_mask_mk_band of blueprint C2CELLS2_whole_c2_layout_c2_mask -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.BandCellAreaBound

-- C2CELLS2_whole_c2_layout_c2_mask_mk_band
-- If |F - c * y2| <= E on the two reference cells (y = U^T toSphere p), then the
-- symmetric difference of {0 <= F} inside the union of the two cells with the north
-- cell is confined to the band |y2| <= E/c.  The band has area at most 4*delta*(E/c):
-- in the chart of the reference cell it is the longitude strip of width delta cut by
-- |cos theta| <= E/c, of area delta * min(2h, sin delta) <= 2*delta*h per half cell.

theorem ts0 (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 0 = Real.sin θ * Real.cos φ :=
  SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_zero θ φ

theorem ts1 (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 1 = Real.sin θ * Real.sin φ :=
  SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_one θ φ

theorem ts2 (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 2 = Real.cos θ :=
  SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_two θ φ

/-- Longitude condition of the reference cell: the azimuth lies in the strip cs_az (delta/2) 0. -/
theorem chart_phi (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (θ φ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi)
    (h0 : 0 < (SphereLib.Slepian.toSphere θ φ) 0)
    (h1 : |(SphereLib.Slepian.toSphere θ φ) 1| < (SphereLib.Slepian.toSphere θ φ) 0 * Real.tan (δ / 2)) :
    Real.cos (δ / 2) < Real.cos (φ - 0) := by
  have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hs : 0 < Real.sin θ := by
    rcases eq_or_ne (Real.sin θ) 0 with he | hne
    · rw [ts0 θ φ, he] at h0
      simp at h0
    · exact lt_of_le_of_ne hs0 (Ne.symm hne)
  have hcφ : 0 < Real.cos φ := by
    rw [ts0 θ φ] at h0
    exact pos_of_mul_pos_right h0 (le_of_lt hs)
  have habs : |Real.sin φ| < Real.cos φ * Real.tan (δ / 2) := by
    have a1 : |(SphereLib.Slepian.toSphere θ φ) 1| = Real.sin θ * |Real.sin φ| := by
      rw [ts1 θ φ, abs_mul, abs_of_pos hs]
    have a2 : (SphereLib.Slepian.toSphere θ φ) 0 * Real.tan (δ / 2)
        = Real.sin θ * (Real.cos φ * Real.tan (δ / 2)) := by
      rw [ts0 θ φ]
      ring
    rw [a1, a2] at h1
    exact (mul_lt_mul_iff_of_pos_left hs).mp h1
  have hl := (SphereLib.Internal.Region.CapSliverCrossingBound.cs_longitude (δ / 2) φ
      (by linarith : 0 < δ / 2) (by linarith [Real.pi_pos, Real.pi_gt_three])).mp ⟨habs, hcφ⟩
  rwa [sub_zero]

/-- Latitude band of the north half of the reference cell. -/
theorem chart_theta_north (δ h : ℝ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) (θ φ : ℝ)
    (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hy2 : 0 < (SphereLib.Slepian.toSphere θ φ) 2)
    (hy2' : (SphereLib.Slepian.toSphere θ φ) 2 < Real.sin δ)
    (hh2 : |(SphereLib.Slepian.toSphere θ φ) 2| ≤ h) :
    Real.arccos (min (2 * h) (Real.sin δ)) < θ ∧ θ < Real.pi / 2 := by
  have hc : 0 < Real.cos θ := by rwa [ts2 θ φ] at hy2
  have hlt : Real.cos θ < Real.sin δ := by rwa [ts2 θ φ] at hy2'
  have hle : |Real.cos θ| ≤ h := by rwa [ts2 θ φ] at hh2
  have hθ2 : θ < Real.pi / 2 := by
    by_contra! hn
    have hcos0 : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hn
        (hθ.2.trans (le_add_of_nonneg_right (Real.pi_div_two_pos.le)))
    linarith
  have hm : Real.cos θ < min (2 * h) (Real.sin δ) := by
    rcases le_total (2 * h) (Real.sin δ) with hm | hm
    · rw [min_eq_left hm]
      have hle' : Real.cos θ ≤ h := (abs_le.mp hle).2
      by_cases h0 : h = 0
      · linarith
      · have : h < 2 * h := by nlinarith
        linarith
    · rw [min_eq_right hm]
      exact hlt
  have hm1 : min (2 * h) (Real.sin δ) ≤ 1 :=
    le_trans (min_le_right _ _) (Real.sin_le_one δ)
  have harc := Real.arccos_lt_arccos (Real.neg_one_le_cos θ) hm hm1
  rw [Real.arccos_cos hθ.1 hθ.2] at harc
  exact ⟨harc, hθ2⟩

/-- Latitude band of the south half of the reference cell. -/
theorem chart_theta_south (δ h : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) (θ φ : ℝ)
    (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hy2 : (SphereLib.Slepian.toSphere θ φ) 2 < 0)
    (hy2' : - (SphereLib.Slepian.toSphere θ φ) 2 < Real.sin δ)
    (hh2 : |(SphereLib.Slepian.toSphere θ φ) 2| ≤ h) :
    Real.pi / 2 < θ ∧ θ < Real.arccos (- (min (2 * h) (Real.sin δ))) := by
  have hc : Real.cos θ < 0 := by rwa [ts2 θ φ] at hy2
  have hlt : - Real.cos θ < Real.sin δ := by rwa [ts2 θ φ] at hy2'
  have hle : |Real.cos θ| ≤ h := by rwa [ts2 θ φ] at hh2
  have hθ1 : Real.pi / 2 < θ := by
    by_contra! hn
    have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      (Set.mem_Icc.mpr ⟨by linarith [hθ.1, Real.pi_pos], hn⟩)
    linarith
  have hm : - Real.cos θ < min (2 * h) (Real.sin δ) := by
    rcases le_total (2 * h) (Real.sin δ) with hm | hm
    · rw [min_eq_left hm]
      have hle' : - Real.cos θ ≤ h := neg_le.mp (abs_le.mp hle).1
      by_cases h0 : h = 0
      · linarith
      · have : h < 2 * h := by nlinarith
        linarith
    · rw [min_eq_right hm]
      exact hlt
  have hm1 : min (2 * h) (Real.sin δ) ≤ 1 :=
    le_trans (min_le_right _ _) (Real.sin_le_one δ)
  have hneg : -1 ≤ - (min (2 * h) (Real.sin δ)) := by
    have hmin : (0:ℝ) ≤ min (2 * h) (Real.sin δ) :=
      le_min (by nlinarith [hh])
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, Real.pi_gt_three]))
    linarith
  have harc := Real.arccos_lt_arccos hneg (neg_lt.mp hm) (Real.cos_le_one θ)
  rw [Real.arccos_cos hθ.1 hθ.2] at harc
  exact ⟨hθ1, harc⟩

/-- Facts on the arccos endpoint cutting the latitude band. -/
theorem arccos_band (δ h : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) :
    0 ≤ Real.arccos (min (2 * h) (Real.sin δ)) ∧
      Real.arccos (min (2 * h) (Real.sin δ)) ≤ Real.pi / 2 ∧
      Real.cos (Real.arccos (min (2 * h) (Real.sin δ))) = min (2 * h) (Real.sin δ) ∧
      Real.cos (Real.arccos (- (min (2 * h) (Real.sin δ)))) = - (min (2 * h) (Real.sin δ)) := by
  have hm0 : (0:ℝ) ≤ min (2 * h) (Real.sin δ) :=
    le_min (by nlinarith [hh])
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, Real.pi_gt_three]))
  have hm1 : min (2 * h) (Real.sin δ) ≤ 1 :=
    le_trans (min_le_right _ _) (Real.sin_le_one δ)
  have h1 : Real.arccos (min (2 * h) (Real.sin δ)) ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos hm0
  have h2 : Real.cos (Real.arccos (min (2 * h) (Real.sin δ))) = min (2 * h) (Real.sin δ) :=
    Real.cos_arccos (by linarith) hm1
  have h3 : Real.cos (Real.arccos (- (min (2 * h) (Real.sin δ)))) = - (min (2 * h) (Real.sin δ)) :=
    Real.cos_arccos (by linarith) (by linarith)
  exact ⟨Real.arccos_nonneg _, h1, h2, h3⟩

/-- Chart containment of the north band of the reference cell. -/
theorem az_box_north (δ h : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) (θ φ : ℝ)
    (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hmem : SphereLib.Slepian.toSphere θ φ ∈
        SphereLib.Slepian.refCell δ 1 ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}) :
    (θ, φ) ∈ Set.Ioo (Real.arccos (min (2 * h) (Real.sin δ))) (Real.pi / 2) ×ˢ
        SphereLib.Internal.Region.CapSliverCrossingBound.cs_az (δ / 2) 0 := by
  have hδ2 : δ < Real.pi / 2 := by linarith [Real.pi_pos, Real.pi_gt_three]
  obtain ⟨href, hband⟩ := hmem
  have hcs := (SphereLib.Internal.Region.CapSliverCrossingBound.cs_refinv δ
      (SphereLib.Slepian.toSphere θ φ) hδ0 hδ2).mp href
  obtain ⟨h1, h0, h3, h4⟩ := hcs
  have hφ : Real.cos (δ / 2) < Real.cos (φ - 0) :=
    chart_phi δ hδ0 hδ1 θ φ hθ h0 h1
  have hth := chart_theta_north δ h hδ1 hh θ φ hθ h3 h4 hband
  refine Set.mem_prod.mpr ⟨?_, ?_⟩
  · exact Set.mem_Ioo.mpr hth
  · simp only [SphereLib.Internal.Region.CapSliverCrossingBound.cs_az, Set.mem_ofPred_eq]
    exact hφ

/-- Chart containment of the south band of the reference cell. -/
theorem az_box_south (δ h : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) (θ φ : ℝ)
    (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hmem : SphereLib.Slepian.toSphere θ φ ∈
        SphereLib.Slepian.refCell δ (-1) ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}) :
    (θ, φ) ∈ Set.Ioo (Real.pi / 2) (Real.arccos (- (min (2 * h) (Real.sin δ)))) ×ˢ
        SphereLib.Internal.Region.CapSliverCrossingBound.cs_az (δ / 2) 0 := by
  have hδ2 : δ < Real.pi / 2 := by linarith [Real.pi_pos, Real.pi_gt_three]
  obtain ⟨href, hband⟩ := hmem
  have hcs := (SphereLib.Internal.Region.CapSliverCrossingBound.cs_ref δ (-1)
      (SphereLib.Slepian.toSphere θ φ) hδ0 hδ2 (Or.inr rfl)).mp href
  obtain ⟨h1, h0, h3, h4⟩ := hcs
  have hφ : Real.cos (δ / 2) < Real.cos (φ - 0) :=
    chart_phi δ hδ0 hδ1 θ φ hθ h0 h1
  have hy2 : (SphereLib.Slepian.toSphere θ φ) 2 < 0 := by
    have : (0:ℝ) < (-1) * (SphereLib.Slepian.toSphere θ φ) 2 := h3
    linarith
  have hy2' : - (SphereLib.Slepian.toSphere θ φ) 2 < Real.sin δ := by
    have : ((-1:ℝ) * (SphereLib.Slepian.toSphere θ φ) 2) < Real.sin δ := h4
    linarith
  have hth := chart_theta_south δ h hδ0 hδ1 hh θ φ hθ hy2 hy2' hband
  refine Set.mem_prod.mpr ⟨?_, ?_⟩
  · exact Set.mem_Ioo.mpr hth
  · simp only [SphereLib.Internal.Region.CapSliverCrossingBound.cs_az, Set.mem_ofPred_eq]
    exact hφ

/-- Area of the north band inside the reference cell (reference frame). -/
theorem ref_band_area_north (δ h : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) :
    SphereLib.Slepian.regionArea
        (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre
          (SphereLib.Slepian.refCell δ 1 ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}))
      ≤ 2 * δ * h := by
  have hE : MeasurableSet (SphereLib.Slepian.refCell δ 1 ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}) :=
    (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_refCell_meas δ 1).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hcongr := SphereLib.Internal.Crossing.HemisphereCellCondition.regionArea_congr_box
      (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre
        (SphereLib.Slepian.refCell δ 1 ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}))
  rw [hcongr]
  have hsub : (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre
        (SphereLib.Slepian.refCell δ 1 ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}))
        ∩ ((Set.uIcc (0:ℝ) Real.pi) ×ˢ (Set.uIcc 0 (2 * Real.pi)))
      ⊆ Set.Ioo (Real.arccos (min (2 * h) (Real.sin δ))) (Real.pi / 2) ×ˢ
          SphereLib.Internal.Region.CapSliverCrossingBound.cs_az (δ / 2) 0 := by
    intro p hp
    have hθ : p.1 ∈ Set.Icc 0 Real.pi := by
      have h := (Set.mem_prod.mp hp.2).1
      rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at h
    exact az_box_north δ h hδ0 hδ1 hh p.1 p.2 hθ hp.1
  have hmono := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.regionArea_mono hsub
    ((SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_pre_meas _ hE).inter
      (measurableSet_uIcc.prod measurableSet_uIcc))
    ((measurableSet_Ioo).prod
      (SphereLib.Internal.Region.CapSliverCrossingBound.cs_az_meas (δ / 2) 0))
  refine le_trans hmono ?_
  have hac := arccos_band δ h hδ0 hδ1 hh
  rw [SphereLib.Internal.Region.CapSliverCrossingBound.cs_box_area
      (Real.arccos (min (2 * h) (Real.sin δ))) (Real.pi / 2) (δ / 2) 0
      hac.1 hac.2.1 (by linarith [Real.pi_pos])
      (by linarith) (by linarith [Real.pi_pos, Real.pi_gt_three])]
  have hcos := hac.2.2.1
  rw [hcos, Real.cos_pi_div_two, sub_zero]
  have hmul : min (2 * h) (Real.sin δ) ≤ 2 * h := min_le_left _ _
  calc 2 * (δ / 2) * min (2 * h) (Real.sin δ) = δ * min (2 * h) (Real.sin δ) := by ring
    _ ≤ δ * (2 * h) := mul_le_mul_of_nonneg_left hmul (le_of_lt hδ0)
    _ = 2 * δ * h := by ring

/-- Area of the south band inside the reference cell (reference frame). -/
theorem ref_band_area_south (δ h : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) :
    SphereLib.Slepian.regionArea
        (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre
          (SphereLib.Slepian.refCell δ (-1) ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}))
      ≤ 2 * δ * h := by
  have hE : MeasurableSet (SphereLib.Slepian.refCell δ (-1) ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}) :=
    (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_refCell_meas δ (-1)).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hcongr := SphereLib.Internal.Crossing.HemisphereCellCondition.regionArea_congr_box
      (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre
        (SphereLib.Slepian.refCell δ (-1) ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}))
  rw [hcongr]
  have hsub : (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre
        (SphereLib.Slepian.refCell δ (-1) ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}))
        ∩ ((Set.uIcc (0:ℝ) Real.pi) ×ˢ (Set.uIcc 0 (2 * Real.pi)))
      ⊆ Set.Ioo (Real.pi / 2) (Real.arccos (- (min (2 * h) (Real.sin δ)))) ×ˢ
          SphereLib.Internal.Region.CapSliverCrossingBound.cs_az (δ / 2) 0 := by
    intro p hp
    have hθ : p.1 ∈ Set.Icc 0 Real.pi := by
      have h := (Set.mem_prod.mp hp.2).1
      rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at h
    exact az_box_south δ h hδ0 hδ1 hh p.1 p.2 hθ hp.1
  have hmono := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.regionArea_mono hsub
    ((SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_pre_meas _ hE).inter
      (measurableSet_uIcc.prod measurableSet_uIcc))
    ((measurableSet_Ioo).prod
      (SphereLib.Internal.Region.CapSliverCrossingBound.cs_az_meas (δ / 2) 0))
  refine le_trans hmono ?_
  have hac := arccos_band δ h hδ0 hδ1 hh
  have hm : (0:ℝ) ≤ min (2 * h) (Real.sin δ) :=
    le_min (by nlinarith [hh])
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, Real.pi_gt_three]))
  have hcle : (Real.pi / 2) ≤ Real.arccos (- (min (2 * h) (Real.sin δ))) := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos (show (-(min (2 * h) (Real.sin δ)) : ℝ) ≤ 0 by linarith [hm])
  have hb : Real.arccos (- (min (2 * h) (Real.sin δ))) ≤ Real.pi :=
    Real.arccos_le_pi _
  rw [SphereLib.Internal.Region.CapSliverCrossingBound.cs_box_area
      (Real.pi / 2) (Real.arccos (- (min (2 * h) (Real.sin δ)))) (δ / 2) 0
      (by linarith [Real.pi_pos]) hcle hb
      (by linarith) (by linarith [Real.pi_pos, Real.pi_gt_three])]
  have hcos := hac.2.2.2
  rw [hcos, Real.cos_pi_div_two]
  have hmul : min (2 * h) (Real.sin δ) ≤ 2 * h := min_le_left _ _
  calc 2 * (δ / 2) * (0 - - (min (2 * h) (Real.sin δ))) = δ * min (2 * h) (Real.sin δ) := by ring
    _ ≤ δ * (2 * h) := mul_le_mul_of_nonneg_left hmul (le_of_lt hδ0)
    _ = 2 * δ * h := by ring

/-- The second coordinate of the rotated frame is positive on the north rotated cell. -/
theorem rotcell_y2_north (δ : ℝ) (hδ0 : 0 < δ) (hδ2 : δ < Real.pi / 2)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ)
    (hp : p ∈ SphereLib.Slepian.rotCell δ 1 U) :
    0 < (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 := by
  have hy : U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2 ∈ SphereLib.Slepian.refCell δ 1 := hp
  have hcs := (SphereLib.Internal.Region.CapSliverCrossingBound.cs_refinv δ
      (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) hδ0 hδ2).mp hy
  exact hcs.2.2.1

/-- The second coordinate of the rotated frame is negative on the south rotated cell. -/
theorem rotcell_y2_south (δ : ℝ) (hδ0 : 0 < δ) (hδ2 : δ < Real.pi / 2)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ)
    (hp : p ∈ SphereLib.Slepian.rotCell δ (-1) U) :
    (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 < 0 := by
  have hy : U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2 ∈ SphereLib.Slepian.refCell δ (-1) := hp
  have hcs := (SphereLib.Internal.Region.CapSliverCrossingBound.cs_ref δ (-1)
      (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) hδ0 hδ2 (Or.inr rfl)).mp hy
  have h3 : (0:ℝ) < (-1) * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 := hcs.2.2.1
  linarith

/-- Scalar sign step: a positive signal above the error level forces F positive. -/
theorem band_sign_north (c h w Fv : ℝ) (hw : c * h < w) (hb : |Fv - w| ≤ c * h) : 0 < Fv := by
  have hb' := abs_le.mp hb
  linarith

/-- Scalar sign step: a negative signal below minus the error level forces F negative. -/
theorem band_sign_south (c h w Fv : ℝ) (hw : w < -(c * h)) (hb : |Fv - w| ≤ c * h) : Fv < 0 := by
  have hb' := abs_le.mp hb
  linarith

/-- On the north cell, F negative puts the point in the band |y2| <= E / c. -/
theorem mem_band_north (F : (Fin 3 → ℝ) → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (δ c E : ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hδ0 : 0 < δ) (hδ2 : δ < Real.pi / 2)
    (hc : 0 < c)
    (hbound : ∀ p ∈ SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U,
      |F (SphereLib.Slepian.toSphere p.1 p.2) - c * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E)
    (p : ℝ × ℝ) (hp : p ∈ SphereLib.Slepian.rotCell δ 1 U)
    (hF : F (SphereLib.Slepian.toSphere p.1 p.2) < 0) :
    |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E / c := by
  by_contra! hn
  have hy : 0 < (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 :=
    rotcell_y2_north δ hδ0 hδ2 U p hp
  have hlt : E / c < (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 := by
    rwa [abs_of_pos hy] at hn
  have hmul : c * (E / c) < c * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 :=
    mul_lt_mul_of_pos_left hlt hc
  have hEd : c * (E / c) = E := mul_div_cancel₀ E (ne_of_gt hc)
  have hb := hbound p (Or.inl hp)
  rw [← hEd] at hb
  have hpos : 0 < F (SphereLib.Slepian.toSphere p.1 p.2) :=
    band_sign_north c (E / c) (c * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2)
      (F (SphereLib.Slepian.toSphere p.1 p.2)) hmul hb
  linarith

/-- On the south cell, F nonnegative puts the point in the band |y2| <= E / c. -/
theorem mem_band_south (F : (Fin 3 → ℝ) → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (δ c E : ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hδ0 : 0 < δ) (hδ2 : δ < Real.pi / 2)
    (hc : 0 < c)
    (hbound : ∀ p ∈ SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U,
      |F (SphereLib.Slepian.toSphere p.1 p.2) - c * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E)
    (p : ℝ × ℝ) (hp : p ∈ SphereLib.Slepian.rotCell δ (-1) U)
    (hF : 0 ≤ F (SphereLib.Slepian.toSphere p.1 p.2)) :
    |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E / c := by
  by_contra! hn
  have hy : (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 < 0 :=
    rotcell_y2_south δ hδ0 hδ2 U p hp
  have hlt : (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 < -(E / c) := by
    have habs : |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| =
        - (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 := abs_of_neg hy
    rw [habs] at hn
    linarith
  have hmul : c * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 < -(c * (E / c)) := by
    have h0 := mul_lt_mul_of_pos_left hlt hc
    rwa [mul_neg] at h0
  have hEd : c * (E / c) = E := mul_div_cancel₀ E (ne_of_gt hc)
  have hb := hbound p (Or.inr hp)
  rw [← hEd] at hb
  have hneg : F (SphereLib.Slepian.toSphere p.1 p.2) < 0 :=
    band_sign_south c (E / c) (c * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2)
      (F (SphereLib.Slepian.toSphere p.1 p.2)) hmul hb
  linarith

/-- A rotated cell is the pullback of the reference cell under the chart change. -/
theorem rotcell_pullback (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (δ s : ℝ) :
    SphereLib.Slepian.rotCell δ s U
      = (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau U) ⁻¹'
          (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre (SphereLib.Slepian.refCell δ s)) := by
  show SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre
      {x : Fin 3 → ℝ | U.transpose *ᵥ x ∈ SphereLib.Slepian.refCell δ s}
      = (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau U) ⁻¹'
          (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre (SphereLib.Slepian.refCell δ s))
  exact SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_tau_pre U hU (SphereLib.Slepian.refCell δ s)

/-- The band is the pullback of the reference band. -/
theorem band_pullback (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : ℝ) :
    {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ h}
      = (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau U) ⁻¹'
          {q : ℝ × ℝ | |(SphereLib.Slepian.toSphere q.1 q.2) 2| ≤ h} := by
  ext p
  show |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ h ↔
    |(SphereLib.Slepian.toSphere
        (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau U p).1
        (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau U p).2) 2| ≤ h
  rw [SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_tau_sphere U hU p]

/-- The rotated cell cut by the band is the pullback of the reference cell cut by the band. -/
theorem rotcell_band_eq (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (δ σ h : ℝ) :
    SphereLib.Slepian.rotCell δ σ U
        ∩ {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ h}
      = (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau U) ⁻¹'
          (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcPre
            (SphereLib.Slepian.refCell δ σ ∩ {x : Fin 3 → ℝ | |x 2| ≤ h})) := by
  rw [rotcell_pullback U hU δ σ, band_pullback U hU h, ← Set.preimage_inter]
  congr 1

/-- The band |(U.transpose *ᵥ toSphere p) 2| <= h is measurable. -/
theorem band_meas (U : Matrix (Fin 3) (Fin 3) ℝ) (h : ℝ) :
    MeasurableSet {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ h} := by
  have hts : Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) :=
    SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere
  have hmul : Continuous (fun p : ℝ × ℝ => U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) :=
    (continuous_const : Continuous (fun _ : ℝ × ℝ => U.transpose)).matrix_mulVec hts
  have hg : Continuous (fun p : ℝ × ℝ => (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2) :=
    (continuous_apply 2).comp hmul
  have hm : Measurable (fun p : ℝ × ℝ => (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2) :=
    hg.measurable
  have e : {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ h}
      = {p : ℝ × ℝ | - h ≤ (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2}
        ∩ {p : ℝ × ℝ | (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 ≤ h} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    exact abs_le
  rw [e]
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- Area of the north rotated cell band. -/
theorem band_area_north_rot (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (δ h : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) :
    SphereLib.Slepian.regionArea
        (SphereLib.Slepian.rotCell δ 1 U
          ∩ {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ h})
      ≤ 2 * δ * h := by
  have hE : MeasurableSet (SphereLib.Slepian.refCell δ 1 ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}) :=
    (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_refCell_meas δ 1).inter
      (measurableSet_le (by fun_prop) measurable_const)
  rw [rotcell_band_eq U hU δ 1 h,
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_regionArea U hU
      (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_pre_meas _ hE)]
  exact ref_band_area_north δ h hδ0 hδ1 hh

/-- Area of the south rotated cell band. -/
theorem band_area_south_rot (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (δ h : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) :
    SphereLib.Slepian.regionArea
        (SphereLib.Slepian.rotCell δ (-1) U
          ∩ {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ h})
      ≤ 2 * δ * h := by
  have hE : MeasurableSet (SphereLib.Slepian.refCell δ (-1) ∩ {x : Fin 3 → ℝ | |x 2| ≤ h}) :=
    (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_refCell_meas δ (-1)).inter
      (measurableSet_le (by fun_prop) measurable_const)
  rw [rotcell_band_eq U hU δ (-1) h,
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_regionArea U hU
      (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_pre_meas _ hE)]
  exact ref_band_area_south δ h hδ0 hδ1 hh

/-- The symmetric difference of the masked union with the north cell lies in the band. -/
theorem symm_split (F : (Fin 3 → ℝ) → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (δ c E : ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hδ0 : 0 < δ) (hδ2 : δ < Real.pi / 2)
    (hc : 0 < c)
    (hbound : ∀ p ∈ SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U,
      |F (SphereLib.Slepian.toSphere p.1 p.2) - c * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E) :
    symmDiff
        ({p : ℝ × ℝ | 0 ≤ F (SphereLib.Slepian.toSphere p.1 p.2)}
          ∩ (SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U))
        (SphereLib.Slepian.rotCell δ 1 U)
      ⊆ (SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U)
          ∩ {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E / c} := by
  intro p hp
  have hmem := Set.mem_symmDiff.mp hp
  refine Set.mem_inter ?_ ?_
  · rcases hmem with ⟨⟨_hX, hU'⟩, hn⟩ | ⟨hR1, _hn⟩
    · rcases (Set.mem_union _ _ _).mp hU' with h1 | h2
      · exact absurd h1 hn
      · exact Set.mem_union_right _ h2
    · exact Set.mem_union_left _ hR1
  · rcases hmem with ⟨⟨hX, hU'⟩, hn⟩ | ⟨hR1, hn⟩
    · rcases (Set.mem_union _ _ _).mp hU' with h1 | h2
      · exact absurd h1 hn
      · exact mem_band_south F U δ c E hU hδ0 hδ2 hc hbound p h2 hX
    · have hX : ¬ 0 ≤ F (SphereLib.Slepian.toSphere p.1 p.2) :=
        fun hh => hn ⟨hh, Set.mem_union_left _ hR1⟩
      exact mem_band_north F U δ c E hU hδ0 hδ2 hc hbound p hR1 (lt_of_not_ge hX)

/-- Main statement: the symmetric difference has area at most 4 * delta * (E / c). -/
theorem main (F : (Fin 3 → ℝ) → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (δ c E : ℝ)
    (hFc : Continuous F) (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c) (hE : 0 ≤ E)
    (hbound : ∀ p ∈ (SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U),
      |F (SphereLib.Slepian.toSphere p.1 p.2) - c * (U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E) :
    SphereLib.Slepian.regionArea
        (symmDiff
          ({p : ℝ × ℝ | 0 ≤ F (SphereLib.Slepian.toSphere p.1 p.2)}
            ∩ (SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U))
          (SphereLib.Slepian.rotCell δ 1 U))
      ≤ 4 * δ * (E / c) := by
  have hδ2 : δ < Real.pi / 2 := by linarith [Real.pi_pos, Real.pi_gt_three]
  have hX : MeasurableSet {p : ℝ × ℝ | 0 ≤ F (SphereLib.Slepian.toSphere p.1 p.2)} :=
    SphereLib.Internal.Region.C2DomainCellCondition.RegionMeasurability.main F hFc
  have hR1 : MeasurableSet (SphereLib.Slepian.rotCell δ 1 U) :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas δ 1
  have hR2 : MeasurableSet (SphereLib.Slepian.rotCell δ (-1) U) :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas δ (-1)
  have hB : MeasurableSet
      {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E / c} :=
    band_meas U (E / c)
  have hsub := symm_split F U δ c E hU hδ0 hδ2 hc hbound
  have hmono := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.regionArea_mono hsub
    ((hX.inter (hR1.union hR2)).symmDiff hR1) ((hR1.union hR2).inter hB)
  refine le_trans hmono ?_
  have hsplit :
      (SphereLib.Slepian.rotCell δ 1 U ∪ SphereLib.Slepian.rotCell δ (-1) U)
          ∩ {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E / c}
        = (SphereLib.Slepian.rotCell δ 1 U
            ∩ {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E / c})
          ∪ (SphereLib.Slepian.rotCell δ (-1) U
            ∩ {p : ℝ × ℝ | |(U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2| ≤ E / c}) :=
    Set.union_inter_distrib_right _ _ _
  rw [hsplit]
  have hule := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.regionArea_union_le _ _
    (hR1.inter hB) (hR2.inter hB)
  refine le_trans hule ?_
  have hh : 0 ≤ E / c := div_nonneg hE (le_of_lt hc)
  have hn := band_area_north_rot U hU δ (E / c) hδ0 hδ1 hh
  have hs := band_area_south_rot U hU δ (E / c) hδ0 hδ1 hh
  refine le_trans (add_le_add hn hs) ?_
  exact le_of_eq (by ring)


end SphereLib.Internal.Region.C2DomainCellCondition.BandCellAreaBound
