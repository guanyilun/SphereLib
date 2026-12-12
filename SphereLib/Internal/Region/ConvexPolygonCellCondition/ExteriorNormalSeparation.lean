import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
import SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentNormalDecomposition
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_rest of blueprint POLYCELLS2_pl_feet2_pf_cases2_fc_out -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.ExteriorNormalSeparation

-- helpers for POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_rest

theorem nrm_nonneg_of_om (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))])
    (i : Fin (n + 3)) (x : Fin 3 → ℝ)
    (hx : ∀ j : Fin (n + 3), 0 ≤ Matrix.det ![v j, v (finRotate (n + 3) j), x]) :
    0 ≤ pgNrm n v i ⬝ᵥ x := by
  have hne : crossProduct (v i) (v (finRotate (n + 3) i)) ≠ 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v i hturn
  have hsq : 0 < crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i)) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne hne
  have hpos : 0 < (Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i))))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hsq)
  have hpg := SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_dot n v i x
  rw [hpg]
  exact mul_nonneg (le_of_lt hpos) (hx i)

theorem nrm_neg_of_not_om (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))])
    (y : Fin 3 → ℝ)
    (hy : ¬ ∀ j : Fin (n + 3), 0 ≤ Matrix.det ![v j, v (finRotate (n + 3) j), y]) :
    ∃ j : Fin (n + 3), pgNrm n v j ⬝ᵥ y < 0 := by
  obtain ⟨m, hm⟩ := not_forall.mp hy
  have hlt : Matrix.det ![v m, v (finRotate (n + 3) m), y] < 0 := lt_of_not_ge hm
  have hne : crossProduct (v m) (v (finRotate (n + 3) m)) ≠ 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v m hturn
  have hsq : 0 < crossProduct (v m) (v (finRotate (n + 3) m)) ⬝ᵥ
      crossProduct (v m) (v (finRotate (n + 3) m)) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne hne
  have hpos : 0 < (Real.sqrt (crossProduct (v m) (v (finRotate (n + 3) m)) ⬝ᵥ
      crossProduct (v m) (v (finRotate (n + 3) m))))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hsq)
  have hpg := SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_dot n v m y
  refine ⟨m, ?_⟩
  rw [hpg]
  exact mul_neg_of_pos_of_neg hpos hlt

theorem nrm_diff_le (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))])
    (i : Fin (n + 3)) (x y : Fin 3 → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hchord : Real.sqrt ((x - y) ⬝ᵥ (x - y)) ≤ d) :
    |pgNrm n v i ⬝ᵥ x - pgNrm n v i ⬝ᵥ y| ≤ d := by
  have hne : crossProduct (v i) (v (finRotate (n + 3) i)) ≠ 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v i hturn
  have hN : pgNrm n v i ⬝ᵥ pgNrm n v i = 1 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_self n v i hne
  have hch : |(x - y) ⬝ᵥ pgNrm n v i| ≤ d :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.dot_chord_le x y
      (pgNrm n v i) d hd hN hchord
  have key : (x - y) ⬝ᵥ pgNrm n v i = pgNrm n v i ⬝ᵥ x - pgNrm n v i ⬝ᵥ y := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_sub_left x y (pgNrm n v i),
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm x (pgNrm n v i),
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm y (pgNrm n v i)]
  rw [key] at hch
  exact hch

theorem vb1 (δ : ℝ) (h : 0 ≤ δ) : (3 / 4 : ℝ) * δ + 12 / 23 * δ + 1 / 2 * δ ≤ 2 * δ := by
  have hc : ((3 / 4 : ℝ) + 12 / 23 + 1 / 2) ≤ 2 := by norm_num
  have hm := mul_le_mul_of_nonneg_right hc h
  have he : ((3 / 4 : ℝ) + 12 / 23 + 1 / 2) * δ = (3 / 4 : ℝ) * δ + 12 / 23 * δ + 1 / 2 * δ := by
    ring
  linarith

theorem vb2 (δ : ℝ) (h : 0 ≤ δ) : (1 / 2 : ℝ) * δ + 12 / 23 * δ + 1 / 2 * δ ≤ 2 * δ := by
  have hc : ((1 / 2 : ℝ) + 12 / 23 + 1 / 2) ≤ 2 := by norm_num
  have hm := mul_le_mul_of_nonneg_right hc h
  have he : ((1 / 2 : ℝ) + 12 / 23 + 1 / 2) * δ = (1 / 2 : ℝ) * δ + 12 / 23 * δ + 1 / 2 * δ := by
    ring
  linarith

theorem fb (d : ℝ) (h : 0 ≤ d) : (11 / 10 : ℝ) * d + 24 / 23 * d ≤ 3 * d := by
  have hc : ((11 / 10 : ℝ) + 24 / 23) ≤ 3 := by norm_num
  have hm := mul_le_mul_of_nonneg_right hc h
  have he : ((11 / 10 : ℝ) + 24 / 23) * d = (11 / 10 : ℝ) * d + 24 / 23 * d := by ring
  linarith

theorem dfrac (δ : ℝ) (h : δ ≤ 1 / 10) : (1 / 2 : ℝ) * δ + 16 / 23 * δ ≤ 1 := by
  linarith

theorem cast_succ (k : ℕ) : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
  push_cast; ring

theorem h123 (d δ : ℝ) (hd : 0 ≤ d) (hδ : 0 < δ) (hdlt : d < δ / 2) :
    (24 / 23 : ℝ) * d ≤ 12 / 23 * δ := by
  have t1 : (24 / 23 : ℝ) * d ≤ 24 / 23 * (δ / 2) :=
    mul_le_mul_of_nonneg_left (le_of_lt hdlt) (by norm_num)
  have t2 : (24 / 23 : ℝ) * (δ / 2) = 12 / 23 * δ := by ring
  linarith

theorem h323 (d δ : ℝ) (hd : 0 ≤ d) (hδ : 0 < δ) (hdlt : d < δ / 2) :
    (32 / 23 : ℝ) * d ≤ 16 / 23 * δ := by
  have t1 : (32 / 23 : ℝ) * d ≤ 32 / 23 * (δ / 2) :=
    mul_le_mul_of_nonneg_left (le_of_lt hdlt) (by norm_num)
  have t2 : (32 / 23 : ℝ) * (δ / 2) = 16 / 23 * δ := by ring
  linarith

theorem halfmul (δ : ℝ) : (δ / 2 : ℝ) = (1 / 2 : ℝ) * δ := by
  ring

theorem main :
(∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ (θ φ : ℝ) (i : Fin (n + 3)), (θ, φ) ∈ pgOmega n v →
      (∀ e, pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ pgNrm n v e ⬝ᵥ SphereLib.Slepian.toSphere θ φ) → pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ < τ →
      ∃ s h : ℝ, 0 ≤ s ∧ s ≤ pgLen n v i ∧ 0 ≤ h ∧ Real.sin h = pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧ h ≤ Real.pi / 2 ∧
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (s h θ φ : ℝ), 0 < δ → δ < τ → pgShift n δ σ →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ / 2 →
      SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i →
      (∀ k, k < pgCount n v δ (pgK n v * δ) i → (θ, φ) ∉ pgCell n v δ (pgK n v * δ) σ i k) →
      Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ) < pgK n v * δ + 5 / 4 * δ ∨
        Real.arccos (v (finRotate (n + 3) i) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) < pgK n v * δ + 5 / 4 * δ) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
  ∀ θ φ θ' φ' : ℝ, (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
  ∃ i, 0 ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧
    pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') →
(∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v) →
(∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v →
∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ) (θ φ : ℝ), 0 < δ →
  (θ, φ) ∈ pgCell n v δ R σ i k →
  ∃ s h : ℝ, |s - (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 ∧ |h| < δ ∧
    SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) →
(∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h t : ℝ),
  Real.arccos (pgPt n v j t ⬝ᵥ (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j)) ≤ |s - t| + |h|) →
(∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h s' h' : ℝ), |s - s'| ≤ 1 → |h| ≤ 1 / 4 → |h'| ≤ 1 / 4 →
  |s - s'| ≤ 11 / 10 * Real.arccos ((Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) ⬝ᵥ (Real.cos h' • pgPt n v j s' + Real.sin h' • pgNrm n v j))) →
(∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (j : Fin (n + 3)) (k : ℕ) (s h θ φ : ℝ), 0 < δ → δ < 1 →
  |h| < 1 → |s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)| < 1 →
  SphereLib.Slepian.toSphere θ φ = (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) →
  ((θ, φ) ∈ pgCell n v δ R σ j k ↔
    (-(δ / 2) ≤ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) ∧ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2 ∧ |h| < δ))) →
∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v →
∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ →
∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
  SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
  ¬ (∃ i, (θ, φ) ∈ pgExc n v δ (pgK n v * δ) σ i ∧ (θ', φ') ∈ pgExc n v δ (pgK n v * δ) σ i) →
  (∀ i k, k < pgCount n v δ (pgK n v * δ) i → (θ, φ) ∉ pgCell n v δ (pgK n v * δ) σ i k) →
  ∃ i k, k ≤ pgCount n v δ (pgK n v * δ) i ∧
    Real.arccos (pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ'
  := by
  intro hfo hfv hcr hfr hcf hff hfl hct n v hpoly hcore
  have huni : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1 := hpoly.2.1
  have hturn : ∀ i : Fin (n + 3),
      0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))] :=
    hpoly.2.2.2.1
  have hfrAll : plFrame n v := hfr n v hpoly
  obtain ⟨τc, hτc0, hcoreAll⟩ := hcore
  obtain ⟨τ1, hτ10, hfoAll⟩ := hfo n v hpoly
  refine ⟨min (min τc τ1) (1 / 10), lt_min (lt_min hτc0 hτ10) (by norm_num), ?_⟩
  intro δ hδ0 hδlt σ hσ θ φ θ' φ' hθ0 hθπ hθ'0 hθ'π hxΩ hyΩ hdists hNoshared hxNocell
  have hδτ : δ < τc := lt_of_lt_of_le hδlt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδτ1 : δ < τ1 := lt_of_lt_of_le hδlt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδle : δ ≤ 1 / 10 := le_of_lt (lt_of_lt_of_le hδlt (min_le_right _ _))
  have hδ1 : δ < 1 := lt_of_le_of_lt hδle (by norm_num)
  set x := SphereLib.Slepian.toSphere θ φ
  set y := SphereLib.Slepian.toSphere θ' φ'
  set d := SphereLib.Slepian.sphereDist θ φ θ' φ'
  have hxx : x ⬝ᵥ x = 1 := SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ φ
  have hyy : y ⬝ᵥ y = 1 := SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ' φ'
  have hddot : d = Real.arccos (x ⬝ᵥ y) := by
    show SphereLib.Slepian.sphereDist θ φ θ' φ' = Real.arccos (x ⬝ᵥ y)
    rw [show x ⬝ᵥ y = SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' from rfl]
    exact SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot θ φ θ' φ'
  have hd0 : 0 ≤ d := by
    rw [hddot]
    exact Real.arccos_nonneg _
  have hdbd : d ≤ 1 / 20 := by linarith
  have hdm : |x ⬝ᵥ y| ≤ 1 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_abs_le_one x y hxx hyy
  have hdchord : Real.sqrt ((x - y) ⬝ᵥ (x - y)) ≤ d := by
    show Real.sqrt ((SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') ⬝ᵥ
        (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')) ≤
      SphereLib.Slepian.sphereDist θ φ θ' φ'
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.chord_le_arc θ φ θ' φ'
  have hdcong : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 → |(x - y) ⬝ᵥ w| ≤ d := by
    intro w hw
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.dot_chord_le
      x y w d hd0 hw hdchord
  have hndiff : ∀ a : Fin (n + 3), |pgNrm n v a ⬝ᵥ x - pgNrm n v a ⬝ᵥ y| ≤ d := by
    intro a
    have hne : crossProduct (v a) (v (finRotate (n + 3) a)) ≠ 0 :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v a hturn
    have hna : pgNrm n v a ⬝ᵥ pgNrm n v a = 1 :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_self n v a hne
    have h1 : (x - y) ⬝ᵥ pgNrm n v a = x ⬝ᵥ pgNrm n v a - y ⬝ᵥ pgNrm n v a :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_sub_left x y (pgNrm n v a)
    have h2 : pgNrm n v a ⬝ᵥ x = x ⬝ᵥ pgNrm n v a :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm (pgNrm n v a) x
    have h3 : pgNrm n v a ⬝ᵥ y = y ⬝ᵥ pgNrm n v a :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm (pgNrm n v a) y
    rw [h2, h3, ← h1]
    exact hdcong (pgNrm n v a) hna
  -- every edge has 0 ≤ N·x since x ∈ pgOmega
  have hxall : ∀ j : Fin (n + 3), 0 ≤ pgNrm n v j ⬝ᵥ x := by
    intro j
    have himem : 0 ≤ Matrix.det ![v j, v (finRotate (n + 3) j),
        SphereLib.Slepian.toSphere θ φ] :=
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_om n v (θ, φ)).mp hxΩ j
    have hne : crossProduct (v j) (v (finRotate (n + 3) j)) ≠ 0 :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v j hturn
    have hsq : 0 < crossProduct (v j) (v (finRotate (n + 3) j)) ⬝ᵥ
        crossProduct (v j) (v (finRotate (n + 3) j)) :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne hne
    have hsq2 : 0 < Real.sqrt (crossProduct (v j) (v (finRotate (n + 3) j)) ⬝ᵥ
        crossProduct (v j) (v (finRotate (n + 3) j))) := Real.sqrt_pos.mpr hsq
    have h := SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_dot n v j x
    rw [h]
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hsq2)) ?_
    exact himem
  -- some edge pairs negatively with y since y ∉ pgOmega
  have hyout : ∃ l : Fin (n + 3), pgNrm n v l ⬝ᵥ y < 0 := by
    have hnot : ¬ ∀ j : Fin (n + 3), 0 ≤ Matrix.det ![v j, v (finRotate (n + 3) j),
        SphereLib.Slepian.toSphere θ' φ'] := by
      intro hh
      exact hyΩ ((SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_om n v (θ', φ')).mpr hh)
    push_neg at hnot
    obtain ⟨l, hl⟩ := hnot
    refine ⟨l, ?_⟩
    have hne : crossProduct (v l) (v (finRotate (n + 3) l)) ≠ 0 :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v l hturn
    have hsq : 0 < crossProduct (v l) (v (finRotate (n + 3) l)) ⬝ᵥ
        crossProduct (v l) (v (finRotate (n + 3) l)) :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne hne
    have hsq2 : 0 < Real.sqrt (crossProduct (v l) (v (finRotate (n + 3) l)) ⬝ᵥ
        crossProduct (v l) (v (finRotate (n + 3) l))) := Real.sqrt_pos.mpr hsq
    have h := SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_dot n v l y
    rw [h]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hsq2) hl
  -- the minimal normal: 0 ≤ N_i·x ≤ d
  obtain ⟨e0, he0⟩ := hcr n v hpoly θ φ θ' φ' hxΩ hyΩ
  haveI hnon : Nonempty (Fin (n + 3)) := ⟨e0⟩
  obtain ⟨i, himin⟩ := Finite.exists_min (fun e : Fin (n + 3) => pgNrm n v e ⬝ᵥ x)
  have hminall : ∀ e : Fin (n + 3), pgNrm n v i ⬝ᵥ x ≤ pgNrm n v e ⬝ᵥ x := himin
  have hix0 : 0 ≤ pgNrm n v i ⬝ᵥ x := hxall i
  have hixd : pgNrm n v i ⬝ᵥ x ≤ d := le_trans (hminall e0) he0.2
  -- fo_near: foot s and height h0
  obtain ⟨s, h0, hs0, hslen, hh0, hsin, hhpi, hxrep⟩ :=
    hfoAll θ φ i hxΩ hminall (by linarith)
  have hxrep' : x = Real.cos h0 • pgPt n v i s + Real.sin h0 • pgNrm n v i := hxrep
  have hixsmall : |pgNrm n v i ⬝ᵥ x| ≤ 23 / 48 := by
    rw [abs_of_nonneg hix0]
    linarith
  have harcx : |Real.arcsin (pgNrm n v i ⬝ᵥ x)| ≤ 24 / 23 * |pgNrm n v i ⬝ᵥ x| :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.abs_arcsin_le_2423
      (pgNrm n v i ⬝ᵥ x) hixsmall
  have hh0eq : Real.arcsin (pgNrm n v i ⬝ᵥ x) = h0 := by
    rw [← hsin]
    exact Real.arcsin_sin (by linarith) hhpi
  have hh0b : |h0| ≤ 24 / 23 * d := by
    have key : |h0| = |Real.arcsin (pgNrm n v i ⬝ᵥ x)| := by rw [hh0eq]
    rw [key]
    rw [abs_of_nonneg hix0] at harcx
    linarith
  have hh0δ : |h0| < δ := by linarith
  have hh01 : |h0| < 1 := lt_of_lt_of_le hh0δ (le_of_lt hδ1)
  -- Step 3: s is outside the covered arclength interval
  have hgap : ∀ k : ℕ, k < pgCount n v δ (pgK n v * δ) i →
      ¬ ((k : ℝ) * δ ≤ s - pgStart n v δ (pgK n v * δ) σ i ∧
        s - pgStart n v δ (pgK n v * δ) σ i < ((k : ℝ) + 1) * δ) := by
    intro k hk hsub
    have hmid : -(δ / 2) ≤ s - (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ) ∧
        s - (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ) < δ / 2 := by
      constructor <;> linarith
    have habsC : |s - (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hcell : (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k := by
      have hiff := hct n v hpoly δ (pgK n v * δ) σ i k s h0 θ φ hδ0 hδ1 hh01 habsC hxrep
      exact hiff.mpr ⟨hmid.1, hmid.2, hh0δ⟩
    exact hxNocell i k hk hcell
  obtain hsrange := SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound.arith_gap
    (s - pgStart n v δ (pgK n v * δ) σ i) δ (pgCount n v δ (pgK n v * δ) i) hδ0 hgap
  -- Step 4: a vertex a with arccos (v a · x) < K δ + 2δ
  have hcount : pgLen n v i - ((pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) * δ ≤
      2 * (pgK n v * δ) + δ :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound.count_gap n v i δ hδ0
  have hσi : σ i ≤ δ / 4 := (hσ i).2
  have hstart : pgStart n v δ (pgK n v * δ) σ i =
      (pgLen n v i - ((pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) * δ) / 2 + σ i := rfl
  have hstep4 : ∃ a : Fin (n + 3), Real.arccos (v a ⬝ᵥ x) + d < pgK n v * δ + 2 * δ := by
    rcases hsrange with hleft | hright
    · refine ⟨i, ?_⟩
      have hfoot := hff n v hpoly i s h0 0
      have hpt0 : pgPt n v i 0 = v i :=
        SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound.pgPt_zero n v i
      have h2 : Real.arccos (pgPt n v i 0 ⬝ᵥ x) ≤ |s - 0| + |h0| := by
        have h2' : Real.arccos (pgPt n v i 0 ⬝ᵥ (Real.cos h0 • pgPt n v i s +
            Real.sin h0 • pgNrm n v i)) ≤ |s - 0| + |h0| := hfoot
        rw [← hxrep'] at h2'
        exact h2'
      rw [hpt0] at h2
      have hsabs : |s - 0| = s := by rw [sub_zero, abs_of_nonneg hs0]
      rw [hsabs] at h2
      have hst : s < pgK n v * δ + 3 / 4 * δ := by
        have hC : pgStart n v δ (pgK n v * δ) σ i ≤ pgK n v * δ + 3 / 4 * δ := by
          rw [hstart]
          linarith
        linarith
      linarith
    · refine ⟨finRotate (n + 3) i, ?_⟩
      have hptL : pgPt n v i (pgLen n v i) = v (finRotate (n + 3) i) :=
        SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound.pgPt_end n v hpoly i
      have hfoot := hff n v hpoly i s h0 (pgLen n v i)
      have h2 : Real.arccos (pgPt n v i (pgLen n v i) ⬝ᵥ x) ≤ |s - pgLen n v i| + |h0| := by
        have h2' : Real.arccos (pgPt n v i (pgLen n v i) ⬝ᵥ (Real.cos h0 • pgPt n v i s +
            Real.sin h0 • pgNrm n v i)) ≤ |s - pgLen n v i| + |h0| := hfoot
        rw [← hxrep'] at h2'
        exact h2'
      rw [hptL] at h2
      have hsabs : |s - pgLen n v i| = pgLen n v i - s := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [hsabs] at h2
      have hgap2 : pgLen n v i - s ≤ pgK n v * δ + δ / 2 := by
        have hC : (pgLen n v i - ((pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) * δ) / 2 + σ i +
            ((pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) * δ ≤ s := by
          rw [← hstart]
          linarith
        have hσ0 : 0 ≤ σ i := (hσ i).1
        linarith
      linarith
  obtain ⟨a, hball⟩ := hstep4
  have hballx' : Real.arccos (v a ⬝ᵥ x) < pgK n v * δ + 2 * δ := by linarith
  -- x lies in the exception of vertex a
  have hxexc : (θ, φ) ∈ pgExc n v δ (pgK n v * δ) σ a := by
    refine Set.mem_sdiff_of_mem ?_ ?_
    · show Real.arccos (v a ⬝ᵥ SphereLib.Slepian.toSphere θ φ) < pgK n v * δ + 2 * δ
      exact hballx'
    · intro hin
      simp only [Set.mem_iUnion] at hin
      obtain ⟨j, k, hk, hcell⟩ := hin
      exact hxNocell j k hk hcell
  -- Step 5: y is inside the ball of vertex a
  have hayy : Real.arccos (v a ⬝ᵥ y) ≤ Real.arccos (v a ⬝ᵥ x) + d := by
    have h1 : Real.arccos (v a ⬝ᵥ y) ≤ Real.arccos (v a ⬝ᵥ x) + Real.arccos (x ⬝ᵥ y) :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle (v a) y x
        (huni a) hyy hxx
    rw [← hddot] at h1
    exact h1
  have hbally : Real.arccos (v a ⬝ᵥ y) < pgK n v * δ + 2 * δ := lt_of_le_of_lt hayy hball
  have hyexc : ¬ (θ', φ') ∈ pgExc n v δ (pgK n v * δ) σ a := by
    intro hh
    exact hNoshared ⟨a, hxexc, hh⟩
  have hyU : (θ', φ') ∈ ⋃ (j : Fin (n + 3)) (k : ℕ) (_ : k < pgCount n v δ (pgK n v * δ) j),
      pgCell n v δ (pgK n v * δ) σ j k := by
    by_contra hc
    refine hyexc (Set.mem_sdiff_of_mem ?_ hc)
    show Real.arccos (v a ⬝ᵥ SphereLib.Slepian.toSphere θ' φ') < pgK n v * δ + 2 * δ
    exact hbally
  simp only [Set.mem_iUnion] at hyU
  obtain ⟨j, k, hk, hycell⟩ := hyU
  -- Step 6: normals at edge j
  obtain ⟨l, hl⟩ := hyout
  have hjy : pgNrm n v j ⬝ᵥ y < 0 := by
    by_cases hij : l = j
    · rw [← hij]
      exact hl
    · have hlt := hcoreAll δ hδ0 hδτ σ hσ j k hk θ' φ' hycell l hij
      linarith
  have hjy0 : pgNrm n v j ⬝ᵥ y ≤ 0 := le_of_lt hjy
  have hjx0 : 0 ≤ pgNrm n v j ⬝ᵥ x := hxall j
  have hjxd : pgNrm n v j ⬝ᵥ x ≤ d := by
    have hnn : pgNrm n v j ⬝ᵥ x - pgNrm n v j ⬝ᵥ y ≤ |pgNrm n v j ⬝ᵥ x - pgNrm n v j ⬝ᵥ y| :=
      le_abs_self _
    have := hndiff j
    linarith
  -- Step 7: decompose x in the frame of edge j at s'
  obtain ⟨s', h', hs'C, hh', hydec⟩ := hcf n v hpoly hfrAll δ (pgK n v * δ) σ j k θ' φ' hδ0 hycell
  have hydec' : y = Real.cos h' • pgPt n v j s' + Real.sin h' • pgNrm n v j := hydec
  have hfdots := SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates.fcs_frame_dots
    n v huni hturn j
  have hptpt : pgPt n v j s' ⬝ᵥ pgPt n v j s' = 1 := by
    have h := (hfdots s' s' s').1
    rw [sub_self, Real.cos_zero] at h
    exact h
  have hptN : pgPt n v j s' ⬝ᵥ pgNrm n v j = 0 := (hfdots s' s' s').2.2.1
  have hdirN : (-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ pgNrm n v j = 0 :=
    (hfdots s' s' s').2.2.2.1
  have hdirpt : (-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ pgPt n v j s' = 0 := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm]
    have h := (hfdots s' s' s').2.1
    rw [sub_self, Real.sin_zero] at h
    exact h
  have hdirsq : (-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ
      (-Real.sin s' • v j + Real.cos s' • pgTng n v j) = 1 := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.dot_smul_add]
    have hTT : pgTng n v j ⬝ᵥ pgTng n v j = 1 := by
      rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.tt_eq_nn n v huni j]
      exact SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_self n v j
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v j hturn)
    have hVT : v j ⬝ᵥ pgTng n v j = 0 :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.v_dot_cross_t n v j
    have hTV : pgTng n v j ⬝ᵥ v j = 0 :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.cross_t_dot_zero n v j
    rw [huni j, hTT, hVT, hTV]
    nlinarith only [Real.sin_sq_add_cos_sq s']
  have hpy : pgPt n v j s' ⬝ᵥ y = Real.cos h' := by
    rw [hydec', SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm,
      SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentNormalDecomposition.dot_as]
    rw [hptpt,
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm (pgNrm n v j) (pgPt n v j s'),
      hptN]
    ring
  have hdiry : (-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ y = 0 := by
    rw [hydec', SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentNormalDecomposition.dot_sa,
      hdirpt, hdirN]
    ring
  have hpc : pgPt n v j s' ⬝ᵥ x - pgPt n v j s' ⬝ᵥ y = pgPt n v j s' ⬝ᵥ (x - y) :=
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_sub_right (pgPt n v j s') x y).symm
  have hpcd : |pgPt n v j s' ⬝ᵥ (x - y)| ≤ d := by
    have h1 : (x - y) ⬝ᵥ pgPt n v j s' = pgPt n v j s' ⬝ᵥ (x - y) :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm (x - y) (pgPt n v j s')
    rw [← h1]
    exact hdcong (pgPt n v j s') hptpt
  have ha34 : 3 / 4 ≤ pgPt n v j s' ⬝ᵥ x := by
    have hcos : 1 - h' ^ 2 / 2 ≤ Real.cos h' :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.cos_ge_one_sub_half_sq h'
    have hlt : -δ < h' ∧ h' < δ := abs_lt.mp hh'
    have hs' : h' ^ 2 ≤ δ ^ 2 := by nlinarith only [hlt.1, hlt.2, hδ0]
    nlinarith only [hcos, hs', hpy, hpc, neg_le_of_abs_le hpcd, hδ0, hδle, hdbd]
  have hdirkey : (-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ x =
      (x - y) ⬝ᵥ (-Real.sin s' • v j + Real.cos s' • pgTng n v j) := by
    have h1 := hdiry
    have h2 : (x - y) ⬝ᵥ (-Real.sin s' • v j + Real.cos s' • pgTng n v j)
        = x ⬝ᵥ (-Real.sin s' • v j + Real.cos s' • pgTng n v j)
          - y ⬝ᵥ (-Real.sin s' • v j + Real.cos s' • pgTng n v j) :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_sub_left x y
        (-Real.sin s' • v j + Real.cos s' • pgTng n v j)
    have h3 : x ⬝ᵥ (-Real.sin s' • v j + Real.cos s' • pgTng n v j)
        = (-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ x :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm x
        (-Real.sin s' • v j + Real.cos s' • pgTng n v j)
    have h4 : y ⬝ᵥ (-Real.sin s' • v j + Real.cos s' • pgTng n v j)
        = (-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ y :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm y
        (-Real.sin s' • v j + Real.cos s' • pgTng n v j)
    rw [h2, h3, h4, h1]
    ring
  have hdird : |(-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ x| ≤ d := by
    rw [hdirkey]
    exact hdcong (-Real.sin s' • v j + Real.cos s' • pgTng n v j) hdirsq
  have hbb : |(-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ x| ≤ 1 / 20 := by linarith
  have hcc : |pgNrm n v j ⬝ᵥ x| ≤ 1 / 20 := by
    rw [abs_of_nonneg hjx0]
    linarith
  obtain ⟨t', hx', hrep2, hhx, htx⟩ :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.y_decomp n v huni hturn
      hfrAll j s' x hxx (pgPt n v j s' ⬝ᵥ x)
      ((-Real.sin s' • v j + Real.cos s' • pgTng n v j) ⬝ᵥ x) (pgNrm n v j ⬝ᵥ x)
      rfl rfl rfl ha34 hbb hcc
  have hxb : |hx'| ≤ 24 / 23 * d := by
    rw [abs_of_nonneg hjx0] at hhx
    linarith only [hhx, hjxd]
  have htb : |t'| ≤ 32 / 23 * d := by linarith only [htx, hdird]
  -- Step 8: fc_lon bounds |t'| by (11/10) d
  have hlon := hfl n v hpoly j (s' + t') hx' s' h'
    (by
      have h1 : (s' + t') - s' = t' := by ring
      rw [h1]
      have : |t'| ≤ 32 / 23 * d := htb
      linarith)
    (by linarith : |hx'| ≤ 1 / 4)
    (by linarith : |h'| ≤ 1 / 4)
  have harg : (Real.cos hx' • pgPt n v j (s' + t') + Real.sin hx' • pgNrm n v j) ⬝ᵥ
      (Real.cos h' • pgPt n v j s' + Real.sin h' • pgNrm n v j) = x ⬝ᵥ y := by
    rw [← hrep2, ← hydec']
  rw [harg, ← hddot] at hlon
  have hlon' : |t'| ≤ 11 / 10 * d := by
    have h2 := hlon
    have h1 : (s' + t') - s' = t' := by ring
    rw [h1] at h2
    exact h2
  -- Step 9: x misses cell (j,k), so it lies beyond a cell end
  have htri : |s' + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)|
      ≤ |s' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)| + |t'| := by
    have key : s' + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)
        = (s' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)) + t' := by ring
    rw [key]
    exact abs_add_le _ _
  have hxCj : |s' + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)| < 1 := by
    have hsum : |s' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)| + |t'| < 1 := by
      linarith only [hs'C, hlon', hδle, hdbd]
    linarith only [htri, hsum]
  have hx1 : |hx'| < 1 := by linarith only [hxb, hdbd]
  have hiffx := hct n v hpoly δ (pgK n v * δ) σ j k (s' + t') hx' θ φ hδ0 hδ1 hx1 hxCj hrep2
  have hnot : ¬(-(δ / 2) ≤ s' + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) ∧
      s' + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2 ∧ |hx'| < δ) := by
    intro hh
    exact hxNocell j k hk (hiffx.2 hh)
  have hxδ : |hx'| < δ := by linarith only [hxb, hdists, hδ0]
  have hout : s' + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) < -(δ / 2) ∨
      δ / 2 ≤ s' + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) := by
    by_contra hc
    push_neg at hc
    exact hnot ⟨hc.1, hc.2, hxδ⟩
  have hsC1 : -(δ / 2) ≤ s' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) ∧
      s' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) ≤ δ / 2 := abs_le.mp hs'C
  -- Step 10: the foot at a cell end is within 3 d
  rcases hout with houtL | houtR
  · -- x is below the lower cell end: k' = k
    refine ⟨j, k, Nat.le_of_lt hk, ?_⟩
    set T := pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ
    have ht'0 : t' ≤ 0 := by linarith only [houtL, hsC1.1]
    have hle1 : s' + t' - (T - δ / 2) ≤ 0 := by linarith only [houtL]
    have hle2 : -(s' + t' - (T - δ / 2)) ≤ -t' := by linarith only [hsC1.1]
    have hbt : |s' + t' - (T - δ / 2)| ≤ |t'| := by
      rw [abs_of_nonpos hle1, abs_of_nonpos ht'0]
      exact hle2
    have hfootj := hff n v hpoly j (s' + t') hx' (T - δ / 2)
    have hrew : Real.arccos (pgPt n v j (T - δ / 2) ⬝ᵥ x) ≤ |s' + t' - (T - δ / 2)| + |hx'| := by
      have h2 := hfootj
      rw [← hrep2] at h2
      exact h2
    have hfin : Real.arccos (pgPt n v j (T - δ / 2) ⬝ᵥ x) ≤ 3 * d := by
      linarith only [hrew, hbt, hxb, hlon', hd0]
    have hTeq : T - δ / 2 = pgStart n v δ (pgK n v * δ) σ j + (k : ℝ) * δ := by
      dsimp [T]
      ring
    rw [hTeq] at hfin
    exact hfin
  · -- x is above the upper cell end: k' = k + 1
    refine ⟨j, k + 1, Nat.succ_le_of_lt hk, ?_⟩
    set T := pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ
    have ht'0 : 0 ≤ t' := by linarith only [houtR, hsC1.2]
    have hle1 : 0 ≤ s' + t' - (T + δ / 2) := by linarith only [houtR]
    have hle2 : s' + t' - (T + δ / 2) ≤ t' := by linarith only [hsC1.2]
    have hbt : |s' + t' - (T + δ / 2)| ≤ |t'| := by
      rw [abs_of_nonneg hle1, abs_of_nonneg ht'0]
      exact hle2
    have hfootj := hff n v hpoly j (s' + t') hx' (T + δ / 2)
    have hrew : Real.arccos (pgPt n v j (T + δ / 2) ⬝ᵥ x) ≤ |s' + t' - (T + δ / 2)| + |hx'| := by
      have h2 := hfootj
      rw [← hrep2] at h2
      exact h2
    have hfin : Real.arccos (pgPt n v j (T + δ / 2) ⬝ᵥ x) ≤ 3 * d := by
      linarith only [hrew, hbt, hxb, hlon', hd0]
    have hTeq : T + δ / 2 = pgStart n v δ (pgK n v * δ) σ j + (((k + 1 : ℕ) : ℝ)) * δ := by
      dsimp [T]
      rw [Nat.cast_add_one]
      ring
    rw [hTeq] at hfin
    exact hfin


end SphereLib.Internal.Region.ConvexPolygonCellCondition.ExteriorNormalSeparation
