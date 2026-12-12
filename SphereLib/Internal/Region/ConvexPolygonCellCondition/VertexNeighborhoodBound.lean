import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_vertex of blueprint POLYCELLS2_pl_feet2_pf_cases2_fc_out -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound

-- POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_vertex
--
-- A point x = cos h • pgPt n v i s + sin h • pgNrm n v i with |h| < δ/2 and
-- 0 ≤ s ≤ pgLen n v i that lies in no cell of edge i is close to one of the two
-- ends of the edge: writing R = pgK n v * δ, L = pgLen n v i,
-- C = pgCount n v δ R i = ⌊(L - 2R)/δ⌋ and st = pgStart n v δ R σ i = (L - C δ)/2 + σ i,
-- the cells of edge i cover exactly the arclengths [st, st + C δ) (fc_cell), so
-- s < st or st + C δ ≤ s.  Since L - C δ ≤ 2R + δ and 0 ≤ σ i ≤ δ/4, this gives
-- s < R + 3δ/4 or L - s ≤ R + δ/2.  The foot lemma (fc_foot) then bounds the two
-- arccos distances by s + |h| and (L - s) + |h|, each < R + 5δ/4.  τ = 1 works.

-- pgPt n v i 0 = v i
theorem pgPt_zero (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    pgPt n v i 0 = v i := by
  simp [pgPt]

-- the far endpoint of edge i is the next vertex
theorem pgPt_end (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hp : pgPoly n v) (i : Fin (n + 3)) :
    pgPt n v i (pgLen n v i) = v (finRotate (n + 3) i) := by
  have huni : ∀ k : Fin (n + 3), v k ⬝ᵥ v k = 1 := hp.2.1
  have hturn : ∀ k : Fin (n + 3), 0 < Matrix.det ![v k, v (finRotate (n + 3) k),
      v (finRotate (n + 3) (finRotate (n + 3) k))] := hp.2.2.2.1
  have hne : crossProduct (v i) (v (finRotate (n + 3) i)) ≠ 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v i hturn
  have hcrosspos : 0 < crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i)) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne hne
  have hsq : crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i))
      = 1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2 := by
    rw [cross_dot_cross, huni i, huni (finRotate (n + 3) i),
      dotProduct_comm (v i) (v (finRotate (n + 3) i))]
    ring
  have hcsq : (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2 < 1 := by
    nlinarith [hcrosspos, hsq]
  have habs : |v i ⬝ᵥ v (finRotate (n + 3) i)| < 1 := by
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    nlinarith [hcsq]
  have hcneg : -1 ≤ v i ⬝ᵥ v (finRotate (n + 3) i) := (neg_lt_of_abs_lt habs).le
  have hc1 : v i ⬝ᵥ v (finRotate (n + 3) i) ≤ 1 := (lt_of_abs_lt habs).le
  have hcosL : Real.cos (pgLen n v i) = v i ⬝ᵥ v (finRotate (n + 3) i) := by
    show Real.cos (Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))) = v i ⬝ᵥ v (finRotate (n + 3) i)
    exact Real.cos_arccos hcneg hc1
  have hsinL : Real.sin (pgLen n v i) = Real.sqrt (1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2) := by
    show Real.sin (Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)))
      = Real.sqrt (1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2)
    exact Real.sin_arccos _
  have hsqrtne : Real.sqrt (1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2) ≠ 0 := by
    have h : (0:ℝ) < 1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2 := by nlinarith [hcsq]
    exact Real.sqrt_ne_zero'.mpr h
  have hcross : crossProduct (crossProduct (v i) (v (finRotate (n + 3) i))) (v i)
      = v (finRotate (n + 3) i) - (v i ⬝ᵥ v (finRotate (n + 3) i)) • v i := by
    rw [cross_cross_eq_smul_sub_smul, huni i, one_smul,
      dotProduct_comm (v (finRotate (n + 3) i)) (v i)]
  have hTng2 : pgTng n v i =
      (Real.sqrt (1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2))⁻¹ •
        (v (finRotate (n + 3) i) - (v i ⬝ᵥ v (finRotate (n + 3) i)) • v i) := by
    have h1 : pgTng n v i = crossProduct (pgNrm n v i) (v i) := rfl
    have h2 : pgNrm n v i =
        (Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
          crossProduct (v i) (v (finRotate (n + 3) i))))⁻¹ •
          crossProduct (v i) (v (finRotate (n + 3) i)) := rfl
    rw [h1, h2, SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame.pf_cross_smul_left, hsq, hcross]
  have hPt : ∀ t : ℝ, pgPt n v i t = Real.cos t • v i + Real.sin t • pgTng n v i := fun t => rfl
  show Real.cos (pgLen n v i) • v i + Real.sin (pgLen n v i) • pgTng n v i = v (finRotate (n + 3) i)
  rw [hcosL, hsinL, hTng2, ← mul_smul, mul_inv_cancel₀ hsqrtne, one_smul]
  exact add_sub_cancel _ _

-- if no k < C covers u in [kδ, (k+1)δ) then u < 0 or C δ ≤ u
theorem gap_exists (u δ : ℝ) (C : ℕ) (hδ : 0 < δ) (hu : 0 ≤ u) (huC : u < (C : ℝ) * δ) :
    ∃ k : ℕ, k < C ∧ (k : ℝ) * δ ≤ u ∧ u < ((k : ℝ) + 1) * δ := by
  induction C with
  | zero =>
    have : ((0:ℕ) : ℝ) * δ = 0 := by simp
    rw [this] at huC
    linarith
  | succ C ih =>
    rw [Nat.cast_succ] at huC
    by_cases h : u < (C : ℝ) * δ
    · obtain ⟨k, hk, hk1, hk2⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, hk1, hk2⟩
    · exact ⟨C, Nat.lt_succ_self C, le_of_not_gt h, huC⟩

theorem arith_gap (u δ : ℝ) (C : ℕ) (hδ : 0 < δ)
    (h : ∀ k : ℕ, k < C → ¬ ((k : ℝ) * δ ≤ u ∧ u < ((k : ℝ) + 1) * δ)) :
    u < 0 ∨ (C : ℝ) * δ ≤ u := by
  rcases lt_or_ge u 0 with hu | hu
  · exact Or.inl hu
  · by_contra hc
    have hC : u < (C : ℝ) * δ := lt_of_not_ge (fun hh => hc (Or.inr hh))
    obtain ⟨k, hk, hk1, hk2⟩ := gap_exists u δ C hδ hu hC
    exact h k hk ⟨hk1, hk2⟩

-- L - C δ ≤ 2R + δ for C = ⌊(L - 2R)/δ⌋
theorem count_gap (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (δ : ℝ)
    (hδ : 0 < δ) :
    pgLen n v i - ((pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) * δ ≤ 2 * (pgK n v * δ) + δ := by
  by_cases h : 2 * (pgK n v * δ) ≤ pgLen n v i
  · have hx0 : 0 ≤ (pgLen n v i - 2 * (pgK n v * δ)) / δ := div_nonneg (by linarith) (le_of_lt hδ)
    have hxx : (pgLen n v i - 2 * (pgK n v * δ)) / δ * δ = pgLen n v i - 2 * (pgK n v * δ) :=
      div_mul_cancel₀ _ (ne_of_gt hδ)
    have hle : ((pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) ≤ (pgLen n v i - 2 * (pgK n v * δ)) / δ := by
      show ((Nat.floor ((pgLen n v i - 2 * (pgK n v * δ)) / δ) : ℕ) : ℝ)
        ≤ (pgLen n v i - 2 * (pgK n v * δ)) / δ
      exact Nat.floor_le hx0
    have hlt : (pgLen n v i - 2 * (pgK n v * δ)) / δ < ((pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) + 1 := by
      show (pgLen n v i - 2 * (pgK n v * δ)) / δ
        < ((Nat.floor ((pgLen n v i - 2 * (pgK n v * δ)) / δ) : ℕ) : ℝ) + 1
      exact Nat.lt_floor_add_one _
    nlinarith [hle, hlt, hxx, hδ]
  · have hxlt : (pgLen n v i - 2 * (pgK n v * δ)) / δ < 1 := by
      have hnum : pgLen n v i - 2 * (pgK n v * δ) < 0 := by
        linarith [lt_of_not_ge h]
      have : (pgLen n v i - 2 * (pgK n v * δ)) / δ < 0 :=
        div_neg_of_neg_of_pos hnum hδ
      linarith
    have hC0 : pgCount n v δ (pgK n v * δ) i = 0 := by
      show Nat.floor ((pgLen n v i - 2 * (pgK n v * δ)) / δ) = 0
      exact Nat.floor_eq_zero.mpr hxlt
    rw [hC0]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    linarith

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (s h θ φ : ℝ),
      0 < δ → δ < τ → pgShift n δ σ →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ / 2 →
      SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i →
      (∀ k, k < pgCount n v δ (pgK n v * δ) i → (θ, φ) ∉ pgCell n v δ (pgK n v * δ) σ i k) →
      Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ) < pgK n v * δ + 5 / 4 * δ ∨
        Real.arccos (v (finRotate (n + 3) i) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) <
          pgK n v * δ + 5 / 4 * δ := by
  intro n v hp
  refine ⟨(1:ℝ), by norm_num, ?_⟩
  intro δ σ i s h θ φ hδ hδ1 hsh hs0 hsL hh hxy hno
  have hσ0 : 0 ≤ σ i := (hsh i).1
  have hσ1 : σ i ≤ δ / 4 := (hsh i).2
  have hh1 : |h| < 1 := by linarith
  have hK : 0 ≤ pgK n v := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.pgK_nonneg n v
  -- Step 1: the point is outside the covered arclengths [st, st + C δ)
  have hgap : ∀ k : ℕ, k < pgCount n v δ (pgK n v * δ) i →
      ¬ ((k : ℝ) * δ ≤ s - pgStart n v δ (pgK n v * δ) σ i ∧
         s - pgStart n v δ (pgK n v * δ) σ i < ((k : ℝ) + 1) * δ) := by
    intro k hk hcc
    have hk1 : ((k : ℝ) + 1 / 2) * δ = (k : ℝ) * δ + δ / 2 := by ring
    have hk2 : ((k : ℝ) + 1) * δ = (k : ℝ) * δ + δ := by ring
    have hlow : -(δ / 2) ≤ s - (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ) := by
      rw [hk1]
      linarith
    have hup : s - (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ) < δ / 2 := by
      rw [hk2] at hcc
      rw [hk1]
      linarith
    have hck : |s - (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ)| < 1 := by
      have : |s - (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 :=
        abs_le.mpr ⟨hlow, hup.le⟩
      linarith
    have hcf := SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates.main
      n v hp δ (pgK n v * δ) σ i k s h θ φ hδ (by linarith) hh1 hck hxy
    have hmem : (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k :=
      hcf.2 ⟨hlow, hup, by linarith⟩
    exact hno k hk hmem
  have hurl : s - pgStart n v δ (pgK n v * δ) σ i < 0 ∨
      (pgCount n v δ (pgK n v * δ) i : ℝ) * δ ≤ s - pgStart n v δ (pgK n v * δ) σ i :=
    arith_gap (s - pgStart n v δ (pgK n v * δ) σ i) δ (pgCount n v δ (pgK n v * δ) i) hδ hgap
  have hM : pgLen n v i - ((pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) * δ ≤ 2 * (pgK n v * δ) + δ :=
    count_gap n v i δ hδ
  have hstart : pgStart n v δ (pgK n v * δ) σ i
      = (pgLen n v i - ((pgCount n v δ (pgK n v * δ) i : ℕ) : ℝ) * δ) / 2 + σ i := rfl
  -- Step 2: near one of the two ends
  rcases hurl with hA | hB
  · -- s < start
    have hs1 : s < pgK n v * δ + 3 / 4 * δ := by
      rw [hstart] at hA
      nlinarith [hM, hσ1, hA, hδ]
    have hfoot0 : Real.arccos
        (pgPt n v i 0 ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i)) ≤ s + |h| := by
      have hft := SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound.main
        n v hp i s h 0
      rw [sub_zero, abs_of_nonneg hs0] at hft
      exact hft
    have hkey : Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ s + |h| := by
      rw [hxy, ← pgPt_zero n v i]
      exact hfoot0
    left
    linarith
  · -- start + C δ ≤ s
    have hL2 : pgLen n v i - s ≤ pgK n v * δ + δ / 2 := by
      rw [hstart] at hB
      nlinarith [hM, hσ0, hsL, hδ]
    have hfootL : Real.arccos
        (pgPt n v i (pgLen n v i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i))
        ≤ pgLen n v i - s + |h| := by
      have hft := SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound.main
        n v hp i s h (pgLen n v i)
      rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ pgLen n v i - s)] at hft
      exact hft
    have hkey : Real.arccos (v (finRotate (n + 3) i) ⬝ᵥ SphereLib.Slepian.toSphere θ φ)
        ≤ pgLen n v i - s + |h| := by
      rw [hxy, ← pgPt_end n v hp i]
      exact hfootL
    right
    linarith


end SphereLib.Internal.Region.ConvexPolygonCellCondition.VertexNeighborhoodBound
