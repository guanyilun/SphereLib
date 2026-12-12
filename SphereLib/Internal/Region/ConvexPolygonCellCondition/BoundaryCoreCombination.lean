import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_assemble of blueprint POLYCELLS2_pl_core -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.BoundaryCoreCombination

-- POLYCELLS2_pl_core_pc_assemble : the assembly step of plCore.
--
-- Given the four decomposed facts (as hypotheses of the statement):
--   pc_frame  : every point of cell (i,k) is  p = cos h • pgPt i s + sin h • pgNrm i
--               with |s - (pgStart + (k+1/2)δ)| ≤ δ/2 and |h| < δ;
--   pc_range  : k < pgCount i  implies  (pgK-1)δ ≤ pgStart + kδ  and
--               pgStart + (k+1)δ ≤ pgLen i - (pgK-1)δ;
--   pc_adj    : for (pgK-1)δ ≤ s ≤ pgLen i - (pgK-1)δ and |h| < δ the own edge beats
--               both neighbouring edges (strictly);
--   pc_far    : for 0 ≤ s ≤ pgLen i and |h| < δ the own edge beats every other edge
--               except the two neighbours (strictly);
-- together with plFrame (every frame is a rotation, needed to invoke pc_frame),
-- conclude plCore: in every cell the own edge is the nearest edge with sign.
--
-- Glue: the cell arclength s lies in [pgStart + kδ, pgStart + (k+1)δ], hence in
-- [(pgK-1)δ, pgLen i - (pgK-1)δ] by pc_range, and 0 ≤ (pgK-1)δ gives 0 ≤ s ≤ pgLen i.
-- Then split on whether j is the previous edge, the next edge, or another edge.

-- 2 ≤ pgK n v (so 0 ≤ pgK n v - 1); copied from the judge-passed
-- POLYCELLS2_pl_disj2 source (SphereLib/Staging/lean_service/POLYCELLS2_pl_disj2.lean).
theorem pgK_ge_two (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : (2:ℝ) ≤ pgK n v := by
  have hterm : ∀ i : Fin (n + 3),
      (0:ℝ) ≤ 1 / Real.sin ((Real.pi - Real.arccos (pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ pgNrm n v i)) / 2) := by
    intro i
    set x := pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ pgNrm n v i
    have hx0 : 0 ≤ Real.arccos x := Real.arccos_nonneg x
    have hx1 : Real.arccos x ≤ Real.pi := Real.arccos_le_pi x
    have ht0 : 0 ≤ (Real.pi - Real.arccos x) / 2 := by nlinarith [Real.pi_pos]
    have ht1 : (Real.pi - Real.arccos x) / 2 ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hs : 0 ≤ Real.sin ((Real.pi - Real.arccos x) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht1
    exact one_div_nonneg.mpr hs
  have hsum : (0:ℝ) ≤ ∑ i : Fin (n + 3),
      1 / Real.sin ((Real.pi - Real.arccos (pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ pgNrm n v i)) / 2) :=
    Finset.sum_nonneg (fun i _ => hterm i)
  show (2:ℝ) ≤ 2 + ∑ i : Fin (n + 3),
      1 / Real.sin ((Real.pi - Real.arccos (pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ pgNrm n v i)) / 2)
  linarith

theorem main :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v →
      ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ) (θ φ : ℝ), 0 < δ →
        (θ, φ) ∈ pgCell n v δ R σ i k →
        ∃ s h : ℝ, |s - (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 ∧ |h| < δ ∧
          SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∀ (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ), 0 < δ → pgShift n δ σ →
        k < pgCount n v δ (pgK n v * δ) i →
        (pgK n v - 1) * δ ≤ pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ ∧
          pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1) * δ ≤ pgLen n v i - (pgK n v - 1) * δ) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i : Fin (n + 3)) (s h : ℝ),
        (pgK n v - 1) * δ ≤ s → s ≤ pgLen n v i - (pgK n v - 1) * δ → |h| < δ →
        pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
            pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) ∧
          pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
            pgNrm n v (finRotate (n + 3) i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i)) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i j : Fin (n + 3)) (s h : ℝ),
        j ≠ i → j ≠ (finRotate (n + 3)).symm i → j ≠ finRotate (n + 3) i →
        0 ≤ s → s ≤ pgLen n v i → |h| < δ →
        pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v j ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i)) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v := by
  intro hplframe hpcframe hpcrange hpcadj hpcfar n v hpoly
  -- the two strictness radii
  obtain ⟨τa, hτa0, hτa⟩ := hpcadj n v hpoly
  obtain ⟨τf, hτf0, hτf⟩ := hpcfar n v hpoly
  have hK2 : (2:ℝ) ≤ pgK n v := pgK_ge_two n v
  refine ⟨min τa τf, lt_min hτa0 hτf0, ?_⟩
  intro δ hδ0 hδlt σ hσ i k hk θ φ hcell j hj
  -- cell point in the frame of edge i
  obtain ⟨s, h, hs, hh, hpt⟩ :=
    hpcframe n v hpoly (hplframe n v hpoly) δ (pgK n v * δ) σ i k θ φ hδ0 hcell
  -- arclength range of the cell
  obtain ⟨hlo, hhi⟩ := hpcrange n v hpoly δ σ i k hδ0 hσ hk
  -- s ∈ [pgStart + kδ, pgStart + (k+1)δ] from |s - centre| ≤ δ/2
  have hA : pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ ≤ s := by
    have h1 : -(δ / 2) ≤ s - (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ) :=
      (abs_le.mp hs).1
    have h2 : pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ - δ / 2
        = pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ := by ring
    linarith
  have hB : s ≤ pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1) * δ := by
    have h1 : s - (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ) ≤ δ / 2 :=
      (abs_le.mp hs).2
    have h2 : pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ + δ / 2
        = pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1) * δ := by ring
    linarith
  -- hence s sits in the far/adjacent window
  have hs1 : (pgK n v - 1) * δ ≤ s := le_trans hlo hA
  have hs2 : s ≤ pgLen n v i - (pgK n v - 1) * δ := le_trans hB hhi
  have hK1 : (0:ℝ) ≤ pgK n v - 1 := by nlinarith [hK2]
  have hKd : (0:ℝ) ≤ (pgK n v - 1) * δ := mul_nonneg hK1 (le_of_lt hδ0)
  have hs0 : (0:ℝ) ≤ s := le_trans hKd hs1
  have hsL : s ≤ pgLen n v i := le_trans hs2 (sub_le_self _ hKd)
  -- three cases for the other edge j
  rcases eq_or_ne j ((finRotate (n + 3)).symm i) with hjs | hjs
  · -- previous edge: adjacent
    have hadj := hτa δ hδ0 (lt_of_lt_of_le hδlt (min_le_left τa τf)) i s h hs1 hs2 hh
    rw [hpt, hjs]
    exact hadj.1
  rcases eq_or_ne j (finRotate (n + 3) i) with hjr | hjr
  · -- next edge: adjacent
    have hadj := hτa δ hδ0 (lt_of_lt_of_le hδlt (min_le_left τa τf)) i s h hs1 hs2 hh
    rw [hpt, hjr]
    exact hadj.2
  · -- any other edge: far
    have hfar := hτf δ hδ0 (lt_of_lt_of_le hδlt (min_le_right τa τf)) i j s h
      hj hjs hjr hs0 hsL hh
    rw [hpt]
    exact hfar


end SphereLib.Internal.Region.ConvexPolygonCellCondition.BoundaryCoreCombination
