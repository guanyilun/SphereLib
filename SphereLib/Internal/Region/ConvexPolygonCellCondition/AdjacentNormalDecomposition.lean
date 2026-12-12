import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_adj_aa_assemble of blueprint POLYCELLS2_pl_core_pc_adj -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentNormalDecomposition

-- Leaf POLYCELLS2_pl_core_pc_adj_aa_assemble of blueprint POLYCELLS2_pl_core_pc_adj:
-- assemble the two local normal equations (prev/next) with the scalar sign lemma into the
-- statement that every cell's own edge is the strictly nearest edge.

-- (a • p + b • q) ⬝ᵥ w = a * (p ⬝ᵥ w) + b * (q ⬝ᵥ w)
theorem dot_as (a b : ℝ) (p q w : Fin 3 → ℝ) :
    (a • p + b • q) ⬝ᵥ w = a * (p ⬝ᵥ w) + b * (q ⬝ᵥ w) := by
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

-- w ⬝ᵥ (a • p + b • q) = a * (w ⬝ᵥ p) + b * (w ⬝ᵥ q)
theorem dot_sa (a b : ℝ) (p q w : Fin 3 → ℝ) :
    w ⬝ᵥ (a • p + b • q) = a * (w ⬝ᵥ p) + b * (w ⬝ᵥ q) := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

theorem main :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i : Fin (n + 3)), ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v ((finRotate (n + 3)).symm i) = Real.cos ε • pgNrm n v i + Real.sin ε • pgTng n v i ∧ 1 + Real.cos (ε / 2) ≤ (pgK n v - 1) * Real.cos (ε / 2)) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i : Fin (n + 3)), ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v (finRotate (n + 3) i) = Real.cos ε • pgNrm n v i -
        Real.sin ε • (-Real.sin (pgLen n v i) • v i + Real.cos (pgLen n v i) • pgTng n v i) ∧ 1 + Real.cos (ε / 2) ≤ (pgK n v - 1) * Real.cos (ε / 2)) →
    (∀ (ε K : ℝ), 0 < ε → ε < Real.pi → 1 + Real.cos (ε / 2) ≤ (K - 1) * Real.cos (ε / 2) →
      ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ s h : ℝ, (K - 1) * δ ≤ s → s ≤ Real.pi - (K - 1) * δ → |h| < δ →
        0 < Real.cos h * Real.sin s * Real.sin ε - Real.sin h * (1 - Real.cos ε)) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i : Fin (n + 3)) (s h : ℝ),
      (pgK n v - 1) * δ ≤ s → s ≤ pgLen n v i - (pgK n v - 1) * δ → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) ∧
        pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
          pgNrm n v (finRotate (n + 3) i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) := by
  intro hprev hnext hscalar n v hp
  -- unpack the polygon hypotheses
  have hpoly : Function.Injective v ∧ (∀ i, v i ⬝ᵥ v i = 1) ∧
      (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) ∧
      (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) ∧
      (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) := hp
  rcases hpoly with ⟨_, hunit, _, hturn, _⟩
  -- frame facts: N,T orthonormal, both orthogonal to v
  have hF : ∀ i : Fin (n + 3),
      (pgNrm n v i ⬝ᵥ pgNrm n v i = 1) ∧ (pgTng n v i ⬝ᵥ pgTng n v i = 1) ∧
        (pgTng n v i ⬝ᵥ v i = 0) ∧ (v i ⬝ᵥ pgTng n v i = 0) ∧
        (pgNrm n v i ⬝ᵥ v i = 0) ∧ (v i ⬝ᵥ pgNrm n v i = 0) :=
    fun i => SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.nrm_facts n v i hunit hturn
  have hNN : ∀ i : Fin (n + 3), pgNrm n v i ⬝ᵥ pgNrm n v i = 1 := fun i => (hF i).1
  have hTT : ∀ i : Fin (n + 3), pgTng n v i ⬝ᵥ pgTng n v i = 1 := fun i => (hF i).2.1
  have hTv : ∀ i : Fin (n + 3), pgTng n v i ⬝ᵥ v i = 0 := fun i => (hF i).2.2.1
  have hvT : ∀ i : Fin (n + 3), v i ⬝ᵥ pgTng n v i = 0 := fun i => (hF i).2.2.2.1
  have hNv : ∀ i : Fin (n + 3), pgNrm n v i ⬝ᵥ v i = 0 := fun i => (hF i).2.2.2.2.1
  have hvN : ∀ i : Fin (n + 3), v i ⬝ᵥ pgNrm n v i = 0 := fun i => (hF i).2.2.2.2.2
  have hNT : ∀ i : Fin (n + 3), pgNrm n v i ⬝ᵥ pgTng n v i = 0 := by
    intro i
    show pgNrm n v i ⬝ᵥ crossProduct (pgNrm n v i) (v i) = 0
    exact dot_self_cross (pgNrm n v i) (v i)
  have hTN : ∀ i : Fin (n + 3), pgTng n v i ⬝ᵥ pgNrm n v i = 0 := by
    intro i
    rw [dotProduct_comm]
    exact hNT i
  -- edge-point facts: N ⟂ pgPt, T·pgPt = sin s, v·pgPt = cos s
  have hNpt : ∀ (i : Fin (n + 3)) (s : ℝ), pgNrm n v i ⬝ᵥ pgPt n v i s = 0 := by
    intro i s
    show pgNrm n v i ⬝ᵥ (Real.cos s • v i + Real.sin s • pgTng n v i) = 0
    rw [dot_sa, hNv i, hNT i]
    ring
  have hTpt : ∀ (i : Fin (n + 3)) (s : ℝ), pgTng n v i ⬝ᵥ pgPt n v i s = Real.sin s := by
    intro i s
    show pgTng n v i ⬝ᵥ (Real.cos s • v i + Real.sin s • pgTng n v i) = Real.sin s
    rw [dot_sa, hTv i, hTT i]
    ring
  have hVpt : ∀ (i : Fin (n + 3)) (s : ℝ), v i ⬝ᵥ pgPt n v i s = Real.cos s := by
    intro i s
    show v i ⬝ᵥ (Real.cos s • v i + Real.sin s • pgTng n v i) = Real.cos s
    rw [dot_sa, hunit i, hvT i]
    ring
  -- the end-of-edge direction E := -sin(len) • v + cos(len) • T
  have hEN : ∀ i : Fin (n + 3),
      (-Real.sin (pgLen n v i) • v i + Real.cos (pgLen n v i) • pgTng n v i) ⬝ᵥ pgNrm n v i = 0 := by
    intro i
    rw [dot_as, hvN i, hTN i]
    ring
  have hEP : ∀ (i : Fin (n + 3)) (s : ℝ),
      (-Real.sin (pgLen n v i) • v i + Real.cos (pgLen n v i) • pgTng n v i) ⬝ᵥ pgPt n v i s
        = -Real.sin (pgLen n v i - s) := by
    intro i s
    rw [dot_as, hVpt i s, hTpt i s, Real.sin_sub]
    ring
  -- the self pairing: N·(cos h • pgPt + sin h • N) = sin h
  have hself : ∀ (i : Fin (n + 3)) (s h : ℝ),
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) = Real.sin h := by
    intro i s h
    rw [dot_sa, hNpt i s, hNN i]
    ring
  -- the previous-edge pairing
  have hprevD : ∀ (i : Fin (n + 3)) (s h ε : ℝ),
      pgNrm n v ((finRotate (n + 3)).symm i) = Real.cos ε • pgNrm n v i + Real.sin ε • pgTng n v i →
      pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i)
        = Real.sin h + (Real.cos h * Real.sin s * Real.sin ε - Real.sin h * (1 - Real.cos ε)) := by
    intro i s h ε heq
    rw [heq, dot_as, dot_sa, dot_sa, hNpt i s, hTpt i s, hNN i, hTN i]
    ring
  -- the next-edge pairing
  have hnextD : ∀ (i : Fin (n + 3)) (s h ε : ℝ),
      pgNrm n v (finRotate (n + 3) i) = Real.cos ε • pgNrm n v i -
        Real.sin ε • (-Real.sin (pgLen n v i) • v i + Real.cos (pgLen n v i) • pgTng n v i) →
      pgNrm n v (finRotate (n + 3) i) ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i)
        = Real.sin h + (Real.cos h * Real.sin (pgLen n v i - s) * Real.sin ε - Real.sin h * (1 - Real.cos ε)) := by
    intro i s h ε heq
    rw [heq, sub_dotProduct, smul_dotProduct, smul_dotProduct, dot_sa, dot_sa,
      hNpt i s, hNN i, hEN i, hEP i s]
    ring
  -- per-vertex scalar thresholds (prev)
  have hexP : ∀ i : Fin (n + 3), ∃ ε τ : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v ((finRotate (n + 3)).symm i) = Real.cos ε • pgNrm n v i + Real.sin ε • pgTng n v i ∧
      0 < τ ∧ (∀ δ, 0 < δ → δ < τ → ∀ s h : ℝ, (pgK n v - 1) * δ ≤ s → s ≤ Real.pi - (pgK n v - 1) * δ →
        |h| < δ → 0 < Real.cos h * Real.sin s * Real.sin ε - Real.sin h * (1 - Real.cos ε)) := by
    intro i
    obtain ⟨ε, hε0, hεπ, heq, hind⟩ := hprev n v hp i
    obtain ⟨τ, hτ0, hτp⟩ := hscalar ε (pgK n v) hε0 hεπ hind
    exact ⟨ε, τ, hε0, hεπ, heq, hτ0, hτp⟩
  choose εP τP hP using hexP
  -- per-vertex scalar thresholds (next)
  have hexN : ∀ i : Fin (n + 3), ∃ ε τ : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v (finRotate (n + 3) i) = Real.cos ε • pgNrm n v i -
        Real.sin ε • (-Real.sin (pgLen n v i) • v i + Real.cos (pgLen n v i) • pgTng n v i) ∧
      0 < τ ∧ (∀ δ, 0 < δ → δ < τ → ∀ s h : ℝ, (pgK n v - 1) * δ ≤ s → s ≤ Real.pi - (pgK n v - 1) * δ →
        |h| < δ → 0 < Real.cos h * Real.sin s * Real.sin ε - Real.sin h * (1 - Real.cos ε)) := by
    intro i
    obtain ⟨ε, hε0, hεπ, heq, hind⟩ := hnext n v hp i
    obtain ⟨τ, hτ0, hτp⟩ := hscalar ε (pgK n v) hε0 hεπ hind
    exact ⟨ε, τ, hε0, hεπ, heq, hτ0, hτp⟩
  choose εN τN hN using hexN
  -- unpack
  have hPa : ∀ i : Fin (n + 3),
      pgNrm n v ((finRotate (n + 3)).symm i) = Real.cos (εP i) • pgNrm n v i + Real.sin (εP i) • pgTng n v i ∧
        0 < τP i ∧ (∀ δ, 0 < δ → δ < τP i → ∀ s h : ℝ, (pgK n v - 1) * δ ≤ s →
          s ≤ Real.pi - (pgK n v - 1) * δ → |h| < δ →
          0 < Real.cos h * Real.sin s * Real.sin (εP i) - Real.sin h * (1 - Real.cos (εP i))) := by
    intro i
    exact ⟨(hP i).2.2.1, (hP i).2.2.2.1, (hP i).2.2.2.2⟩
  have hNa : ∀ i : Fin (n + 3),
      pgNrm n v (finRotate (n + 3) i) = Real.cos (εN i) • pgNrm n v i -
        Real.sin (εN i) • (-Real.sin (pgLen n v i) • v i + Real.cos (pgLen n v i) • pgTng n v i) ∧
        0 < τN i ∧ (∀ δ, 0 < δ → δ < τN i → ∀ s h : ℝ, (pgK n v - 1) * δ ≤ s →
          s ≤ Real.pi - (pgK n v - 1) * δ → |h| < δ →
          0 < Real.cos h * Real.sin s * Real.sin (εN i) - Real.sin h * (1 - Real.cos (εN i))) := by
    intro i
    exact ⟨(hN i).2.2.1, (hN i).2.2.2.1, (hN i).2.2.2.2⟩
  -- one threshold for all vertices
  have hne : (Finset.univ : Finset (Fin (n + 3))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hτ0 : 0 < (Finset.univ : Finset (Fin (n + 3))).inf' hne (fun i => min (τP i) (τN i)) := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact lt_min ((hPa i).2.1) ((hNa i).2.1)
  refine ⟨(Finset.univ : Finset (Fin (n + 3))).inf' hne (fun i => min (τP i) (τN i)), hτ0, ?_⟩
  intro δ hδ0 hδτ i s h hs1 hs2 hh
  have hδP : δ < τP i :=
    lt_of_lt_of_le hδτ (le_trans (Finset.inf'_le (fun j => min (τP j) (τN j)) (Finset.mem_univ i))
      (min_le_left _ _))
  have hδN : δ < τN i :=
    lt_of_lt_of_le hδτ (le_trans (Finset.inf'_le (fun j => min (τP j) (τN j)) (Finset.mem_univ i))
      (min_le_right _ _))
  have hlen : pgLen n v i ≤ Real.pi :=
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.pgLen_bounds n v i).2
  -- s-range facts
  have hs2' : s ≤ Real.pi - (pgK n v - 1) * δ := by linarith
  have hsN : (pgK n v - 1) * δ ≤ pgLen n v i - s := by linarith
  have hsN' : pgLen n v i - s ≤ Real.pi - (pgK n v - 1) * δ := by linarith
  refine ⟨?_, ?_⟩
  · -- the previous edge is farther
    have hsc := (hPa i).2.2 δ hδ0 hδP s h hs1 hs2' hh
    rw [hself i s h, hprevD i s h (εP i) (hPa i).1]
    linarith
  · -- the next edge is farther
    have hsc := (hNa i).2.2 δ hδ0 hδN (pgLen n v i - s) h hsN hsN' hh
    rw [hself i s h, hnextD i s h (εN i) (hNa i).1]
    linarith


end SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentNormalDecomposition
