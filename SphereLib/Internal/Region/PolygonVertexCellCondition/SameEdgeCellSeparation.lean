import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs

/-! leaf PGCELLS_whole_pn_layout_pn_disj_pd_same of blueprint PGCELLS_whole_pn_layout_pn_disj -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.SameEdgeCellSeparation

/-! Proof of PGCELLS_whole_pn_layout_pn_disj_pd_same: `pdSame n v`, the same-edge disjointness
    `Disjoint (pgCell ... i k) (pgCell ... i l)` for `k ≠ l` on one edge `i`, for all small `δ`
    and all admissible shifts `σ`.

    This is Case A of `SphereLib/Staging/lean_service/POLYCELLS2_pl_disj2.lean`
    (same_edge at :424, resting on same_edge_core at :390 and sign_clash at :273).  Its `pgPoly`
    argument is unused in the body, so we re-derive the outer shell `same_edge` here without it,
    and re-use the library's hypothesis-free pieces
    (`..._pl_disj2.pgDir`, `pgDir_add`, `yc0_eq`, `yc1_eq`, `centre_rel`, `wk_eq`, `wl_eq`,
    `same_edge_core`; `..._pl_mask2.mem_cell_yc`; `..._pl_pole.count_delta_le`).

    The only inputs needed are `count_delta_le` and `Real.arccos_le_pi` for the range of the cell
    separation `Δ = (l - k) δ`; in particular the hypotheses of the statement (unit vectors, cone
    layout, determinants, crossing parity) are not used, and `pdSame n v` holds for every `v`. -/

-- ===================== same-edge disjointness (Case A shell) =====================

theorem same_edge_pn (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k l : ℕ) (hkl : k < l)
    (hk : k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i)
    (hl : l < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i)
    (p : ℝ × ℝ) :
    p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k →
    ¬ p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i l := by
  intro hkin hlin
  have hk' := (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_cell_yc n v δ σ i k p).mp hkin
  have hl' := (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_cell_yc n v δ σ i l p).mp hlin
  have hΔ1 : (δ:ℝ) ≤ ((l : ℝ) - k) * δ := by
    have : ((k : ℝ) + 1) ≤ (l : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hkl)
    nlinarith [hδ]
  have hΔ2 : ((l : ℝ) - k) * δ ≤ Real.pi := by
    have hmδ : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i : ℝ) * δ
        ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.count_delta_le n v δ hδ i
    have hlen : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i ≤ Real.pi :=
      Real.arccos_le_pi _
    have hlm : ((l : ℝ) + 1) ≤ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i : ℝ) := by exact_mod_cast hl
    nlinarith [hδ]
  refine SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.same_edge_core (((l : ℝ) - k) * δ) δ
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i k p 0)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i k p 1)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i l p 0)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i l p 1)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgDir n v i
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k
          + (((l : ℝ) - k) * δ) / 2) ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2)
      hδ hδ1 hΔ1 hΔ2 hk'.1 hl'.1 hk'.2.1 hk'.2.2.1 hl'.2.1 hl'.2.2.1
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.wk_eq n v δ σ i k l p)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.wl_eq n v δ σ i k l p)

-- ===================== packaging into pdSame =====================

theorem pdSame_any (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) :
    SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs.pdSame n v := by
  refine ⟨(1:ℝ), one_pos, ?_⟩
  intro δ hδ hδ1 σ _hsh i k l hk hl hkl
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · exact absurd hq (same_edge_pn n v δ hδ hδ1 σ i k l hlt hk hl p hp)
  · exact absurd hp (same_edge_pn n v δ hδ hδ1 σ i l k hgt hl hk p hq)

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
  SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs.pdSame n v
    := by
  intro n v q
  intro nx
  intro cone
  intro hunit
  intro hpair
  intro hcone
  intro hadj
  intro hdet
  intro crosses
  intro Ω
  intro P
  exact pdSame_any n v


end SphereLib.Internal.Region.PolygonVertexCellCondition.SameEdgeCellSeparation
