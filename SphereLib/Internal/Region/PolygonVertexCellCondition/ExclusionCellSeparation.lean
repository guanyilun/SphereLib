import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.C2DomainCrossingBound
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs

/-! leaf PGCELLS_whole_pn_layout_pn_disj_pd_exc of blueprint PGCELLS_whole_pn_layout_pn_disj -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.ExclusionCellSeparation

/-! Proof of PGCELLS_whole_pn_layout_pn_disj_pd_exc: `pdExc n v`, the vertex-exception disjointness
    `Disjoint (pgExc ... i) (pgExc ... j)` for `i ≠ j`, for all small `δ` and all admissible shifts `σ`.

    This is Case C of `SphereLib/Staging/lean_service/POLYCELLS2_pl_disj2.lean`
    (`exc_disj` at :238, resting on `dmin_pos` at :191, `dmin_le` at :215,
    `arccos_dot_pos` at :180, `arccos_triangle`, `pgK_ge_two` at :162).
    Those three lemmas take `hp : pgPoly n v` only for unit vertices `∀ i, v i ⬝ᵥ v i = 1`
    and injectivity of `v`; here we replace `pgPoly` by exactly those two facts.  Injectivity
    of `v` follows from the `pn` cone hypotheses: for `i ≠ j` adjacent, `v i ⬝ᵥ v j < 1`
    forbids `v i = v j`; otherwise `cone i ∩ cone j = {0}` plus `v i ∈ cone i`, `v j ∈ cone j`
    forces `v i = 0`, contradicting `v i ⬝ᵥ v i = 1`.  Then we take
    `τ₀ = pgD n v / (2 * (pgK n v + 2))`, so that `2 * (pgK n v + 2) * δ < pgD n v` for `δ < τ₀`
    and `exc_disj` applies. -/

-- ---------- least vertex distance (Case C machinery, `pgPoly` replaced by unit + injective) ----------

theorem dmin_pos_pn (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hvne : ∀ i j : Fin (n + 3), i ≠ j → v i ≠ v j) :
    (0:ℝ) < SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgD n v := by
  have hne01 : ((0 : Fin (n + 3)) ≠ (1 : Fin (n + 3))) := by
    intro h
    apply Nat.zero_ne_one
    exact congrArg Fin.val h
  have hv01 : v (0 : Fin (n + 3)) ≠ v (1 : Fin (n + 3)) := hvne 0 1 hne01
  have hpos : (0:ℝ) < (Real.arccos (v (0 : Fin (n + 3)) ⬝ᵥ v (1 : Fin (n + 3))))⁻¹ :=
    inv_pos.mpr (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_dot_pos
      (hunit 0) (hunit 1) hv01)
  have hterm : ∀ p : Fin (n + 3) × Fin (n + 3),
      (0:ℝ) ≤ (Real.arccos (v p.1 ⬝ᵥ v p.2))⁻¹ := fun p =>
    inv_nonneg.mpr (Real.arccos_nonneg (v p.1 ⬝ᵥ v p.2))
  set S : Finset (Fin (n + 3) × Fin (n + 3)) := Finset.univ
  set f : Fin (n + 3) × Fin (n + 3) → ℝ := fun p => (Real.arccos (v p.1 ⬝ᵥ v p.2))⁻¹
  have hmem : (((0 : Fin (n + 3)), (1 : Fin (n + 3))) : Fin (n + 3) × Fin (n + 3)) ∈ S :=
    Finset.mem_univ _
  have hle : f ((0 : Fin (n + 3)), (1 : Fin (n + 3))) ≤ S.sum f :=
    Finset.single_le_sum (fun p _ => hterm p) hmem
  have hS : (0:ℝ) < S.sum f := lt_of_lt_of_le hpos hle
  have hsum : S.sum f = SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dsum n v := rfl
  rw [hsum] at hS
  exact inv_pos.mpr hS

theorem dmin_le_pn (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hvne : ∀ i j : Fin (n + 3), i ≠ j → v i ≠ v j)
    (i j : Fin (n + 3)) (hij : i ≠ j) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgD n v ≤ Real.arccos (v i ⬝ᵥ v j) := by
  have hv : v i ≠ v j := hvne i j hij
  have ht : (0:ℝ) < Real.arccos (v i ⬝ᵥ v j) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_dot_pos (hunit i) (hunit j) hv
  have hterm : ∀ p : Fin (n + 3) × Fin (n + 3),
      (0:ℝ) ≤ (Real.arccos (v p.1 ⬝ᵥ v p.2))⁻¹ := fun p =>
    inv_nonneg.mpr (Real.arccos_nonneg (v p.1 ⬝ᵥ v p.2))
  set S : Finset (Fin (n + 3) × Fin (n + 3)) := Finset.univ
  set f : Fin (n + 3) × Fin (n + 3) → ℝ := fun p => (Real.arccos (v p.1 ⬝ᵥ v p.2))⁻¹
  have hmem : ((i, j) : Fin (n + 3) × Fin (n + 3)) ∈ S := Finset.mem_univ _
  have hle : f (i, j) ≤ S.sum f := Finset.single_le_sum (fun p _ => hterm p) hmem
  have hS : (0:ℝ) < S.sum f := lt_of_lt_of_le (inv_pos.mpr ht) hle
  have h1 : (1:ℝ) ≤ S.sum f * Real.arccos (v i ⬝ᵥ v j) :=
    (inv_le_iff_one_le_mul₀ ht).mp hle
  have h2 : (S.sum f)⁻¹ ≤ Real.arccos (v i ⬝ᵥ v j) :=
    (inv_le_iff_one_le_mul₀ hS).mpr (by nlinarith [h1])
  have hsum : S.sum f = SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dsum n v := rfl
  rw [hsum] at h2
  exact h2

-- ---------- case (C): exceptions of distinct vertices are disjoint ----------

theorem exc_disj_pn (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hvne : ∀ i j : Fin (n + 3), i ≠ j → v i ≠ v j)
    (δ : ℝ) (hδ : 0 < δ)
    (hK : 2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) * δ
        < SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgD n v)
    (σ : Fin (n + 3) → ℝ) (i j : Fin (n + 3)) (hij : i ≠ j)
    (p : ℝ × ℝ) :
    p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i →
      ¬ p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ j := by
  intro hi hj
  have hx : SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 1 :=
    SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm p.1 p.2
  have hi' : Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) <
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ := by
    have hmem : p ∈ {q | Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere q.1 q.2) <
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ} :=
      Set.mem_of_mem_sdiff hi
    exact Set.mem_setOf_eq.mp hmem
  have hj' : Real.arccos (v j ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) <
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ := by
    have hmem : p ∈ {q | Real.arccos (v j ⬝ᵥ SphereLib.Slepian.toSphere q.1 q.2) <
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ} :=
      Set.mem_of_mem_sdiff hj
    exact Set.mem_setOf_eq.mp hmem
  have hj2 : Real.arccos (SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ v j) <
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm
        (SphereLib.Slepian.toSphere p.1 p.2) (v j)]
    exact hj'
  have htri : Real.arccos (v i ⬝ᵥ v j) ≤
      Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) +
      Real.arccos (SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ v j) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle (v i) (v j)
      (SphereLib.Slepian.toSphere p.1 p.2) (hunit i) (hunit j) hx
  have hdmin : SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgD n v ≤
      Real.arccos (v i ⬝ᵥ v j) := dmin_le_pn n v hunit hvne i j hij
  have hsum : Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) +
      Real.arccos (SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ v j) <
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgD n v := by
    have : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ +
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ) =
        2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) * δ := by ring
    linarith
  linarith

-- ---------- packaging into pdExc ----------

theorem pdExc_of (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hvne : ∀ i j : Fin (n + 3), i ≠ j → v i ≠ v j) :
    SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs.pdExc n v := by
  have hk2 : (0:ℝ) < 2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) := by
    have := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgK_ge_two n v
    nlinarith
  refine ⟨SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgD n v
      / (2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2)), ?_, ?_⟩
  · exact div_pos (dmin_pos_pn n v hunit hvne) hk2
  · intro δ hδ hδlt σ _hsh i j hij
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    have hK : 2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) * δ
        < SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgD n v := by
      have h1 : δ * (2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2))
          < SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgD n v :=
        (lt_div_iff₀ hk2).mp hδlt
      nlinarith
    exact exc_disj_pn n v hunit hvne δ hδ hK σ i j hij p hp hq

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
  SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs.pdExc n v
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
  have hvne : ∀ i j : Fin (n + 3), i ≠ j → v i ≠ v j := by
    intro i j hij
    by_cases hj : j = nx i
    · intro heq
      have hlt : v i ⬝ᵥ v j < 1 := by rw [hj]; exact (hpair i).2
      have h1 : v i ⬝ᵥ v j = 1 := by rw [heq]; exact hunit j
      linarith
    · by_cases hi : i = nx j
      · intro heq
        have hlt : v j ⬝ᵥ v i < 1 := by rw [hi]; exact (hpair j).2
        have h1 : v j ⬝ᵥ v i = 1 := by rw [heq]; exact hunit j
        linarith
      · intro heq
        have hci : v i ∈ cone i := by
          refine Set.mem_setOf_eq.mpr ⟨1, 0, by norm_num, by norm_num, ?_⟩
          simp [one_smul, zero_smul]
        have hcj : v i ∈ cone j := by
          rw [heq]
          refine Set.mem_setOf_eq.mpr ⟨1, 0, by norm_num, by norm_num, ?_⟩
          simp [one_smul, zero_smul]
        have hmem : v i ∈ cone i ∩ cone j := ⟨hci, hcj⟩
        have hzero : cone i ∩ cone j = ({0} : Set (Fin 3 → ℝ)) := hcone i j hij hj hi
        rw [hzero] at hmem
        have hvi0 : v i = 0 := Set.mem_singleton_iff.mp hmem
        have h00 : v i ⬝ᵥ v i = 0 := by rw [hvi0]; simp
        linarith [hunit i]
  exact pdExc_of n v hunit hvne


end SphereLib.Internal.Region.PolygonVertexCellCondition.ExclusionCellSeparation
