import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs

/-! leaf PGCELLS_whole_pn_layout_pn_rev of blueprint PGCELLS_whole_pn_layout -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry

/-! PGCELLS_whole_pn_layout_pn_rev: the reversed vertex order `pnRev n v` describes the same
polygon layout, so all five polygon axioms and the two summary quantities (`Ω`, `P`) are
unchanged.  The index bijection is `i ↦ (finRotate (n+3)).symm (Fin.rev i)`, i.e. edge `i` of
the reversed polygon is edge `phi n i` of `v` traversed backwards. -/

/-- Index bijection: edge `i` of the reversed polygon is edge `phi n i` of `v` traversed back. -/
def phi (n : ℕ) : Fin (n + 3) ≃ Fin (n + 3) :=
  Fin.revPerm.trans ((finRotate (n + 3)).symm)

theorem phi_eq (n : ℕ) (i : Fin (n + 3)) :
    phi n i = (finRotate (n + 3)).symm (Fin.rev i) := by
  simp only [phi, Equiv.trans_apply, Fin.revPerm_apply]

theorem rev_rotate (n : ℕ) (i : Fin (n + 3)) :
    Fin.rev (finRotate (n + 3) i) = phi n i := by
  rw [phi_eq, finRotate_apply, Fin.rev_add, finRotate_symm_apply]

theorem nx_phi (n : ℕ) (i : Fin (n + 3)) :
    finRotate (n + 3) (phi n i) = Fin.rev i := by
  rw [phi_eq]
  exact Equiv.apply_symm_apply (finRotate (n + 3)) (Fin.rev i)

theorem phi_nx (n : ℕ) (i : Fin (n + 3)) :
    phi n (finRotate (n + 3) i) = (finRotate (n + 3)).symm (phi n i) := by
  rw [phi_eq, rev_rotate, phi_eq]

theorem nx_phi_nx (n : ℕ) (i : Fin (n + 3)) :
    finRotate (n + 3) (phi n (finRotate (n + 3) i)) = phi n i := by
  rw [phi_nx]
  exact Equiv.apply_symm_apply (finRotate (n + 3)) (phi n i)

theorem rev_eq (n : ℕ) (i : Fin (n + 3)) : Fin.rev i = finRotate (n + 3) (phi n i) :=
  (nx_phi n i).symm

/-! ## vertices of the reversed polygon -/

theorem pnRev_at (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i = v (Fin.rev i) := rfl

theorem pnRev_first (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i =
      v (finRotate (n + 3) (phi n i)) := by
  rw [pnRev_at, rev_eq]

theorem pnRev_next (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i) =
      v (phi n i) := by
  show v (Fin.rev (finRotate (n + 3) i)) = v (phi n i)
  rw [rev_rotate]

/-! ## unit lengths -/

theorem unit_rev (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (i : Fin (n + 3)) :
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i ⬝ᵥ
        SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i = 1 := by
  show v (Fin.rev i) ⬝ᵥ v (Fin.rev i) = 1
  exact hunit _

/-! ## edge dot products -/

theorem dot_rev (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hdot : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (i : Fin (n + 3)) :
    -1 < SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i ⬝ᵥ
          SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i) ∧
      SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i ⬝ᵥ
          SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i) < 1 := by
  rw [pnRev_first, pnRev_next, dotProduct_comm]
  exact hdot (phi n i)

/-! ## cones -/

theorem cone_rev_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i +
        t • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)} =
    {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v (phi n i) + t • v (finRotate (n + 3) (phi n i))} := by
  rw [pnRev_first, pnRev_next]
  refine Set.ext (fun x => ⟨?_, ?_⟩)
  · rintro ⟨s, t, hs, ht, hx⟩
    exact ⟨t, s, ht, hs, by rw [hx]; ac_rfl⟩
  · rintro ⟨s, t, hs, ht, hx⟩
    exact ⟨t, s, ht, hs, by rw [hx]; ac_rfl⟩

theorem disj_rev (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hcone : ∀ i j : Fin (n + 3), i ≠ j → j ≠ finRotate (n + 3) i → i ≠ finRotate (n + 3) j →
      {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v i + t • v (finRotate (n + 3) i)} ∩
        {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v j + t • v (finRotate (n + 3) j)} = ({0} : Set (Fin 3 → ℝ)))
    (i j : Fin (n + 3)) (hij : i ≠ j) (hj : j ≠ finRotate (n + 3) i) (hi : i ≠ finRotate (n + 3) j) :
    {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i +
        t • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)} ∩
      {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v j +
        t • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) j)} = ({0} : Set (Fin 3 → ℝ)) := by
  rw [cone_rev_eq n v i, cone_rev_eq n v j]
  refine hcone (phi n i) (phi n j) ?_ ?_ ?_
  · exact fun he => hij ((Equiv.apply_eq_iff_eq (phi n)).mp he)
  · intro he
    apply hi
    have e1 : Fin.rev (finRotate (n + 3) j) = phi n j := rev_rotate n j
    rw [← e1, nx_phi n i] at he
    exact (Fin.rev_injective he).symm
  · intro he
    apply hj
    have e1 : Fin.rev (finRotate (n + 3) i) = phi n i := rev_rotate n i
    rw [← e1, nx_phi n j] at he
    exact (Fin.rev_injective he).symm

theorem adj_rev (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hadj : ∀ i : Fin (n + 3),
      {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v i + t • v (finRotate (n + 3) i)} ∩
        {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v (finRotate (n + 3) i) + t • v (finRotate (n + 3) (finRotate (n + 3) i))} =
      {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • v (finRotate (n + 3) i)})
    (i : Fin (n + 3)) :
    {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i +
        t • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)} ∩
      {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i) +
        t • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) (finRotate (n + 3) i))} =
      {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)} := by
  rw [cone_rev_eq n v i, cone_rev_eq n v (finRotate (n + 3) i),
    pnRev_next n v i, Set.inter_comm, ← nx_phi_nx n i]
  exact hadj (phi n (finRotate (n + 3) i))

/-! ## determinant -/

theorem det_rev (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ)
    (hdet : ∀ i, Matrix.det ![q, v i, v (finRotate (n + 3) i)] ≠ 0)
    (i : Fin (n + 3)) :
    Matrix.det ![q, SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i,
      SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)] ≠ 0 := by
  rw [pnRev_first, pnRev_next]
  rw [SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_swap_last q
      (v (phi n i)) (v (finRotate (n + 3) (phi n i)))]
  exact neg_ne_zero.mpr (hdet (phi n i))

/-! ## crossing counts -/

theorem cross_iff (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q x : Fin 3 → ℝ) (i : Fin (n + 3)) :
    (∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) +
        b • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i +
        c • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)) ↔
    (∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) + b • v (phi n i) +
        c • v (finRotate (n + 3) (phi n i))) := by
  rw [pnRev_first, pnRev_next]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hx⟩
    exact ⟨a, c, b, ha, hc, hb, by rw [hx]; ac_rfl⟩
  · rintro ⟨a, b, c, ha, hb, hc, hx⟩
    exact ⟨a, c, b, ha, hc, hb, by rw [hx]; ac_rfl⟩

theorem card_cross (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q x : Fin 3 → ℝ) :
    (Nat.card {i : Fin (n + 3) // ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) +
        b • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i +
        c • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)}) =
    (Nat.card {i : Fin (n + 3) // ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        x = a • (-q) + b • v i + c • v (finRotate (n + 3) i)}) :=
  Nat.card_congr ((phi n).subtypeEquiv (fun i => cross_iff n v q x i))

/-! ## total turn angle -/

theorem sum_rev (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) :
    (∑ i : Fin (n + 3), Real.arccos
        (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i ⬝ᵥ
          SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i))) =
    (∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))) := by
  have hh : ∀ i : Fin (n + 3),
      Real.arccos (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i ⬝ᵥ
          SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)) =
        Real.arccos (v (phi n i) ⬝ᵥ v (finRotate (n + 3) (phi n i))) := by
    intro i
    rw [pnRev_first, pnRev_next]
    conv_lhs => rw [dotProduct_comm]
  rw [Finset.sum_congr rfl (fun i _ => hh i)]
  exact Fintype.sum_equiv (phi n)
      (fun i => Real.arccos (v (phi n i) ⬝ᵥ v (finRotate (n + 3) (phi n i))))
      (fun k => Real.arccos (v k ⬝ᵥ v (finRotate (n + 3) k)))
      (fun _ => rfl)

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
    (let w := pnRev n v
     let cone' : Fin (n + 3) → Set (Fin 3 → ℝ) := fun i => {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • w i + t • w (nx i)}
     (∀ i, w i ⬝ᵥ w i = 1) ∧ (∀ i, -1 < w i ⬝ᵥ w (nx i) ∧ w i ⬝ᵥ w (nx i) < 1) ∧
     (∀ i j, i ≠ j → j ≠ nx i → i ≠ nx j → cone' i ∩ cone' j = {0}) ∧
     (∀ i, cone' i ∩ cone' (nx i) = {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • w (nx i)}) ∧
     (∀ i, Matrix.det ![q, w i, w (nx i)] ≠ 0) ∧
     {p : ℝ × ℝ | Odd (Nat.card {i // ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        SphereLib.Slepian.toSphere p.1 p.2 = a • (-q) + b • w i + c • w (nx i)})} = Ω ∧
     ∑ i, Real.arccos (w i ⬝ᵥ w (nx i)) = P) := by
  intro n v q nx cone hunit hdot hcone hadj hdet crosses Ω P w cone'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i ⬝ᵥ
        SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i = 1
    exact unit_rev n v hunit i
  · intro i
    show -1 < SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i ⬝ᵥ
            SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i) ∧
        SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i ⬝ᵥ
            SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i) < 1
    exact dot_rev n v hdot i
  · intro i j hij hnj hni
    show {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i +
            t • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)} ∩
        {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v j +
            t • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) j)} = ({0} : Set (Fin 3 → ℝ))
    exact disj_rev n v hcone i j hij hnj hni
  · intro i
    show {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i +
            t • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)} ∩
        {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i) +
            t • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) (finRotate (n + 3) i))} =
        {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)}
    exact adj_rev n v hadj i
  · intro i
    show Matrix.det ![q, SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i,
        SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)] ≠ 0
    exact det_rev n v q hdet i
  · have hΩ : Ω = {p : ℝ × ℝ | Odd (Nat.card {i // crosses (SphereLib.Slepian.toSphere p.1 p.2) i})} := rfl
    rw [hΩ]
    apply Set.ext
    intro p
    show Odd (Nat.card {i : Fin (n + 3) // ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        SphereLib.Slepian.toSphere p.1 p.2 = a • (-q) +
          b • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i +
          c • SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i)}) ↔
      Odd (Nat.card {i : Fin (n + 3) // ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        SphereLib.Slepian.toSphere p.1 p.2 = a • (-q) + b • v i + c • v (finRotate (n + 3) i)})
    rw [card_cross n v q (SphereLib.Slepian.toSphere p.1 p.2)]
  · have hP : P = ∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) := rfl
    rw [hP]
    show (∑ i : Fin (n + 3), Real.arccos
        (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v i ⬝ᵥ
          SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnRev n v (finRotate (n + 3) i))) =
      ∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))
    exact sum_rev n v


end SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry
