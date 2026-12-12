import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_far_fa_assemble of blueprint POLYCELLS2_pl_core_pc_far -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.FarArcMarginBound

theorem fa_dot_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u := by
  rw [vec3_dotProduct]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

theorem fa_dot_sub_sq (a b : Fin 3 → ℝ) :
    (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm b a]
  ring

theorem fa_dot_add_sq (a b : Fin 3 → ℝ) :
    (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a]
  ring

theorem fa_dot_pt (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (s : ℝ) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s = 0 := by
  have h1 : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ v i = 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.nrm_dot_v_zero n v i
  have h2 : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i = 0 := by
    show SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
      crossProduct (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) = 0
    exact dot_self_cross (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i)
  show SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
      (Real.cos s • v i + Real.sin s • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) = 0
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h1, h2, smul_eq_mul, smul_eq_mul]
  ring

theorem fa_cos_lb (h : ℝ) (hh : |h| ≤ 1) : (1:ℝ) / 3 ≤ Real.cos h := by
  have hcb : |Real.cos h - (1 - h ^ 2 / 2)| ≤ |h| ^ 4 * (5 / 96) := Real.cos_bound hh
  have hlow : 1 - h ^ 2 / 2 - |h| ^ 4 * (5 / 96) ≤ Real.cos h := by
    have h1 := (abs_le.mp hcb).1
    linarith
  have habs2 : h ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg h) hh
  have habs4 : |h| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg h) hh
  linarith [hlow, habs2, habs4]

theorem fa_gap (μ δ ch sh x b : ℝ)
    (hμ : 0 < μ) (hδ : δ < μ / 8) (hch : (1:ℝ) / 3 ≤ ch) (hsh : |sh| ≤ δ)
    (hμx : μ ≤ x) (hb : |b| ≤ 1) :
    sh < ch * x + sh * b := by
  have hch0 : 0 ≤ ch := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hA : (1:ℝ) / 3 * μ ≤ ch * x := by nlinarith [hch, hμx, hμ, hch0, hx0]
  have hbm : b - 1 ≤ 0 ∧ -2 ≤ b - 1 := by
    rcases abs_le.mp hb with ⟨h1, h2⟩
    constructor <;> linarith
  have hshδ : -δ ≤ sh ∧ sh ≤ δ := abs_le.mp hsh
  have hB : -2 * δ ≤ sh * (b - 1) := by
    rcases le_total 0 sh with hh | hh
    · nlinarith [hbm.1, hbm.2, hshδ.2, hh]
    · nlinarith [hbm.1, hshδ.1, hh]
  nlinarith [hA, hB, hδ, hμ]

noncomputable def faPair (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i j : Fin (n + 3)) : ℝ :=
  if j = i ∨ j = finRotate (n + 3) i ∨ j = (finRotate (n + 3)).symm i then 1
  else min 1 (min (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v i)
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i)))

noncomputable def faMargin (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (n + 3) × Fin (n + 3))).prod (fun p => faPair n v p.1 p.2)

theorem fa_pair_le_one (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i j : Fin (n + 3)) :
    faPair n v i j ≤ 1 := by
  rw [faPair]
  by_cases h : (j = i ∨ j = finRotate (n + 3) i ∨ j = (finRotate (n + 3)).symm i)
  · rw [if_pos h]
  · rw [if_neg h]
    exact min_le_left _ _

theorem fa_pair_le_min (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i j : Fin (n + 3))
    (hj1 : j ≠ i) (hj2 : j ≠ (finRotate (n + 3)).symm i) (hj3 : j ≠ finRotate (n + 3) i) :
    faPair n v i j ≤
      min (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v i)
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i)) := by
  have hnot : ¬ (j = i ∨ j = finRotate (n + 3) i ∨ j = (finRotate (n + 3)).symm i) := by
    intro hh
    rcases hh with hh | hh | hh
    · exact hj1 hh
    · exact hj3 hh
    · exact hj2 hh
  rw [faPair]
  by_cases h : (j = i ∨ j = finRotate (n + 3) i ∨ j = (finRotate (n + 3)).symm i)
  · exact absurd h hnot
  · rw [if_neg h]
    exact min_le_right _ _

theorem fa_pair_pos (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hstrict : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ),
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v →
        ∀ (j m : Fin (n + 3)), m ≠ j → m ≠ finRotate (n + 3) j →
          0 < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v m)
    (hp : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v) (i j : Fin (n + 3)) :
    0 < faPair n v i j := by
  rw [faPair]
  by_cases h : (j = i ∨ j = finRotate (n + 3) i ∨ j = (finRotate (n + 3)).symm i)
  · rw [if_pos h]
    exact one_pos
  · rw [if_neg h]
    have hj1 : j ≠ i := fun hh => h (Or.inl hh)
    have hj3 : j ≠ finRotate (n + 3) i := fun hh => h (Or.inr (Or.inl hh))
    have hj2 : j ≠ (finRotate (n + 3)).symm i := fun hh => h (Or.inr (Or.inr hh))
    have ha : 0 < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v i := by
      apply hstrict n v hp j i (Ne.symm hj1)
      intro hi
      apply hj2
      rw [hi]
      exact (Equiv.symm_apply_apply (finRotate (n + 3)) j).symm
    have hb : 0 < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i) := by
      apply hstrict n v hp j (finRotate (n + 3) i)
      · intro hh
        exact hj3 hh.symm
      · intro hh
        exact hj1 ((finRotate (n + 3)).injective hh.symm)
    exact lt_min one_pos (lt_min ha hb)

theorem fa_margin_pos (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hstrict : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ),
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v →
        ∀ (j m : Fin (n + 3)), m ≠ j → m ≠ finRotate (n + 3) j →
          0 < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v m)
    (hp : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v) :
    0 < faMargin n v :=
  Finset.prod_pos (fun p _ => fa_pair_pos n v hstrict hp p.1 p.2)

theorem fa_margin_le (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hstrict : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ),
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v →
        ∀ (j m : Fin (n + 3)), m ≠ j → m ≠ finRotate (n + 3) j →
          0 < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v m)
    (hp : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v)
    (i j : Fin (n + 3)) :
    faMargin n v ≤ faPair n v i j := by
  have heq : ((Finset.univ.erase (i, j)).prod (fun p => faPair n v p.1 p.2)) * faPair n v i j
      = faMargin n v :=
    Finset.prod_erase_mul (Finset.univ : Finset (Fin (n + 3) × Fin (n + 3)))
      (fun p => faPair n v p.1 p.2) (Finset.mem_univ (i, j))
  have hrest : (Finset.univ.erase (i, j)).prod (fun p => faPair n v p.1 p.2) ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => le_of_lt (fa_pair_pos n v hstrict hp p.1 p.2))
      (fun p _ => fa_pair_le_one n v p.1 p.2)
  calc faMargin n v
      = (Finset.univ.erase (i, j)).prod (fun p => faPair n v p.1 p.2) * faPair n v i j := heq.symm
    _ ≤ faPair n v i j := mul_le_of_le_one_left (le_of_lt (fa_pair_pos n v hstrict hp i j)) hrest

theorem main :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j m : Fin (n + 3)), m ≠ j → m ≠ finRotate (n + 3) j → 0 < pgNrm n v j ⬝ᵥ v m) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i j : Fin (n + 3)) (s : ℝ), 0 ≤ s → s ≤ pgLen n v i →
      min (pgNrm n v j ⬝ᵥ v i) (pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i)) ≤ pgNrm n v j ⬝ᵥ pgPt n v i s) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i j : Fin (n + 3)) (s h : ℝ),
      j ≠ i → j ≠ (finRotate (n + 3)).symm i → j ≠ finRotate (n + 3) i →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
        pgNrm n v j ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) := by
  intro hstrict harc n v hp
  have hunit : ∀ k : Fin (n + 3), v k ⬝ᵥ v k = 1 := hp.2.1
  have hturn : ∀ k : Fin (n + 3),
      (0:ℝ) < Matrix.det ![v k, v (finRotate (n + 3) k), v (finRotate (n + 3) (finRotate (n + 3) k))] :=
    hp.2.2.2.1
  have hself : ∀ i : Fin (n + 3),
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 1 := by
    intro i
    exact (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.nrm_facts n v i hunit hturn).1
  have hbd : ∀ i j : Fin (n + 3),
      |SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i| ≤ 1 := by
    intro i j
    have e1 : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 1 := hself i
    have e2 : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j = 1 := hself j
    have n1 : 0 ≤ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j -
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) ⬝ᵥ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j -
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) :=
      fa_dot_self_nonneg _
    rw [fa_dot_sub_sq, e2, e1] at n1
    have n2 : 0 ≤ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j +
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) ⬝ᵥ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j +
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) :=
      fa_dot_self_nonneg _
    rw [fa_dot_add_sq, e2, e1] at n2
    rw [abs_le]
    constructor <;> nlinarith
  have hmpos : 0 < faMargin n v := fa_margin_pos n v hstrict hp
  refine ⟨min (faMargin n v / 8) 1, lt_min (div_pos hmpos (by norm_num)) one_pos, ?_⟩
  intro δ hδ0 hδτ i j s h hj1 hj2 hj3 hs0 hs1 hh
  have hδ8 : δ < faMargin n v / 8 := lt_of_lt_of_le hδτ (min_le_left _ _)
  have hδ1 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδτ (min_le_right _ _))
  have hhh : |h| ≤ 1 := le_of_lt (lt_of_lt_of_le hh hδ1)
  have hch : (1:ℝ) / 3 ≤ Real.cos h := fa_cos_lb h hhh
  have hsin : |Real.sin h| ≤ δ := le_trans (Real.abs_sin_le_abs : |Real.sin h| ≤ |h|) (le_of_lt hh)
  have hmpair : faMargin n v ≤ min
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v i)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i)) :=
    le_trans (fa_margin_le n v hstrict hp i j) (fa_pair_le_min n v i j hj1 hj2 hj3)
  have hmu : faMargin n v ≤
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s :=
    le_trans hmpair (harc n v hp i j s hs0 hs1)
  have hL : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
      (Real.cos h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s +
        Real.sin h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) = Real.sin h := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, fa_dot_pt n v i s, hself i,
      smul_eq_mul, smul_eq_mul]
    ring
  have hR : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
      (Real.cos h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s +
        Real.sin h • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i)
      = Real.cos h * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s) +
        Real.sin h * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hL, hR]
  exact fa_gap (faMargin n v) δ (Real.cos h) (Real.sin h)
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i s)
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i)
    hmpos hδ8 hch hsin hmu (hbd i j)


end SphereLib.Internal.Region.ConvexPolygonCellCondition.FarArcMarginBound
