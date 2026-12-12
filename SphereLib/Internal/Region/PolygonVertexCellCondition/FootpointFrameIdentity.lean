import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs

/-! leaf PGCELLS_whole_pn_layout_pn_feet_pf_frame of blueprint PGCELLS_whole_pn_layout_pn_feet -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointFrameIdentity

theorem pf_cross_add_left (u v w : Fin 3 → ℝ) :
    crossProduct (u + v) w = crossProduct u w + crossProduct v w := by
  rw [map_add, LinearMap.add_apply]

theorem pf_cross_smul_left (r : ℝ) (u w : Fin 3 → ℝ) :
    crossProduct (r • u) w = r • crossProduct u w := by
  rw [map_smul, LinearMap.smul_apply]

theorem pf_dot_self_pos {N : Fin 3 → ℝ} (h : N ≠ 0) : 0 < N ⬝ᵥ N := by
  have h1 : 0 ≤ N ⬝ᵥ N := by
    change 0 ≤ ∑ i : Fin 3, N i * N i
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine lt_of_le_of_ne h1 ?_
  intro he
  exact h (dotProduct_self_eq_zero.mp he.symm)

/-- Consecutive unit vertices whose dot product is strictly between -1 and 1 have a
nonzero cross product: `|a x b|^2 = (a.a)(b.b) - (a.b)^2 = 1 - (a.b)^2 > 0`. -/
theorem pf_cross_self_pos (a b : Fin 3 → ℝ) (haa : a ⬝ᵥ a = 1) (hbb : b ⬝ᵥ b = 1)
    (hlo : -1 < a ⬝ᵥ b) (hhi : a ⬝ᵥ b < 1) :
    0 < crossProduct a b ⬝ᵥ crossProduct a b := by
  have hba : b ⬝ᵥ a = a ⬝ᵥ b := by rw [dotProduct_comm]
  have hkey := cross_dot_cross a b a b
  rw [haa, hbb, hba] at hkey
  rw [hkey]
  nlinarith

/-- Same fact as `pf_cross_self_pos`, in the form `a x b <> 0`. -/
theorem pf_cross_ne (a b : Fin 3 → ℝ) (haa : a ⬝ᵥ a = 1) (hbb : b ⬝ᵥ b = 1)
    (hlo : -1 < a ⬝ᵥ b) (hhi : a ⬝ᵥ b < 1) : crossProduct a b ≠ 0 := by
  have hpos : (0:ℝ) < crossProduct a b ⬝ᵥ crossProduct a b :=
    pf_cross_self_pos a b haa hbb hlo hhi
  intro hz
  apply ne_of_gt hpos
  rw [hz, dotProduct_zero]

/-- The normalised normal `nn = |a x b|^-1 * (a x b)` and the tangent `nn x a` attached to `a`
are an orthonormal pair, with the tangent unit and orthogonal to both. -/
theorem pf_nrm_tng (a b nn : Fin 3 → ℝ) (haa : a ⬝ᵥ a = 1)
    (hpos : (0:ℝ) < crossProduct a b ⬝ᵥ crossProduct a b)
    (hnn : nn = (Real.sqrt (crossProduct a b ⬝ᵥ crossProduct a b))⁻¹ • crossProduct a b) :
    nn ⬝ᵥ nn = 1 ∧ nn ⬝ᵥ a = 0 ∧
      (crossProduct nn a) ⬝ᵥ crossProduct nn a = 1 ∧
      (crossProduct nn a) ⬝ᵥ a = 0 ∧ (crossProduct nn a) ⬝ᵥ nn = 0 := by
  rw [hnn]
  set N := crossProduct a b with hN
  set r := Real.sqrt (N ⬝ᵥ N) with hr
  have hNpos : (0:ℝ) < N ⬝ᵥ N := hpos
  have hrpos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hNpos
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have hrr : r * r = N ⬝ᵥ N := by rw [hr]; exact Real.mul_self_sqrt (le_of_lt hNpos)
  have hNaN : N ⬝ᵥ a = 0 := by rw [dotProduct_comm, hN, dot_self_cross]
  have h1 : (r⁻¹ • N) ⬝ᵥ (r⁻¹ • N) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, ← hrr]
    simp only [smul_eq_mul]
    calc r⁻¹ * (r⁻¹ * (r * r)) = (r⁻¹ * r) * (r⁻¹ * r) := by ring
      _ = (1:ℝ) * 1 := by rw [inv_mul_cancel₀ hr0]
      _ = 1 := by ring
  have h2 : (r⁻¹ • N) ⬝ᵥ a = 0 := by simp [hNaN]
  have h3 : crossProduct (r⁻¹ • N) a ⬝ᵥ crossProduct (r⁻¹ • N) a = 1 := by
    rw [cross_dot_cross, h1, haa, h2]
    have hcomm : a ⬝ᵥ (r⁻¹ • N) = 0 := by rw [dotProduct_comm, h2]
    rw [hcomm]
    ring
  have h4 : crossProduct (r⁻¹ • N) a ⬝ᵥ a = 0 := by rw [dotProduct_comm, dot_cross_self]
  have h5 : crossProduct (r⁻¹ • N) a ⬝ᵥ (r⁻¹ • N) = 0 := by rw [dotProduct_comm, dot_self_cross]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The three vectors `cos c * u + sin c * t`, `-sin c * u + cos c * t`, `nn` have unit
self dot products. -/
theorem pf_diag (u t nn : Fin 3 → ℝ) (c : ℝ)
    (huu : u ⬝ᵥ u = 1) (htt : t ⬝ᵥ t = 1) (hnn : nn ⬝ᵥ nn = 1)
    (htu : t ⬝ᵥ u = 0) (hnu : nn ⬝ᵥ u = 0) (htn : t ⬝ᵥ nn = 0) :
    ∀ r : Fin 3,
      (![Real.cos c • u + Real.sin c • t, -Real.sin c • u + Real.cos c • t, nn] :
        Fin 3 → Fin 3 → ℝ) r ⬝ᵥ
        (![Real.cos c • u + Real.sin c • t, -Real.sin c • u + Real.cos c • t, nn] :
          Fin 3 → Fin 3 → ℝ) r = 1 := by
  have hut : u ⬝ᵥ t = 0 := by rw [dotProduct_comm, htu]
  have hun : u ⬝ᵥ nn = 0 := by rw [dotProduct_comm, hnu]
  have htn' : nn ⬝ᵥ t = 0 := by rw [dotProduct_comm, htn]
  intro r
  fin_cases r <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals
    simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      huu, htt, hnn, hut, hun, htu, hnu, htn, htn', smul_eq_mul]
  all_goals nlinarith [Real.cos_sq_add_sin_sq c]

/-- Off the diagonal the same three vectors are orthogonal; on the diagonal the first
alternative holds trivially, which is all the caller needs. -/
theorem pf_off (u t nn : Fin 3 → ℝ) (c : ℝ)
    (huu : u ⬝ᵥ u = 1) (htt : t ⬝ᵥ t = 1) (hnn : nn ⬝ᵥ nn = 1)
    (htu : t ⬝ᵥ u = 0) (hnu : nn ⬝ᵥ u = 0) (htn : t ⬝ᵥ nn = 0) :
    ∀ p q : Fin 3, p = q ∨
      (![Real.cos c • u + Real.sin c • t, -Real.sin c • u + Real.cos c • t, nn] :
        Fin 3 → Fin 3 → ℝ) p ⬝ᵥ
        (![Real.cos c • u + Real.sin c • t, -Real.sin c • u + Real.cos c • t, nn] :
          Fin 3 → Fin 3 → ℝ) q = 0 := by
  have hut : u ⬝ᵥ t = 0 := by rw [dotProduct_comm, htu]
  have hun : u ⬝ᵥ nn = 0 := by rw [dotProduct_comm, hnu]
  have htn' : nn ⬝ᵥ t = 0 := by rw [dotProduct_comm, htn]
  intro p q
  fin_cases p <;> fin_cases q <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals first
    | exact Or.inl rfl
    | simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        huu, htt, hnn, hut, hun, htu, hnu, htn, htn', smul_eq_mul]
  all_goals nlinarith [Real.cos_sq_add_sin_sq c]

/-- The determinant of the three columns is one: `t = nn x u` makes `(u, t, nn)` a
right-handed orthonormal triple, and rotating the first two columns in their plane
preserves the determinant. -/
theorem pf_det (u t nn : Fin 3 → ℝ) (c : ℝ)
    (huu : u ⬝ᵥ u = 1) (htt : t ⬝ᵥ t = 1) (hnn : nn ⬝ᵥ nn = 1)
    (htu : t ⬝ᵥ u = 0) (hnu : nn ⬝ᵥ u = 0) (htn : t ⬝ᵥ nn = 0)
    (hT : t = crossProduct nn u) :
    Matrix.det ![Real.cos c • u + Real.sin c • t, -Real.sin c • u + Real.cos c • t, nn] = 1 := by
  have hut : u ⬝ᵥ t = 0 := by rw [dotProduct_comm, htu]
  have hun : u ⬝ᵥ nn = 0 := by rw [dotProduct_comm, hnu]
  rw [← triple_product_eq_det (Real.cos c • u + Real.sin c • t)
      (-Real.sin c • u + Real.cos c • t) nn]
  have hcu : u ⨯₃ nn = -t := by
    rw [(cross_anticomm nn u).symm, hT]
  have htnn : t ⨯₃ nn = u := by
    rw [hT, cross_cross_eq_smul_sub_smul, hnn, hun]
    simp only [one_smul, zero_smul, sub_zero]
  have hcross : (-Real.sin c • u + Real.cos c • t) ⨯₃ nn
      = Real.sin c • t + Real.cos c • u := by
    rw [pf_cross_add_left, pf_cross_smul_left, pf_cross_smul_left, hcu, htnn]
    simp only [smul_neg, neg_smul, neg_neg]
  rw [hcross]
  simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    huu, hut, htt, htu, smul_eq_mul]
  nlinarith [Real.cos_sq_add_sin_sq c]

/-- The matrix whose columns are `W 0, W 1, W 2` is a rotation whenever those three
vectors are orthonormal and `det W = 1`. -/
theorem pf_frame_SO3 (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hd : ∀ r : Fin 3, W r ⬝ᵥ W r = 1)
    (ho : ∀ p q : Fin 3, p = q ∨ W p ⬝ᵥ W q = 0)
    (hdet : Matrix.det W = 1) :
    (Matrix.of fun r col => (W col) r) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hgram : ∀ p q : Fin 3, W p ⬝ᵥ W q = if p = q then (1:ℝ) else 0 := by
    intro p q
    by_cases hpq : p = q
    · rw [if_pos hpq, hpq]
      exact hd q
    · rw [if_neg hpq]
      rcases ho p q with h | h
      · exact absurd h hpq
      · exact h
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply]
    have hk : (∑ k : Fin 3, (fun r col => (W col) r) k p * (fun r col => (W col) r) k q)
        = W p ⬝ᵥ W q := rfl
    rw [hk]
    exact hgram p q
  · have hdet' : (Matrix.of fun r col => (W col) r).det = W.transpose.det := rfl
    rw [hdet', Matrix.det_transpose]
    exact hdet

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
SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plFrame n v := by
  intro n v q
  intro nx cone
  intro hunit hadj hcone badj hdet
  intro crosses Om Peri
  intro i c
  have hNpos : (0:ℝ) < crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i)) :=
    pf_cross_self_pos (v i) (v (finRotate (n + 3) i)) (hunit i)
      (hunit (finRotate (n + 3) i)) (hadj i).1 (hadj i).2
  obtain ⟨hNrm, hNu, hTt, hTu, hTn⟩ :=
    pf_nrm_tng (v i) (v (finRotate (n + 3) i)) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (hunit i) hNpos rfl
  change (Matrix.of fun r col =>
      (![Real.cos c • v i + Real.sin c • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i,
        -Real.sin c • v i + Real.cos c • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i] col) r) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ
  refine pf_frame_SO3
      ![Real.cos c • v i + Real.sin c • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i,
        -Real.sin c • v i + Real.cos c • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i] ?_ ?_ ?_
  · exact pf_diag (v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) c (hunit i) hTt hNrm hTu hNu hTn
  · exact pf_off (v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) c (hunit i) hTt hNrm hTu hNu hTn
  · exact pf_det (v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) c (hunit i) hTt hNrm hTu hNu hTn rfl


end SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointFrameIdentity
