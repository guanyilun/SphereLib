import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_frame of blueprint POLYCELLS2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame

-- POLYCELLS2_pl_frame: every edge frame `pgFrame n v i c` is a rotation, i.e. lies in
-- SO(3).  Its columns are the edge point, the edge direction, and the edge normal; they
-- form a right-handed orthonormal triple, rotated within the edge plane by `c`.

-- ---------- cross product bilinearity ----------
theorem pf_cross_add_left (u v w : Fin 3 → ℝ) :
    crossProduct (u + v) w = crossProduct u w + crossProduct v w := by
  rw [map_add, LinearMap.add_apply]

theorem pf_cross_smul_left (r : ℝ) (u w : Fin 3 → ℝ) :
    crossProduct (r • u) w = r • crossProduct u w := by
  rw [map_smul, LinearMap.smul_apply]

-- ---------- positivity of a nonzero vector's self dot product ----------
theorem pf_dot_self_pos {N : Fin 3 → ℝ} (h : N ≠ 0) : 0 < N ⬝ᵥ N := by
  have h1 : 0 ≤ N ⬝ᵥ N := by
    change 0 ≤ ∑ i : Fin 3, N i * N i
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine lt_of_le_of_ne h1 ?_
  intro he
  exact h (dotProduct_self_eq_zero.mp he.symm)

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

theorem main : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v := by
  intro n v hp i c
  obtain ⟨_, hunit, _, hturn, _⟩ := hp
  have hdet : Matrix.det ![v i, v (finRotate (n + 3) i),
        v (finRotate (n + 3) (finRotate (n + 3) i))]
      = v (finRotate (n + 3) (finRotate (n + 3) i)) ⬝ᵥ
          crossProduct (v i) (v (finRotate (n + 3) i)) := by
    calc Matrix.det ![v i, v (finRotate (n + 3) i),
          v (finRotate (n + 3) (finRotate (n + 3) i))]
        = v i ⬝ᵥ (v (finRotate (n + 3) i) ⨯₃
            v (finRotate (n + 3) (finRotate (n + 3) i))) := (triple_product_eq_det _ _ _).symm
      _ = v (finRotate (n + 3) i) ⬝ᵥ
          (v (finRotate (n + 3) (finRotate (n + 3) i)) ⨯₃ v i) :=
          triple_product_permutation _ _ _
      _ = v (finRotate (n + 3) (finRotate (n + 3) i)) ⬝ᵥ
          (v i ⨯₃ v (finRotate (n + 3) i)) := triple_product_permutation _ _ _
  have hne : crossProduct (v i) (v (finRotate (n + 3) i)) ≠ 0 := by
    have hpos' : (0:ℝ) < Matrix.det ![v i, v (finRotate (n + 3) i),
        v (finRotate (n + 3) (finRotate (n + 3) i))] := hturn i
    intro h
    rw [h, dotProduct_zero] at hdet
    linarith
  have hNpos : (0:ℝ) < crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i)) := pf_dot_self_pos hne
  obtain ⟨hNrm, hNu, hTt, hTu, hTn⟩ :=
    pf_nrm_tng (v i) (v (finRotate (n + 3) i)) (pgNrm n v i) (hunit i) hNpos rfl
  change (Matrix.of fun r col =>
      (![Real.cos c • v i + Real.sin c • pgTng n v i,
        -Real.sin c • v i + Real.cos c • pgTng n v i, pgNrm n v i] col) r) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ
  refine pf_frame_SO3
      ![Real.cos c • v i + Real.sin c • pgTng n v i,
        -Real.sin c • v i + Real.cos c • pgTng n v i, pgNrm n v i] ?_ ?_ ?_
  · exact pf_diag (v i) (pgTng n v i) (pgNrm n v i) c (hunit i) hTt hNrm hTu hNu hTn
  · exact pf_off (v i) (pgTng n v i) (pgNrm n v i) c (hunit i) hTt hNrm hTu hNu hTn
  · exact pf_det (v i) (pgTng n v i) (pgNrm n v i) c (hunit i) hTt hNrm hTu hNu hTn rfl


end SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame
