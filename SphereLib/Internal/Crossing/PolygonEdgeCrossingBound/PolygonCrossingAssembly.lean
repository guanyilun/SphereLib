import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
import SphereLib.Internal.CapMoments.RotatedCapMomentInvariance
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.CapMoments.RegionPatchGramMatrix
open Matrix
open SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs

/-! leaf PGCROSS2_pg_assemble of blueprint PGCROSS2 -/

namespace SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly

-- ============================================================
-- PGCROSS_whole: algebraic helpers (Cramer's rule for Fin 3).
-- The hypothesis `Matrix.det ![q, v i, v (nx i)] ≠ 0` says the three vectors form a
-- basis of `Fin 3 → ℝ`; `crosses x i` says x is a strictly positive combination of
-- `-q, v i, v (nx i)`.  These lemmas make the coefficient extraction exact.
-- ============================================================

/-- Cramer's rule, first coordinate. -/
theorem pg_cramer_comp0 (q v w x : Fin 3 → ℝ) :
    Matrix.det ![q, v, w] * x 0 =
      Matrix.det ![x, v, w] * q 0 + Matrix.det ![q, x, w] * v 0 + Matrix.det ![q, v, x] * w 0 := by
  rw [← triple_product_eq_det q v w, ← triple_product_eq_det x v w,
    ← triple_product_eq_det q x w, ← triple_product_eq_det q v x]
  simp only [Matrix.vec3_dotProduct, cross_apply]
  dsimp only [Matrix.cons_val]
  ring

/-- Cramer's rule, second coordinate. -/
theorem pg_cramer_comp1 (q v w x : Fin 3 → ℝ) :
    Matrix.det ![q, v, w] * x 1 =
      Matrix.det ![x, v, w] * q 1 + Matrix.det ![q, x, w] * v 1 + Matrix.det ![q, v, x] * w 1 := by
  rw [← triple_product_eq_det q v w, ← triple_product_eq_det x v w,
    ← triple_product_eq_det q x w, ← triple_product_eq_det q v x]
  simp only [Matrix.vec3_dotProduct, cross_apply]
  dsimp only [Matrix.cons_val]
  ring

/-- Cramer's rule, third coordinate. -/
theorem pg_cramer_comp2 (q v w x : Fin 3 → ℝ) :
    Matrix.det ![q, v, w] * x 2 =
      Matrix.det ![x, v, w] * q 2 + Matrix.det ![q, x, w] * v 2 + Matrix.det ![q, v, x] * w 2 := by
  rw [← triple_product_eq_det q v w, ← triple_product_eq_det x v w,
    ← triple_product_eq_det q x w, ← triple_product_eq_det q v x]
  simp only [Matrix.vec3_dotProduct, cross_apply]
  dsimp only [Matrix.cons_val]
  ring

/-- Cramer's rule in vector form: `det ![q,v,w] • x` expands in the row basis. -/
theorem pg_cramer_vec (q v w x : Fin 3 → ℝ) :
    Matrix.det ![q, v, w] • x =
      Matrix.det ![x, v, w] • q + Matrix.det ![q, x, w] • v + Matrix.det ![q, v, x] • w := by
  funext j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  fin_cases j
  · exact pg_cramer_comp0 q v w x
  · exact pg_cramer_comp1 q v w x
  · exact pg_cramer_comp2 q v w x

/-- Cramer's rule, coordinate form. -/
theorem pg_cramer_row (q v w x : Fin 3 → ℝ) (j : Fin 3) :
    Matrix.det ![q, v, w] * x j =
      Matrix.det ![x, v, w] * q j + Matrix.det ![q, x, w] * v j + Matrix.det ![q, v, x] * w j := by
  have h := congrFun (pg_cramer_vec q v w x) j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h
  exact h

/-- Solving `D * x = A * q + B * v + C * w` for `x` when `D ≠ 0`. -/
theorem pg_solve3 {D A B C qj vj wj xj : ℝ} (hD : D ≠ 0)
    (h : D * xj = A * qj + B * vj + C * wj) :
    xj = (A / D) * qj + (B / D) * vj + (C / D) * wj := by
  have hstep : xj = (A * qj + B * vj + C * wj) / D := by
    rw [← h]
    field_simp [hD]
  rw [hstep]
  field_simp [hD]

/-- The crossing predicate of the statement, isolated. -/
def pgCrosses (q v w x : Fin 3 → ℝ) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) + b • v + c • w

/-- Cyclic permutation of the rows of a 3x3 determinant. -/
theorem pg_det_cyclic (a b c : Fin 3 → ℝ) : Matrix.det ![a, b, c] = Matrix.det ![c, a, b] :=
  calc Matrix.det ![a, b, c] = a ⬝ᵥ crossProduct b c := (triple_product_eq_det a b c).symm
    _ = b ⬝ᵥ crossProduct c a := triple_product_permutation a b c
    _ = c ⬝ᵥ crossProduct a b := triple_product_permutation b c a
    _ = Matrix.det ![c, a, b] := triple_product_eq_det c a b

/-- The coefficients of a representation are read off by Cramer's rule. -/
theorem pg_det_of_rep (q v w x : Fin 3 → ℝ) (c₀ c₁ c₂ : ℝ)
    (h : x = c₀ • q + c₁ • v + c₂ • w) :
    Matrix.det ![x, v, w] = c₀ * Matrix.det ![q, v, w] ∧
    Matrix.det ![q, x, w] = c₁ * Matrix.det ![q, v, w] ∧
    Matrix.det ![q, v, x] = c₂ * Matrix.det ![q, v, w] := by
  have h1 : x ⬝ᵥ crossProduct v w =
      c₀ • (q ⬝ᵥ crossProduct v w) + c₁ • (v ⬝ᵥ crossProduct v w) +
        c₂ • (w ⬝ᵥ crossProduct v w) := by
    rw [h, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct]
  have h2 : x ⬝ᵥ crossProduct w q =
      c₀ • (q ⬝ᵥ crossProduct w q) + c₁ • (v ⬝ᵥ crossProduct w q) +
        c₂ • (w ⬝ᵥ crossProduct w q) := by
    rw [h, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct]
  have h3 : x ⬝ᵥ crossProduct q v =
      c₀ • (q ⬝ᵥ crossProduct q v) + c₁ • (v ⬝ᵥ crossProduct q v) +
        c₂ • (w ⬝ᵥ crossProduct q v) := by
    rw [h, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct]
  simp only [dot_self_cross, dot_cross_self, smul_eq_mul, mul_zero,
    add_zero, zero_add] at h1 h2 h3
  rw [triple_product_eq_det x v w, triple_product_eq_det q v w] at h1
  rw [triple_product_eq_det x w q, triple_product_eq_det v w q] at h2
  rw [triple_product_eq_det x q v, triple_product_eq_det w q v] at h3
  rw [pg_det_cyclic x w q, pg_det_cyclic v w q] at h2
  rw [← pg_det_cyclic q v x, ← pg_det_cyclic q v w] at h3
  exact ⟨h1, h2, h3⟩

/-- The marker `q` is never crossed: `pgCrosses q v w q` is false when the three
vectors form a basis.  Geometrically `q` lies outside every fan triangle, i.e. `q` is
not in Omega: the reference point fixing which side of the polygon is Omega. -/
theorem pg_no_cross_at_marker (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    ¬ pgCrosses q v w q := by
  intro h
  obtain ⟨a, b, c, ha, hb, hc, hx⟩ := h
  have h1 : a • -q + b • v + c • w = (-a) • q + b • v + c • w := by
    rw [smul_neg, ← neg_smul]
  have hrep : q = (-a) • q + b • v + c • w := hx.trans h1
  obtain ⟨d1, _, _⟩ := pg_det_of_rep q v w q (-a) b c hrep
  have hsum : (1 + a) * Matrix.det ![q, v, w] = 0 := by nlinarith [d1]
  have h1a : (0:ℝ) < 1 + a := by positivity
  rw [mul_eq_zero] at hsum
  rcases hsum with hsum | hsum
  · exact absurd hsum (ne_of_gt h1a)
  · exact hd hsum

/-- `crosses` is exactly the sign pattern of the three Cramer determinants. -/
theorem pg_crosses_iff (q v w x : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    pgCrosses q v w x ↔
      Matrix.det ![q, v, w] * Matrix.det ![x, v, w] < 0 ∧
      0 < Matrix.det ![q, v, w] * Matrix.det ![q, x, w] ∧
      0 < Matrix.det ![q, v, w] * Matrix.det ![q, v, x] := by
  constructor
  · intro h
    obtain ⟨a, b, c, ha, hb, hc, hx⟩ := h
    have hx' : x = (-a) • q + b • v + c • w := by
      rw [hx, smul_neg, ← neg_smul]
    obtain ⟨d1, d2, d3⟩ := pg_det_of_rep q v w x (-a) b c hx'
    have hD2 : 0 < Matrix.det ![q, v, w] ^ 2 := sq_pos_of_ne_zero hd
    refine ⟨?_, ?_, ?_⟩
    · rw [d1]
      have hc1 : Matrix.det ![q, v, w] * (-a * Matrix.det ![q, v, w]) =
          -a * Matrix.det ![q, v, w] ^ 2 := by ring
      rw [hc1]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hD2
    · rw [d2]
      have hc2 : Matrix.det ![q, v, w] * (b * Matrix.det ![q, v, w]) =
          b * Matrix.det ![q, v, w] ^ 2 := by ring
      rw [hc2]
      exact mul_pos hb hD2
    · rw [d3]
      have hc3 : Matrix.det ![q, v, w] * (c * Matrix.det ![q, v, w]) =
          c * Matrix.det ![q, v, w] ^ 2 := by ring
      rw [hc3]
      exact mul_pos hc hD2
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    have hs0 : Matrix.det ![x, v, w] / Matrix.det ![q, v, w] < 0 := by
      rcases (mul_neg_iff).1 h1 with ⟨hDp, hxp⟩ | ⟨hDn, hxn⟩
      · exact div_neg_of_neg_of_pos hxp hDp
      · exact div_neg_of_pos_of_neg hxn hDn
    have hs1 : 0 < Matrix.det ![q, x, w] / Matrix.det ![q, v, w] := by
      rcases (mul_pos_iff).1 h2 with ⟨hDp, hxp⟩ | ⟨hDn, hxn⟩
      · exact div_pos hxp hDp
      · exact div_pos_of_neg_of_neg hxn hDn
    have hs2 : 0 < Matrix.det ![q, v, x] / Matrix.det ![q, v, w] := by
      rcases (mul_pos_iff).1 h3 with ⟨hDp, hxp⟩ | ⟨hDn, hxn⟩
      · exact div_pos hxp hDp
      · exact div_pos_of_neg_of_neg hxn hDn
    have hrep : x = (Matrix.det ![x, v, w] / Matrix.det ![q, v, w]) • q +
        (Matrix.det ![q, x, w] / Matrix.det ![q, v, w]) • v +
        (Matrix.det ![q, v, x] / Matrix.det ![q, v, w]) • w := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact pg_solve3 hd (pg_cramer_row q v w x j)
    refine ⟨-(Matrix.det ![x, v, w] / Matrix.det ![q, v, w]),
      Matrix.det ![q, x, w] / Matrix.det ![q, v, w],
      Matrix.det ![q, v, x] / Matrix.det ![q, v, w],
      neg_pos.mpr hs0, hs1, hs2, ?_⟩
    have hgoal : (-(Matrix.det ![x, v, w] / Matrix.det ![q, v, w])) • (-q) +
        (Matrix.det ![q, x, w] / Matrix.det ![q, v, w]) • v +
        (Matrix.det ![q, v, x] / Matrix.det ![q, v, w]) • w =
        (Matrix.det ![x, v, w] / Matrix.det ![q, v, w]) • q +
        (Matrix.det ![q, x, w] / Matrix.det ![q, v, w]) • v +
        (Matrix.det ![q, v, x] / Matrix.det ![q, v, w]) • w := by
      simp
    rw [hgoal]
    exact hrep

/-- `crosses` only sees the direction of `x`. -/
theorem pg_crosses_scale (q v w x : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s) :
    pgCrosses q v w (s • x) ↔ pgCrosses q v w x := by
  constructor
  · intro h
    obtain ⟨a, b, c, ha, hb, hc, hx⟩ := h
    refine ⟨a / s, b / s, c / s, div_pos ha hs, div_pos hb hs, div_pos hc hs, ?_⟩
    have hs0 : s ≠ 0 := ne_of_gt hs
    have h1 : x = s⁻¹ • (s • x) := by rw [inv_smul_smul₀ hs0]
    rw [h1, hx, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      inv_mul_eq_div, inv_mul_eq_div, inv_mul_eq_div]
  · intro h
    obtain ⟨a, b, c, ha, hb, hc, hx⟩ := h
    refine ⟨s * a, s * b, s * c, mul_pos hs ha, mul_pos hs hb, mul_pos hs hc, ?_⟩
    rw [hx, smul_add, smul_add, smul_smul, smul_smul, smul_smul]

/-- Each edge length is strictly between 0 and pi. -/
theorem pg_arccos_mem (t : ℝ) (ht : -1 < t) (ht' : t < 1) :
    0 < Real.arccos t ∧ Real.arccos t < Real.pi :=
  ⟨Real.arccos_pos.mpr ht', Real.arccos_lt_pi.mpr ht⟩

/-- The perimeter constant of the statement is positive and at most `(n+3) * pi`. -/
theorem pg_P_bounds (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (h : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1) :
    0 < ∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) ∧
      (∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))) ≤
        ((n + 3 : ℕ) : ℝ) * Real.pi := by
  have hterm : ∀ i, 0 < Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) := by
    intro i
    exact (pg_arccos_mem (v i ⬝ᵥ v (finRotate (n + 3) i)) (h i).1 (h i).2).1
  have hterm' : ∀ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) ≤ Real.pi := by
    intro i
    exact Real.arccos_le_pi _
  refine ⟨Finset.sum_pos (fun i _ => hterm i)
    ⟨(⟨0, by omega⟩ : Fin (n + 3)), Finset.mem_univ _⟩, ?_⟩
  have hsum : (∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))) ≤
      ∑ i : Fin (n + 3), Real.pi := Finset.sum_le_sum fun i _ => hterm' i
  have hcount : (∑ i : Fin (n + 3), Real.pi) = ((n + 3 : ℕ) : ℝ) * Real.pi := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hcount] at hsum
  exact hsum

theorem pg_three_open (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    IsOpen {x | pgCrosses q v w x} := by
  let D := Matrix.det ![q, v, w]
  have hdet (a b : Fin 3 → ℝ) : Continuous (fun x : Fin 3 → ℝ => Matrix.det ![x, a, b]) := by
    simp only [← triple_product_eq_det, Matrix.vec3_dotProduct]
    fun_prop
  have h0 : Continuous (fun x : Fin 3 → ℝ => D * Matrix.det ![x, v, w]) :=
    continuous_const.mul (hdet v w)
  have h1 : Continuous (fun x : Fin 3 → ℝ => D * Matrix.det ![q, x, w]) := by
    have h : Continuous (fun x : Fin 3 → ℝ => D * Matrix.det ![x, w, q]) :=
      continuous_const.mul (hdet w q)
    convert h using 1
    funext x
    rw [pg_det_cyclic x w q]
  have h2 : Continuous (fun x : Fin 3 → ℝ => D * Matrix.det ![q, v, x]) := by
    have h : Continuous (fun x : Fin 3 → ℝ => D * Matrix.det ![x, q, v]) :=
      continuous_const.mul (hdet q v)
    convert h using 1
    funext x
    rw [pg_det_cyclic q v x]
  have eq : {x | pgCrosses q v w x} =
      {x | D * Matrix.det ![x, v, w] < 0} ∩
        ({x | 0 < D * Matrix.det ![q, x, w]} ∩ {x | 0 < D * Matrix.det ![q, v, x]}) := by
    ext x
    exact pg_crosses_iff q v w x hd
  rw [eq]
  exact (isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2))

theorem pg_card_meas {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (S : ι → Set α) (hS : ∀ i, MeasurableSet (S i)) :
    Measurable (fun x : α => Nat.card {i // x ∈ S i}) := by
  classical
  have eq (x : α) : Nat.card {i // x ∈ S i} = ∑ i, (S i).indicator (fun _ => (1 : ℕ)) x := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.filter (fun i => x ∈ S i)) (by simp)]
    exact (Finset.sum_boole (fun i => x ∈ S i) Finset.univ).symm
  simp_rw [eq]
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hS i))

theorem pg_region_meas {ι : Type*} [Fintype ι] (nx : ι → ι) (v : ι → Fin 3 → ℝ)
    (q : Fin 3 → ℝ) (hdet : ∀ i, Matrix.det ![q, v i, v (nx i)] ≠ 0) :
    MeasurableSet {p : ℝ × ℝ | Odd (Nat.card {i //
      pgCrosses q (v i) (v (nx i)) (SphereLib.Slepian.toSphere p.1 p.2)})} := by
  let S : ι → Set (ℝ × ℝ) := fun i =>
    {p | pgCrosses q (v i) (v (nx i)) (SphereLib.Slepian.toSphere p.1 p.2)}
  have hS (i : ι) : MeasurableSet (S i) :=
    (pg_three_open q (v i) (v (nx i)) (hdet i)).measurableSet.preimage
      SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_toSphere_meas
  exact (MeasurableSet.of_discrete (s := {k : ℕ | Odd k})).preimage (pg_card_meas S hS)

theorem pg_det_first_cont (v w : Fin 3 → ℝ) :
    Continuous (fun x : Fin 3 → ℝ => Matrix.det ![x, v, w]) := by
  simp only [← triple_product_eq_det, Matrix.vec3_dotProduct]
  fun_prop

 theorem pg_det_mid_cont (q w : Fin 3 → ℝ) :
    Continuous (fun x : Fin 3 → ℝ => Matrix.det ![q, x, w]) := by
  convert pg_det_first_cont w q using 1
  funext x
  exact (pg_det_cyclic x w q).symm

 theorem pg_det_last_cont (q v : Fin 3 → ℝ) :
    Continuous (fun x : Fin 3 → ℝ => Matrix.det ![q, v, x]) := by
  convert pg_det_first_cont q v using 1
  funext x
  exact pg_det_cyclic q v x

 theorem pg_det_swap_last (q v y : Fin 3 → ℝ) :
    Matrix.det ![q, y, v] = -Matrix.det ![q, v, y] := by
  rw [← triple_product_eq_det q y v, ← triple_product_eq_det q v y]
  simp only [Matrix.vec3_dotProduct, cross_apply]
  dsimp only [Matrix.cons_val]
  ring

/-- The two incident cones contribute constant parity locally away from their shared plane. -/
theorem pg_spoke_pair (q u v w : Fin 3 → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : Matrix.det ![q, u, v] ≠ 0) (he : Matrix.det ![q, v, w] ≠ 0) :
    ∀ᶠ y in nhds ((-a) • q + b • v), Matrix.det ![q, v, y] ≠ 0 →
      (Odd ((@ite ℕ (pgCrosses q u v y) (Classical.propDecidable _) 1 0) +
            (@ite ℕ (pgCrosses q v w y) (Classical.propDecidable _) 1 0)) ↔
        0 < Matrix.det ![q, u, v] * Matrix.det ![q, v, w]) := by
  classical
  let x := (-a) • q + b • v
  let D := Matrix.det ![q, u, v]
  let E := Matrix.det ![q, v, w]
  have hx₁ : x = (-a) • q + (0 : ℝ) • u + b • v := by simp [x]
  have hx₂ : x = (-a) • q + b • v + (0 : ℝ) • w := by simp [x]
  obtain ⟨hD₀, _, hD₂⟩ := pg_det_of_rep q u v x (-a) 0 b hx₁
  obtain ⟨hE₀, hE₁, _⟩ := pg_det_of_rep q v w x (-a) b 0 hx₂
  have hDpos : 0 < D ^ 2 := sq_pos_of_ne_zero hd
  have hEpos : 0 < E ^ 2 := sq_pos_of_ne_zero he
  have evD₀ : ∀ᶠ y in nhds x, D * Matrix.det ![y, u, v] < 0 := by
    apply (continuous_const.mul (pg_det_first_cont u v)).continuousAt.eventually_lt
      continuous_const.continuousAt
    change D * Matrix.det ![x, u, v] < 0
    rw [hD₀]
    change D * (-a * D) < 0
    calc
      _ = -a * D ^ 2 := by ring
      _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hDpos
  have evE₀ : ∀ᶠ y in nhds x, E * Matrix.det ![y, v, w] < 0 := by
    apply (continuous_const.mul (pg_det_first_cont v w)).continuousAt.eventually_lt
      continuous_const.continuousAt
    change E * Matrix.det ![x, v, w] < 0
    rw [hE₀]
    change E * (-a * E) < 0
    calc
      _ = -a * E ^ 2 := by ring
      _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hEpos
  have evD₂ : ∀ᶠ y in nhds x, 0 < D * Matrix.det ![q, u, y] := by
    apply continuous_const.continuousAt.eventually_lt
      (continuous_const.mul (pg_det_last_cont q u)).continuousAt
    change 0 < D * Matrix.det ![q, u, x]
    rw [hD₂]
    change 0 < D * (b * D)
    calc
      _ < b * D ^ 2 := mul_pos hb hDpos
      _ = _ := by ring
  have evE₁ : ∀ᶠ y in nhds x, 0 < E * Matrix.det ![q, y, w] := by
    apply continuous_const.continuousAt.eventually_lt
      (continuous_const.mul (pg_det_mid_cont q w)).continuousAt
    change 0 < E * Matrix.det ![q, x, w]
    rw [hE₁]
    change 0 < E * (b * E)
    calc
      _ < b * E ^ 2 := mul_pos hb hEpos
      _ = _ := by ring
  filter_upwards [evD₀, evE₀, evD₂, evE₁] with y d0 e0 d2 e1 hy
  let H := Matrix.det ![q, v, y]
  have bD : pgCrosses q u v y ↔ D * H < 0 := by
    rw [pg_crosses_iff q u v y hd, pg_det_swap_last q v y]
    change (D * Matrix.det ![y, u, v] < 0 ∧ 0 < D * -H ∧
      0 < D * Matrix.det ![q, u, y]) ↔ _
    simp [d0, d2, mul_neg]
  have bE : pgCrosses q v w y ↔ 0 < E * H := by
    rw [pg_crosses_iff q v w y he]
    change (E * Matrix.det ![y, v, w] < 0 ∧ 0 < E * Matrix.det ![q, y, w] ∧
      0 < E * H) ↔ _
    simp [e0, e1]
  rw [if_congr bD rfl rfl, if_congr bE rfl rfl]
  change Odd ((if D * H < 0 then 1 else 0) + (if 0 < E * H then 1 else 0)) ↔ 0 < D * E
  have hd' : D ≠ 0 := hd
  have he' : E ≠ 0 := he
  have hh' : H ≠ 0 := hy
  rcases lt_or_gt_of_ne hd' with hD | hD <;>
    rcases lt_or_gt_of_ne he' with hE | hE <;>
    rcases lt_or_gt_of_ne hh' with hH | hH <;>
    simp [mul_neg_iff, mul_pos_iff, hD, hE, hH, not_lt_of_gt hD, not_lt_of_gt hE,
      not_lt_of_gt hH]

def pgClosedCone (q v w : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ x = a • (-q) + b • v + c • w}

def pgFace (v w : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • v + b • w}

theorem pg_closedCone_eq (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    pgClosedCone q v w = {x | Matrix.det ![x, v, w] / Matrix.det ![q, v, w] ≤ 0} ∩
      ({x | 0 ≤ Matrix.det ![q, x, w] / Matrix.det ![q, v, w]} ∩
        {x | 0 ≤ Matrix.det ![q, v, x] / Matrix.det ![q, v, w]}) := by
  ext x
  change (∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ x = a • (-q) + b • v + c • w) ↔
    Matrix.det ![x, v, w] / Matrix.det ![q, v, w] ≤ 0 ∧
      0 ≤ Matrix.det ![q, x, w] / Matrix.det ![q, v, w] ∧
      0 ≤ Matrix.det ![q, v, x] / Matrix.det ![q, v, w]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hx⟩
    have hx' : x = (-a) • q + b • v + c • w := by rw [hx, neg_smul, smul_neg]
    obtain ⟨h0, h1, h2⟩ := pg_det_of_rep q v w x (-a) b c hx'
    rw [h0, h1, h2, mul_div_cancel_right₀ _ hd, mul_div_cancel_right₀ _ hd,
      mul_div_cancel_right₀ _ hd]
    exact ⟨neg_nonpos.mpr ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨-(Matrix.det ![x, v, w] / Matrix.det ![q, v, w]),
      Matrix.det ![q, x, w] / Matrix.det ![q, v, w],
      Matrix.det ![q, v, x] / Matrix.det ![q, v, w], neg_nonneg.mpr ha, hb, hc, ?_⟩
    rw [neg_smul, smul_neg, neg_neg]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact pg_solve3 hd (pg_cramer_row q v w x j)

theorem pg_closedCone_closed (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    IsClosed (pgClosedCone q v w) := by
  rw [pg_closedCone_eq q v w hd]
  exact (isClosed_le ((pg_det_first_cont v w).div_const _) continuous_const).inter
    ((isClosed_le continuous_const ((pg_det_mid_cont q w).div_const _)).inter
      (isClosed_le continuous_const ((pg_det_last_cont q v).div_const _)))

theorem pg_closure_crosses (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    closure {x | pgCrosses q v w x} = pgClosedCone q v w := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (pg_closedCone_closed q v w hd)
    rintro x ⟨a,b,c,ha,hb,hc,hx⟩
    exact ⟨a,b,c,ha.le,hb.le,hc.le,hx⟩
  · rintro x ⟨a,b,c,ha,hb,hc,hx⟩
    let f := fun t : ℝ => (a+t) • (-q) + (b+t) • v + (c+t) • w
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hx0 : f 0 = x := by simpa [f] using hx.symm
    have ht0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by simp [closure_Ioi]
    rw [← hx0]
    have hmaps : Set.MapsTo f (Set.Ioi 0) {z | pgCrosses q v w z} := by
      intro t ht
      exact ⟨a+t,b+t,c+t,add_pos_of_nonneg_of_pos ha ht,
        add_pos_of_nonneg_of_pos hb ht,add_pos_of_nonneg_of_pos hc ht,rfl⟩
    exact hmaps.closure hf ht0

theorem pg_frontier_faces (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    frontier {x | pgCrosses q v w x} =
      pgFace v w ∪ (pgFace (-q) v ∪ pgFace (-q) w) := by
  rw [frontier, (pg_three_open q v w hd).interior_eq, pg_closure_crosses q v w hd]
  ext x
  constructor
  · rintro ⟨⟨a,b,c,ha,hb,hc,hx⟩, hn⟩
    by_cases ha' : a = 0
    · exact Or.inl ⟨b,c,hb,hc,by simpa [ha'] using hx⟩
    by_cases hb' : b = 0
    · exact Or.inr (Or.inr ⟨a,c,ha,hc,by simpa [hb'] using hx⟩)
    by_cases hc' : c = 0
    · exact Or.inr (Or.inl ⟨a,b,ha,hb,by simpa [hc'] using hx⟩)
    exact False.elim (hn ⟨a,b,c,lt_of_le_of_ne ha (Ne.symm ha'),
      lt_of_le_of_ne hb (Ne.symm hb'),lt_of_le_of_ne hc (Ne.symm hc'),hx⟩)
  · intro hx
    have aux (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
        (hrep : x = a • (-q) + b • v + c • w) (hz : a = 0 ∨ b = 0 ∨ c = 0) :
        x ∈ pgClosedCone q v w \ {x | pgCrosses q v w x} := by
      refine ⟨⟨a,b,c,ha,hb,hc,hrep⟩, ?_⟩
      have hrep' : x = (-a) • q + b • v + c • w := by rw [hrep, neg_smul, smul_neg]
      obtain ⟨h0,h1,h2⟩ := pg_det_of_rep q v w x (-a) b c hrep'
      change ¬ pgCrosses q v w x
      rw [pg_crosses_iff q v w x hd, h0, h1, h2]
      rcases hz with h | h | h <;> simp [h]
    rcases hx with ⟨b,c,hb,hc,hx⟩ | ⟨a,b,ha,hb,hx⟩ | ⟨a,c,ha,hc,hx⟩
    · exact aux 0 b c le_rfl hb hc (by simpa using hx) (Or.inl rfl)
    · exact aux a b 0 ha hb le_rfl (by simpa using hx) (Or.inr (Or.inr rfl))
    · exact aux a 0 c ha le_rfl hc (by simpa using hx) (Or.inr (Or.inl rfl))


noncomputable def pgBit (p : Prop) : ℕ := @ite ℕ p (Classical.propDecidable p) 1 0

theorem pgBit_card {ι : Type*} [Fintype ι] (p : ι → Prop) :
    Nat.card {i // p i} = ∑ i, pgBit (p i) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [pgBit, Finset.sum_boole]

theorem pg_eventually_bit {X : Type*} [TopologicalSpace X] (s : Set X) {x : X}
    (h : x ∉ frontier s) : ∀ᶠ y in nhds x, pgBit (y ∈ s) = pgBit (x ∈ s) := by
  classical
  by_cases hx : x ∈ s
  · have hi := (mem_interior_iff_notMem_frontier hx).2 h
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    simp [pgBit, hx, hy]
  · have hc : x ∉ closure s := fun hcl => h ⟨hcl, fun hi => hx (interior_subset hi)⟩
    have ev : (closure s)ᶜ ∈ nhds x := isClosed_closure.isOpen_compl.mem_nhds hc
    filter_upwards [ev] with y hy
    have hn : y ∉ s := fun hs => hy (subset_closure hs)
    simp [pgBit, hx, hn]

theorem pg_not_adjacent_spokes {q v w x : Fin 3 → ℝ} (hd : Matrix.det ![q,v,w] ≠ 0)
    (hx : ¬ ∃ a : ℝ, 0 ≤ a ∧ x = a • (-q)) :
    x ∈ pgFace (-q) v → x ∉ pgFace (-q) w := by
  rintro ⟨a,b,ha,hb,hxv⟩ ⟨c,d,_,_,hxw⟩
  have h1 : x = (-a) • q + b • v + (0 : ℝ) • w := by simpa [neg_smul, smul_neg] using hxv
  have h2 : x = (-c) • q + (0 : ℝ) • v + d • w := by simpa [neg_smul, smul_neg] using hxw
  have hh := (pg_det_of_rep q v w x (-a) b 0 h1).2.1
  rw [(pg_det_of_rep q v w x (-c) 0 d h2).2.1, zero_mul] at hh
  have hb0 : b = 0 := (mul_eq_zero.mp hh.symm).resolve_right hd
  exact hx ⟨a,ha,by simpa [hb0] using hxv⟩

theorem pg_spoke_interior {q v x : Fin 3 → ℝ} (hx : x ∈ pgFace (-q) v)
    (h₁ : ¬ ∃ a : ℝ, 0 ≤ a ∧ x = a • (-q))
    (h₂ : ¬ ∃ b : ℝ, 0 ≤ b ∧ x = b • v) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x = (-a) • q + b • v := by
  rcases hx with ⟨a,b,ha,hb,hr⟩
  refine ⟨a,b,lt_of_le_of_ne ha ?_,lt_of_le_of_ne hb ?_,?_⟩
  · intro hz
    exact h₂ ⟨b,hb,by simpa [← hz] using hr⟩
  · intro hz
    exact h₁ ⟨a,ha,by simpa [← hz] using hr⟩
  · simpa [neg_smul, smul_neg] using hr

theorem pg_sum_group {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (A : ι → Prop) [DecidablePred A]
    (hn : ∀ i, A i → ¬ A (e i)) (f : ι → ℕ) :
    (∑ i, f i) = ∑ i, (if A i then f (e.symm i) + f i
      else if A (e i) then 0 else f i : ℕ) := by
  classical
  let t (i : ι) := if A i then f (e.symm i) else 0
  have h (i : ι) : f i + t i =
      (if A i then f (e.symm i) + f i else if A (e i) then 0 else f i) + t (e i) := by
    by_cases h₁ : A i
    · simp [t, h₁, hn i h₁, add_comm]
    · by_cases h₂ : A (e i) <;> simp [t, h₁, h₂]
  have he : (∑ i, t (e i)) = ∑ i, t i := Equiv.sum_comp e t
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, he] at hs
  exact Nat.add_right_cancel hs

theorem pg_odd_bit (p : Prop) : Odd (pgBit p) ↔ p := by
  by_cases h : p <;> simp [pgBit, h]

theorem pg_eventually_parity {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (v : ι → Fin 3 → ℝ) (q x : Fin 3 → ℝ)
    (hd : ∀ i, Matrix.det ![q,v i,v (e i)] ≠ 0)
    (hx : ∀ i, x ∉ pgFace (v i) (v (e i)))
    (hq : ¬ ∃ a : ℝ, 0 ≤ a ∧ x = a • (-q)) :
    ∃ k : ℕ, ∀ᶠ y in nhds x, (∀ i, Matrix.det ![q,v i,y] ≠ 0) →
      (Odd (Nat.card {i // pgCrosses q (v i) (v (e i)) y}) ↔ Odd k) := by
  classical
  let A (i : ι) := x ∈ pgFace (-q) (v i)
  let f (y : Fin 3 → ℝ) (i : ι) := pgBit (pgCrosses q (v i) (v (e i)) y)
  let term (y : Fin 3 → ℝ) (i : ι) :=
    if A i then f y (e.symm i) + f y i else if A (e i) then 0 else f y i
  let k (i : ι) := if A i then
    pgBit (0 < Matrix.det ![q,v (e.symm i),v i] * Matrix.det ![q,v i,v (e i)])
    else if A (e i) then 0 else f x i
  have hA (i : ι) : A i → ¬ A (e i) := pg_not_adjacent_spokes (hd i) hq
  have ev (i : ι) : ∀ᶠ y in nhds x, (∀ j, Matrix.det ![q,v j,y] ≠ 0) →
      term y i % 2 = k i % 2 := by
    by_cases hAi : A i
    · have hvi : ¬ ∃ b : ℝ, 0 ≤ b ∧ x = b • v i := by
        rintro ⟨b,hb,hr⟩
        exact hx i ⟨b,0,hb,le_rfl,by simpa using hr⟩
      obtain ⟨a,b,ha,hb,hr⟩ := pg_spoke_interior hAi hq hvi
      have hd' : Matrix.det ![q,v (e.symm i),v i] ≠ 0 := by simpa using hd (e.symm i)
      have hh := pg_spoke_pair q (v (e.symm i)) (v i) (v (e i)) a b ha hb hd' (hd i)
      rw [← hr] at hh
      filter_upwards [hh] with y hy hgood
      have hh' := hy (hgood i)
      have hrew : Odd (term y i) ↔ Odd (k i) := by
        rw [show k i = pgBit (0 < Matrix.det ![q, v (e.symm i), v i] *
          Matrix.det ![q, v i, v (e i)]) by simp [k, hAi], pg_odd_bit]
        simpa only [term, ite_eq_left hAi, f, pgBit, Equiv.apply_symm_apply] using hh'
      rw [Nat.odd_iff, Nat.odd_iff] at hrew
      omega
    · by_cases hAn : A (e i)
      · exact Filter.Eventually.of_forall (fun y _ => by simp [term,k,hAi,hAn])
      · have hf : x ∉ frontier {z | pgCrosses q (v i) (v (e i)) z} := by
          rw [pg_frontier_faces _ _ _ (hd i)]
          exact fun h => h.elim (hx i) (fun h' => h'.elim hAi hAn)
        filter_upwards [pg_eventually_bit _ hf] with y hy _
        have hh : f y i = f x i := hy
        simp [term,k,hAi,hAn,hh]
  have hall : ∀ᶠ y in nhds x, ∀ i, (∀ j, Matrix.det ![q,v j,y] ≠ 0) →
      term y i % 2 = k i % 2 := Filter.eventually_all.2 ev
  refine ⟨∑ i, k i, ?_⟩
  filter_upwards [hall] with y hy hgood
  rw [pgBit_card, Nat.odd_iff, Nat.odd_iff, pg_sum_group e A hA (f y)]
  change (∑ i, term y i) % 2 = 1 ↔ (∑ i, k i) % 2 = 1
  rw [Finset.sum_nat_mod _ 2 (term y), Finset.sum_nat_mod _ 2 k]
  exact Iff.of_eq (congrArg (fun z : ℕ => z % 2 = 1)
    (Finset.sum_congr rfl (fun i _ => hy i hgood)))

theorem pg_preconnected_parity {X : Type*} [TopologicalSpace X]
    {G S : Set X} (hG : Dense G) (hS : IsPreconnected S) (A : X → Prop)
    (h : ∀ x ∈ S, (∀ᶠ y in nhds x, y ∈ G → A y) ∨
      (∀ᶠ y in nhds x, y ∈ G → ¬ A y))
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hxg : x ∈ G) (hyg : y ∈ G) :
    A x ↔ A y := by
  let U := interior {z | z ∈ G → A z}
  let V := interior {z | z ∈ G → ¬ A z}
  have hd : Disjoint U V := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have hh : U ∩ V ∈ nhds z := (isOpen_interior.inter isOpen_interior).mem_nhds ⟨hz,hz'⟩
    obtain ⟨w, hwG, hw⟩ := hG.inter_nhds_nonempty hh
    exact (interior_subset hw.2 hwG) (interior_subset hw.1 hwG)
  have hcov : S ⊆ U ∪ V := by
    intro z hz
    rcases h z hz with h₁ | h₂
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr h₁)
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr h₂)
  rcases hS.subset_or_subset isOpen_interior isOpen_interior hd hcov with hU | hV
  · exact iff_of_true (interior_subset (hU hx) hxg) (interior_subset (hU hy) hyg)
  · exact iff_of_false (interior_subset (hV hx) hxg) (interior_subset (hV hy) hyg)

theorem pg_dense_affine_ne (a b : ℝ) (ha : a ≠ 0) : Dense {t : ℝ | a + t * b ≠ 0} := by
  by_cases hb : b = 0
  · simp [hb,ha, dense_univ]
  · apply (dense_compl_singleton (-a / b)).mono
    intro t ht he
    apply ht
    change t = -a / b
    apply (eq_div_iff hb).mpr
    linarith

theorem pg_det_last_affine (q v x y : Fin 3 → ℝ) (s t : ℝ) :
    Matrix.det ![q,v,s • x + t • y] =
      s * Matrix.det ![q,v,x] + t * Matrix.det ![q,v,y] := by
  rw [pg_det_cyclic q v (s • x + t • y), pg_det_cyclic q v x, pg_det_cyclic q v y]
  simp only [← triple_product_eq_det, Matrix.vec3_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pg_path_hit {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (v : ι → Fin 3 → ℝ) (q x y : Fin 3 → ℝ)
    (hd : ∀ i, Matrix.det ![q,v i,v (e i)] ≠ 0)
    (hqx : ∀ i, Matrix.det ![q,v i,x] ≠ 0) (hqy : ∀ i, Matrix.det ![q,v i,y] ≠ 0)
    (hxy : Matrix.det ![q,x,y] ≠ 0)
    (hp : Odd (Nat.card {i // pgCrosses q (v i) (v (e i)) x}))
    (hp' : ¬ Odd (Nat.card {i // pgCrosses q (v i) (v (e i)) y})) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ i, (1-t) • x + t • y ∈ pgFace (v i) (v (e i)) := by
  classical
  let f (t : ℝ) := (1-t) • x + t • y
  let G : Set ℝ := {t | ∀ i, Matrix.det ![q,v i,f t] ≠ 0}
  have hfc : Continuous f := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hde (i : ι) (t : ℝ) : Matrix.det ![q,v i,f t] =
      Matrix.det ![q,v i,x] + t * (Matrix.det ![q,v i,y] - Matrix.det ![q,v i,x]) := by
    dsimp only [f]
    rw [pg_det_last_affine]
    ring
  have hG : Dense G := by
    change Dense {t | ∀ i, Matrix.det ![q,v i,f t] ≠ 0}
    simp_rw [hde, Set.setOf_forall]
    exact dense_iInter_of_isOpen
      (fun i => (isClosed_eq (f := fun t : ℝ => Matrix.det ![q,v i,x] +
        t * (Matrix.det ![q,v i,y] - Matrix.det ![q,v i,x])) (g := fun _ => 0)
        (by fun_prop) continuous_const).isOpen_compl)
      (fun i => pg_dense_affine_ne _ _ (hqx i))
  have h0 : f 0 = x := by simp [f]
  have h1 : f 1 = y := by simp [f]
  by_contra! hhit
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ¬ ∃ a : ℝ, 0 ≤ a ∧ f t = a • (-q) := by
    rintro ⟨a, _, ha⟩
    have hleft := pg_det_last_affine q x x y (1-t) t
    have hright := pg_det_last_affine q y x y (1-t) t
    change Matrix.det ![q,x,f t] = _ at hleft
    change Matrix.det ![q,y,f t] = _ at hright
    rw [ha] at hleft hright
    have hz (w : Fin 3 → ℝ) : Matrix.det ![q,w,a • (-q)] = 0 := by
      have hs : a • (-q) = (-a) • q := by simp [neg_smul, smul_neg]
      rw [hs, ← zero_add ((-a) • q), ← zero_smul ℝ q, pg_det_last_affine]
      have h0q : Matrix.det ![q,w,q] = 0 := by
        rw [pg_det_cyclic q w q]
        exact Matrix.det_zero_of_row_eq (i := (0 : Fin 3)) (j := 1) (by decide) (by rfl)
      rw [h0q]
      ring
    have hdup (w : Fin 3 → ℝ) : Matrix.det ![q,w,w] = 0 :=
      Matrix.det_zero_of_row_eq (i := (1 : Fin 3)) (j := 2) (by decide) (by rfl)
    rw [hz x, hdup x, mul_zero, zero_add] at hleft
    rw [hz y, hdup y, mul_zero, add_zero, pg_det_swap_last q x y] at hright
    have ht0 := (mul_eq_zero.mp hleft.symm).resolve_right hxy
    have ht1 := (mul_eq_zero.mp hright.symm).resolve_right (neg_ne_zero.mpr hxy)
    linarith
  have hh (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (∀ᶠ s in nhds t, s ∈ G → Odd (Nat.card {i // pgCrosses q (v i) (v (e i)) (f s)})) ∨
      (∀ᶠ s in nhds t, s ∈ G → ¬ Odd (Nat.card {i // pgCrosses q (v i) (v (e i)) (f s)})) := by
    obtain ⟨k,hk⟩ := pg_eventually_parity e v q (f t) hd (hhit t ht) (hn t ht)
    have he := (hfc.continuousAt (x := t)).eventually hk
    by_cases hodd : Odd k
    · exact Or.inl (he.mono (fun _ hs hg => (hs hg).mpr hodd))
    · exact Or.inr (he.mono (fun _ hs hg hh' => hodd ((hs hg).mp hh')))
  have h0G : 0 ∈ G := by simpa [G,h0] using hqx
  have h1G : 1 ∈ G := by simpa [G,h1] using hqy
  have hconst := pg_preconnected_parity hG isPreconnected_Icc
    (fun t => Odd (Nat.card {i // pgCrosses q (v i) (v (e i)) (f t)})) hh
    (x := 0) (y := 1) (by simp) (by simp) h0G h1G
  rw [h0,h1] at hconst
  exact hp' (hconst.mp hp)

abbrev PgV := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV
noncomputable abbrev pgAng := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng
noncomputable abbrev pgMu := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcMu
noncomputable abbrev pgPoint := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint
noncomputable abbrev pgVec (p : ℝ × ℝ) := SphereLib.Slepian.toSphere p.1 p.2

theorem pg_north_null : pgAng {p | Real.cos p.1 = 0} = 0 := by
  let S : Set (ℝ × ℝ) := {p | Real.cos p.1 = 0}
  have hm : MeasurableSet S := (isClosed_eq (Real.continuous_cos.comp continuous_fst)
    continuous_const).measurableSet
  change pgAng S = 0
  change (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase.withDensity
    SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcDens) S = 0
  apply MeasureTheory.withDensity_absolutelyContinuous _ _
  change MeasureTheory.volume.restrict SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBox S = 0
  rw [MeasureTheory.Measure.restrict_apply hm]
  apply MeasureTheory.measure_mono_null (t := ({Real.pi / 2} : Set ℝ) ×ˢ (Set.univ : Set ℝ))
  · rintro p ⟨hp, hbox⟩
    have hθ : p.1 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hbox.1.1.le,hbox.1.2.le⟩
    have hn : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    exact ⟨StrictAntiOn.injOn Real.strictAntiOn_cos hθ hn (hp.trans Real.cos_pi_div_two.symm), Set.mem_univ _⟩
  · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    simp

theorem pg_inner_ae (u : PgV) (hu : u ≠ 0) : ∀ᵐ p ∂pgAng, inner ℝ (pgPoint p) u ≠ 0 := by
  let c : PgV := ‖u‖ • pgPoint (0,0)
  have hc : ‖u‖ = ‖c‖ := by
    simp [c, norm_smul, SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_norm]
  let R := (Submodule.orthogonal (Submodule.span ℝ {u - c})).reflection
  have hR : R u = c := Submodule.reflection_sub hc
  let T (z : PgV) : Set PgV := {w | inner ℝ w z = 0}
  have hm (z : PgV) : MeasurableSet (T z) :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hT : (R : PgV → PgV) ⁻¹' T c = T u := by
    ext w
    change inner ℝ (R w) c = 0 ↔ inner ℝ w u = 0
    rw [← hR, R.inner_map_map]
  have hμ : pgMu (T u) = pgMu (T c) := by
    rw [← hT, ← MeasureTheory.Measure.map_apply R.continuous.measurable (hm c),
      SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_mu_invariant]
  have hmap (z : PgV) : pgMu (T z) = pgAng (pgPoint ⁻¹' T z) :=
    MeasureTheory.Measure.map_apply
      SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint_cont.measurable (hm z)
  have hN : pgPoint ⁻¹' T c = {p | Real.cos p.1 = 0} := by
    ext p
    change inner ℝ (pgPoint p) c = 0 ↔ Real.cos p.1 = 0
    rw [show c = ‖u‖ • pgPoint (0,0) from rfl, real_inner_smul_right,
      SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_inner]
    simp [SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcDot, hu]
  have hnull : pgAng (pgPoint ⁻¹' T u) = 0 := by
    rw [← hmap u, hμ, hmap c, hN, pg_north_null]
  apply MeasureTheory.ae_iff.mpr
  simp only [not_not]
  exact hnull

theorem pg_det_ae (q w : Fin 3 → ℝ) (h : crossProduct q w ≠ 0) :
    ∀ᵐ p ∂pgAng, Matrix.det ![q,w,pgVec p] ≠ 0 := by
  have he (p : ℝ × ℝ) : inner ℝ (pgPoint p) (WithLp.toLp 2 (crossProduct q w) : PgV) =
      Matrix.det ![q,w,pgVec p] := by
    rw [pg_det_cyclic q w (pgVec p), ← triple_product_eq_det]
    simp [PiLp.inner_apply, dotProduct, pgPoint, SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint,
      pgVec, SphereLib.Slepian.toSphere,
      RCLike.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hn : (WithLp.toLp 2 (crossProduct q w) : PgV) ≠ 0 := by
    intro h0
    exact h (congrArg WithLp.ofLp h0)
  simpa only [he] using pg_inner_ae _ hn

theorem pg_cross_ne (q v w : Fin 3 → ℝ) (h : Matrix.det ![q,v,w] ≠ 0) :
    crossProduct q v ≠ 0 := by
  intro hc
  apply h
  rw [pg_det_cyclic q v w, ← triple_product_eq_det, hc, dotProduct_zero]

theorem pg_pair_generic {ι : Type*} [Fintype ι] [Nonempty ι] (e : Equiv.Perm ι)
    (v : ι → Fin 3 → ℝ) (q : Fin 3 → ℝ)
    (hd : ∀ i, Matrix.det ![q,v i,v (e i)] ≠ 0) :
    ∀ᵐ w ∂pgAng.prod pgAng,
      (∀ i, Matrix.det ![q,v i,pgVec w.1] ≠ 0) ∧
      (∀ i, Matrix.det ![q,v i,pgVec w.2] ≠ 0) ∧ Matrix.det ![q,pgVec w.1,pgVec w.2] ≠ 0 := by
  classical
  letI := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_finite
  have hm : Continuous pgVec := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere
  have hcont : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      Matrix.det ![q,pgVec w.1,pgVec w.2]) := by
    rw [show (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Matrix.det ![q,pgVec w.1,pgVec w.2]) =
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => q ⬝ᵥ crossProduct (pgVec w.1) (pgVec w.2)) from
        funext (fun w => (triple_product_eq_det _ _ _).symm)]
    simp only [Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    change Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      q 0 * (pgVec w.1 1 * pgVec w.2 2 - pgVec w.1 2 * pgVec w.2 1) +
      q 1 * (pgVec w.1 2 * pgVec w.2 0 - pgVec w.1 0 * pgVec w.2 2) +
      q 2 * (pgVec w.1 0 * pgVec w.2 1 - pgVec w.1 1 * pgVec w.2 0))
    fun_prop
  have hsingle (i : ι) : Continuous (fun p : ℝ × ℝ => Matrix.det ![q,v i,pgVec p]) := by
    simp_rw [pg_det_cyclic q (v i)]
    exact (pg_det_first_cont q (v i)).comp hm
  have hs : MeasurableSet {p : ℝ × ℝ | ∀ i, Matrix.det ![q,v i,pgVec p] ≠ 0} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter (fun i => ((isClosed_eq (hsingle i) continuous_const).isOpen_compl).measurableSet)
  have hh : ∀ᵐ p ∂pgAng, ∀ i, Matrix.det ![q,v i,pgVec p] ≠ 0 :=
    MeasureTheory.ae_all_iff.mpr (fun i => pg_det_ae _ _ (pg_cross_ne _ _ _ (hd i)))
  have hG : MeasurableSet {w : (ℝ × ℝ) × (ℝ × ℝ) |
      (∀ i, Matrix.det ![q,v i,pgVec w.1] ≠ 0) ∧
      (∀ i, Matrix.det ![q,v i,pgVec w.2] ≠ 0) ∧ Matrix.det ![q,pgVec w.1,pgVec w.2] ≠ 0} :=
    (measurable_fst hs).inter ((measurable_snd hs).inter
      (isClosed_eq hcont continuous_const).isOpen_compl.measurableSet)
  apply (MeasureTheory.Measure.ae_prod_iff_ae_ae (μ := pgAng) (ν := pgAng) hG).mpr
  filter_upwards [hh] with p hp
  let i : ι := Classical.choice inferInstance
  have hq : crossProduct q (pgVec p) ≠ 0 := by
    apply pg_cross_ne q (pgVec p) (v i)
    rw [pg_det_swap_last]
    exact neg_ne_zero.mpr (hp i)
  filter_upwards [hh, pg_det_ae _ _ hq] with p' hp' he
  exact ⟨hp,hp',he⟩
-- ============================================================
-- PGCROSS2_pg_assemble: measure plumbing for the assembly step.
-- The directed weight of the parity region and the weight of an edge
-- event, both as functions on pairs of coordinate points.
-- ============================================================

abbrev PgPair := (ℝ × ℝ) × (ℝ × ℝ)

/-- The edge event written through `pgFace`, for the closedness argument. -/
def pgHitA (v w : Fin 3 → ℝ) : Set PgPair :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, (1-t) • pgVec p.1 + t • pgVec p.2 ∈ pgFace v w}

/-- The `pgFace` description agrees with the statement's `pgHit`. -/
theorem pgHitA_eq (v w : Fin 3 → ℝ) :
    pgHitA v w = SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w := by
  rfl

theorem pg_face_closed (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    IsClosed (pgFace v w) := by
  have he : pgFace v w = pgClosedCone q v w ∩ {x | Matrix.det ![x, v, w] = 0} := by
    ext x
    constructor
    · rintro ⟨b,c,hb,hc,h⟩
      have hx : x = (0 : ℝ) • q + b • v + c • w := by simpa using h
      exact ⟨⟨0,b,c,le_rfl,hb,hc,by simpa using h⟩,
        by simpa using (pg_det_of_rep q v w x 0 b c hx).1⟩
    · rintro ⟨⟨a,b,c,_,hb,hc,h⟩,hz⟩
      have hx : x = (-a) • q + b • v + c • w := by rw [h, neg_smul, smul_neg]
      change Matrix.det ![x, v, w] = 0 at hz
      rw [(pg_det_of_rep q v w x (-a) b c hx).1, mul_eq_zero] at hz
      have ha : a = 0 := neg_eq_zero.mp (hz.resolve_right hd)
      exact ⟨b,c,hb,hc,by simpa [ha] using h⟩
  rw [he]
  exact (pg_closedCone_closed q v w hd).inter (isClosed_eq (pg_det_first_cont v w) continuous_const)

theorem pgHitA_closed (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    IsClosed (pgHitA v w) := by
  let S := Set.Icc (0 : ℝ) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (p : PgPair × S) := (1-(p.2 : ℝ)) • pgVec p.1.1 + (p.2 : ℝ) • pgVec p.1.2
  have hv : Continuous pgVec := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he : pgHitA v w = Prod.fst '' (f ⁻¹' pgFace v w) := by
    ext p
    constructor
    · rintro ⟨t,ht,hm⟩
      exact ⟨(p, ⟨t,ht⟩),hm,rfl⟩
    · rintro ⟨⟨p',t⟩,hm,rfl⟩
      exact ⟨t,t.property,hm⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ((pg_face_closed q v w hd).preimage hf)

/-- Measurability of the statement's edge event. -/
theorem pg_hit_meas (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0) :
    MeasurableSet (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) := by
  rw [← pgHitA_eq]
  exact (pgHitA_closed q v w hd).measurableSet

/-- The geodesic distance of a pair, as a function of the pair. -/
noncomputable def pgDist (w : PgPair) : ℝ :=
  SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2

theorem pg_dist_meas : Measurable pgDist :=
  SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas

/-- The distance is symmetric under swapping the two points. -/
theorem pg_dist_swap (p : PgPair) : pgDist (Prod.swap p) = pgDist p :=
  SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_swap p.2.1 p.2.2 p.1.1 p.1.2

/-- The directed weight of a region: `1_Ω(x) (1 - 1_Ω(y)) g(d(x,y))`. -/
noncomputable def pgWeight (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (w : PgPair) : ℝ :=
  Ω.indicator (fun _ => (1 : ℝ)) w.1 * (1 - Ω.indicator (fun _ => (1 : ℝ)) w.2) * g (pgDist w)

theorem pg_weight_meas (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (g : ℝ → ℝ) (hg : Measurable g) : Measurable (pgWeight Ω g) := by
  have hm : Measurable (Ω.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hΩ
  exact ((hm.comp measurable_fst).mul (measurable_const.sub (hm.comp measurable_snd))).mul
    (hg.comp pg_dist_meas)

theorem pg_weight_norm (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (B : ℝ) (hB : ∀ d, |g d| ≤ B)
    (w : PgPair) : ‖pgWeight Ω g w‖ ≤ B := by
  classical
  by_cases h₁ : w.1 ∈ Ω <;> by_cases h₂ : w.2 ∈ Ω <;>
    simp [pgWeight, h₁, h₂, Real.norm_eq_abs, hB, (abs_nonneg _).trans (hB (pgDist w))]

/-- The weight of an edge event: `1_E(p) g(d(p))`, in the shape of `pgEvent`. -/
noncomputable def pgEdgeW (v w : Fin 3 → ℝ) (g : ℝ → ℝ) (p : PgPair) : ℝ :=
  (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w).indicator (fun _ => (1 : ℝ)) p *
    g (pgDist p)

theorem pg_edgeW_nonneg (v w : Fin 3 → ℝ) (g : ℝ → ℝ) (hg : ∀ u, 0 ≤ g u) (p : PgPair) :
    0 ≤ pgEdgeW v w g p := by
  classical
  by_cases hp : p ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w
  · simp only [pgEdgeW, Set.indicator_of_mem hp, one_mul]
    exact hg _
  · simp only [pgEdgeW, Set.indicator_of_notMem hp, zero_mul]
    exact le_rfl

theorem pg_edgeW_norm (v w : Fin 3 → ℝ) (g : ℝ → ℝ) (B : ℝ) (hB : ∀ d, |g d| ≤ B)
    (p : PgPair) : |pgEdgeW v w g p| ≤ B := by
  classical
  by_cases hp : p ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w
  · simp only [pgEdgeW, Set.indicator_of_mem hp, one_mul]
    exact hB _
  · simp only [pgEdgeW, Set.indicator_of_notMem hp, zero_mul, abs_zero]
    exact (abs_nonneg (g (pgDist p))).trans (hB (pgDist p))
-- ============================================================
-- The bridge between the iterated interval integrals of `pgEvent`
-- and `crossingBound`, and the integral over the product measure
-- `pgAng.prod pgAng` used by the genericity lemma.
-- ============================================================

/-- The weighted pair function with the two area elements attached. -/
noncomputable def pgS (F : PgPair → ℝ) (z : PgPair) : ℝ :=
  F z * Real.sin z.1.1 * Real.sin z.2.1

theorem pgS_meas (F : PgPair → ℝ) (hF : Measurable F) : Measurable (pgS F) := by
  have h1 : Measurable (fun z : PgPair => Real.sin z.1.1) :=
    (Real.continuous_sin.comp (continuous_fst.comp continuous_fst)).measurable
  have h2 : Measurable (fun z : PgPair => Real.sin z.2.1) :=
    (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).measurable
  exact (hF.mul h1).mul h2

theorem pgS_norm (F : PgPair → ℝ) (B : ℝ) (hB : ∀ p, |F p| ≤ B) (p : PgPair) :
    |pgS F p| ≤ B := by
  have ha : |Real.sin p.1.1| ≤ 1 := Real.abs_sin_le_one _
  have hb : |Real.sin p.2.1| ≤ 1 := Real.abs_sin_le_one _
  calc |pgS F p| = |F p| * (|Real.sin p.1.1| * |Real.sin p.2.1|) := by
        simp only [pgS, abs_mul, mul_assoc]
    _ ≤ |F p| := mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ ha (abs_nonneg _) hb)
    _ ≤ B := hB p

theorem pgS_pointwise (F : PgPair → ℝ) (x y : ℝ × ℝ) :
    pgS F (x, y) = F (x, y) * Real.sin x.1 * Real.sin y.1 := by
  simp only [pgS]

/-- Iterated interval integral of a pair function against the sine area elements
equals the integral over the product of the angular measures. -/
theorem pg_bridge_gen (F : PgPair → ℝ) (hF : Measurable F) {B : ℝ} (hB : ∀ p, |F p| ≤ B) :
    (∫ p, F p ∂(pgAng.prod pgAng)) =
      SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4R
        (fun θ φ θ' φ' => F ((θ,φ),(θ',φ')) * Real.sin θ * Real.sin θ') := by
  letI := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_finite
  letI := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_finite
  have hS : Measurable (pgS F) := pgS_meas F hF
  have hSb : ∀ p, |pgS F p| ≤ B := pgS_norm F B hB
  have hB4 : SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox4 =
      SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase.prod
        SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase := by
    rw [SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_eq]
    rfl
  have hGi : MeasureTheory.Integrable (fun w : PgPair => (pgS F w : ℂ))
      SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox4 :=
    SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pg_integrable_box4
      (Complex.continuous_ofReal.measurable.comp hS)
      (fun w => by rw [Complex.norm_real]; exact hSb w)
  have hGs : ∀ θ φ, MeasureTheory.Integrable (fun q : ℝ × ℝ => (pgS F ((θ,φ),q) : ℂ))
      SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox := fun θ φ =>
    SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pg_integrable_box
      ((Complex.continuous_ofReal.measurable.comp hS).comp
        (measurable_const.prodMk measurable_id))
      (fun q => by rw [Complex.norm_real]; exact hSb ((θ,φ),q))
  have hE : SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4R
        (fun θ φ θ' φ' => pgS F ((θ,φ),(θ',φ'))) =
      ∫ w, pgS F w ∂SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox4 := by
    have h := SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4_eq
      (fun θ φ θ' φ' => (pgS F ((θ,φ),(θ',φ')) : ℂ)) hGi hGs
    rw [← SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4_ofReal,
      integral_complex_ofReal] at h
    exact Complex.ofReal_injective h
  rw [hB4] at hE
  have hFint : MeasureTheory.Integrable F (pgAng.prod pgAng) :=
    MeasureTheory.Integrable.of_bound hF.aestronglyMeasurable B
      (Filter.Eventually.of_forall hB)
  have hSint : MeasureTheory.Integrable (pgS F)
      (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase.prod
        SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) :=
    MeasureTheory.Integrable.of_bound hS.aestronglyMeasurable B
      (Filter.Eventually.of_forall hSb)
  have h1 : (∫ p, F p ∂(pgAng.prod pgAng))
      = ∫ x, (∫ y, F (x, y) ∂pgAng) ∂pgAng :=
    MeasureTheory.integral_prod F hFint
  have h2 : (∫ x, (∫ y, F (x, y) ∂pgAng) ∂pgAng)
      = ∫ x, ((∫ y, F (x, y) ∂pgAng) * Real.sin x.1) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase :=
    SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_int
      (fun x => ∫ y, F (x, y) ∂pgAng)
  have h3 : (∫ x, ((∫ y, F (x, y) ∂pgAng) * Real.sin x.1) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase)
      = ∫ x, ((∫ y, F (x, y) * Real.sin y.1 ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) * Real.sin x.1) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase := by
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change (∫ y, F (x, y) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng) * Real.sin x.1 =
      (∫ y, F (x, y) * Real.sin y.1 ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) * Real.sin x.1
    rw [SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_int]
  have h4 : (∫ x, ((∫ y, F (x, y) * Real.sin y.1 ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) * Real.sin x.1) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase)
      = ∫ x, (∫ y, (F (x, y) * Real.sin y.1) * Real.sin x.1 ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase := by
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change (∫ y, F (x, y) * Real.sin y.1 ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) * Real.sin x.1 =
      ∫ y, (F (x, y) * Real.sin y.1) * Real.sin x.1 ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase
    exact (MeasureTheory.integral_mul_const (Real.sin x.1)
      (fun y => F (x, y) * Real.sin y.1) (μ := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase)).symm
  have h5 : (∫ x, (∫ y, (F (x, y) * Real.sin y.1) * Real.sin x.1 ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase)
      = ∫ x, (∫ y, pgS F (x, y) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase := by
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    change (F (x, y) * Real.sin y.1) * Real.sin x.1 = pgS F (x, y)
    rw [pgS_pointwise]
    ring
  have h6 : (∫ x, (∫ y, pgS F (x, y) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase)
      = ∫ p, pgS F p ∂(SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase.prod
        SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) :=
    (MeasureTheory.integral_prod (pgS F) hSint).symm
  have hL : (∫ p, F p ∂(pgAng.prod pgAng))
      = ∫ p, pgS F p ∂(SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase.prod
        SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase) :=
    h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  rw [hL]
  exact hE.symm.trans rfl
-- ============================================================
-- The cover: for generic pairs, differing parity of the region
-- forces the chord through some edge cone.  Symmetrized weight.
-- ============================================================

theorem pgWeight_pair (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (x y : ℝ × ℝ) :
    pgWeight Ω g (x, y) =
      Ω.indicator (fun _ => (1 : ℝ)) x * (1 - Ω.indicator (fun _ => (1 : ℝ)) y) *
        g (pgDist (x, y)) := by
  rfl

theorem pgWeight_self (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (p : PgPair) :
    pgWeight Ω g p = pgWeight Ω g (p.1, p.2) := rfl

theorem pgWeight_swap_eq (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (p : PgPair) :
    pgWeight Ω g (Prod.swap p) = pgWeight Ω g (p.2, p.1) := rfl

theorem pg_dist_pair (p : PgPair) : pgDist (p.2, p.1) = pgDist p :=
  SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_swap p.2.1 p.2.2 p.1.1 p.1.2

theorem pgWeight_zero_of_fst {Ω : Set (ℝ × ℝ)} {g : ℝ → ℝ} {x y : ℝ × ℝ}
    (h : x ∉ Ω) : pgWeight Ω g (x, y) = 0 := by
  have hx : Ω.indicator (fun _ => (1 : ℝ)) x = 0 := Set.indicator_of_notMem h _
  rw [pgWeight_pair, hx]
  ring

theorem pgWeight_zero_of_snd {Ω : Set (ℝ × ℝ)} {g : ℝ → ℝ} {x y : ℝ × ℝ}
    (h : y ∈ Ω) : pgWeight Ω g (x, y) = 0 := by
  have hy : Ω.indicator (fun _ => (1 : ℝ)) y = 1 := Set.indicator_of_mem h _
  rw [pgWeight_pair, hy]
  ring

theorem pgWeight_eq_g {Ω : Set (ℝ × ℝ)} {g : ℝ → ℝ} {x y : ℝ × ℝ}
    (hx : x ∈ Ω) (hy : y ∉ Ω) : pgWeight Ω g (x, y) = g (pgDist (x, y)) := by
  have h1 : Ω.indicator (fun _ => (1 : ℝ)) x = 1 := Set.indicator_of_mem hx _
  have h2 : Ω.indicator (fun _ => (1 : ℝ)) y = 0 := Set.indicator_of_notMem hy _
  rw [pgWeight_pair, h1, h2]
  ring

theorem pgEdgeW_of_mem {v w : Fin 3 → ℝ} {g : ℝ → ℝ} {p : PgPair}
    (h : p ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) :
    pgEdgeW v w g p = g (pgDist p) := by
  have h1 : (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w).indicator
      (fun _ => (1 : ℝ)) p = 1 := Set.indicator_of_mem h _
  rw [pgEdgeW, h1]
  ring

theorem pgEdgeW_meas (q v w : Fin 3 → ℝ) (hd : Matrix.det ![q, v, w] ≠ 0)
    (g : ℝ → ℝ) (hg : Measurable g) : Measurable (pgEdgeW v w g) := by
  have hm : Measurable
      ((SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (pg_hit_meas q v w hd)
  exact hm.mul (hg.comp pg_dist_meas)

/-- A chord joining `y` to `x` meets the same cone as one joining `x` to `y`. -/
theorem pg_hit_swap (v w : Fin 3 → ℝ) (p : PgPair)
    (h : Prod.swap p ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) :
    p ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w := by
  obtain ⟨t, ht, a, b, ha, hb, he⟩ := h
  change (1 - t) • pgVec p.2 + t • pgVec p.1 = a • v + b • w at he
  have htc : 0 ≤ 1 - t ∧ 1 - t ≤ 1 := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  refine ⟨1 - t, htc, a, b, ha, hb, ?_⟩
  change (1 - (1 - t)) • pgVec p.1 + (1 - t) • pgVec p.2 = a • v + b • w
  have hs : (1 - (1 - t)) • pgVec p.1 + (1 - t) • pgVec p.2
      = t • pgVec p.1 + (1 - t) • pgVec p.2 := by
    rw [sub_sub_cancel]
  have hc : t • pgVec p.1 + (1 - t) • pgVec p.2
      = (1 - t) • pgVec p.2 + t • pgVec p.1 := add_comm _ _
  exact hs.trans (hc.trans he)

/-- Generic pairs: the symmetrized weight is covered by the edge events. -/
theorem pg_cover_symm {ι : Type*} [Fintype ι] [Nonempty ι] (e : Equiv.Perm ι)
    (v : ι → Fin 3 → ℝ) (q : Fin 3 → ℝ)
    (hd : ∀ i, Matrix.det ![q, v i, v (e i)] ≠ 0) (g : ℝ → ℝ) (hg : ∀ u, 0 ≤ g u) :
    let Ω : Set (ℝ × ℝ) := {p | Odd (Nat.card {i // pgCrosses q (v i) (v (e i)) (pgVec p)})}
    ∀ᵐ p ∂pgAng.prod pgAng,
      pgWeight Ω g p + pgWeight Ω g (Prod.swap p) ≤ ∑ i, pgEdgeW (v i) (v (e i)) g p := by
  classical
  intro Ω
  filter_upwards [pg_pair_generic e v q hd] with p hp
  have hnon (i : ι) : 0 ≤ pgEdgeW (v i) (v (e i)) g p := pg_edgeW_nonneg (v i) (v (e i)) g hg p
  have hle (i : ι) (hi : p ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit (v i) (v (e i))) :
      g (pgDist p) ≤ ∑ j, pgEdgeW (v j) (v (e j)) g p :=
    calc g (pgDist p) = pgEdgeW (v i) (v (e i)) g p := (pgEdgeW_of_mem hi).symm
      _ ≤ ∑ j, pgEdgeW (v j) (v (e j)) g p :=
        Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
  by_cases h₁ : p.1 ∈ Ω <;> by_cases h₂ : p.2 ∈ Ω
  · have e1 : pgWeight Ω g p = 0 := by
      rw [pgWeight_self, pgWeight_zero_of_snd h₂]
    have e2 : pgWeight Ω g (Prod.swap p) = 0 := by
      rw [pgWeight_swap_eq, pgWeight_zero_of_snd h₁]
    rw [e1, e2, zero_add]
    exact Finset.sum_nonneg (fun i _ => hnon i)
  · obtain ⟨t, ht, i, hi⟩ :=
      pg_path_hit e v q (pgVec p.1) (pgVec p.2) hd hp.1 hp.2.1 hp.2.2 h₁ h₂
    have hmem : p ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit (v i) (v (e i)) := ⟨t, ht, hi⟩
    have e1 : pgWeight Ω g p = g (pgDist p) := by
      rw [pgWeight_self, pgWeight_eq_g h₁ h₂]
    have e2 : pgWeight Ω g (Prod.swap p) = 0 := by
      rw [pgWeight_swap_eq, pgWeight_zero_of_fst h₂]
    rw [e1, e2, add_zero]
    exact hle i hmem
  · have hxy : Matrix.det ![q, pgVec p.2, pgVec p.1] ≠ 0 := by
      rw [pg_det_swap_last]
      exact neg_ne_zero.mpr hp.2.2
    obtain ⟨t, ht, i, hi⟩ :=
      pg_path_hit e v q (pgVec p.2) (pgVec p.1) hd hp.2.1 hp.1 hxy h₂ h₁
    have hmem' : Prod.swap p ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit (v i) (v (e i)) :=
      ⟨t, ht, hi⟩
    have hmem : p ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit (v i) (v (e i)) :=
      pg_hit_swap _ _ p hmem'
    have e1 : pgWeight Ω g p = 0 := by
      rw [pgWeight_self, pgWeight_zero_of_fst h₁]
    have e2 : pgWeight Ω g (Prod.swap p) = g (pgDist p) := by
      have h : pgWeight Ω g (p.2, p.1) = g (pgDist (p.2, p.1)) := pgWeight_eq_g h₂ h₁
      rw [pgWeight_swap_eq, h]
      exact congrArg g (pg_dist_pair p)
    rw [e1, e2, zero_add]
    exact hle i hmem
  · have e1 : pgWeight Ω g p = 0 := by
      rw [pgWeight_self, pgWeight_zero_of_fst h₁]
    have e2 : pgWeight Ω g (Prod.swap p) = 0 := by
      rw [pgWeight_swap_eq, pgWeight_zero_of_fst h₂]
    rw [e1, e2, zero_add]
    exact Finset.sum_nonneg (fun i _ => hnon i)
-- ============================================================
-- Assembly: symmetrize, cover, sum the edge estimates.
-- ============================================================

theorem pg_assemble {ι : Type*} [Fintype ι] [Nonempty ι] (e : Equiv.Perm ι)
    (v : ι → Fin 3 → ℝ) (q : Fin 3 → ℝ)
    (hd : ∀ i, Matrix.det ![q, v i, v (e i)] ≠ 0)
    (hedge : ∀ (i : ι) (g : ℝ → ℝ), Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
      pgEvent (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit (v i) (v (e i))) g ≤
        8 * Real.arccos (v i ⬝ᵥ v (e i)) * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) :
    SphereLib.Slepian.crossingBound
      {p : ℝ × ℝ | Odd (Nat.card {i // pgCrosses q (v i) (v (e i)) (pgVec p)})}
      (∑ i, Real.arccos (v i ⬝ᵥ v (e i))) := by
  classical
  letI := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_finite
  let Ω : Set (ℝ × ℝ) := {p | Odd (Nat.card {i // pgCrosses q (v i) (v (e i)) (pgVec p)})}
  intro g hg hg0 hgB
  obtain ⟨B, hB⟩ := hgB
  have hB' : ∀ u, |g u| ≤ B := fun u => by
    have h2 : 0 ≤ g u := hg0 u
    rw [abs_of_nonneg h2]
    exact hB u
  have hmeas : MeasurableSet Ω := pg_region_meas (fun i : ι => e i) v q hd
  have hW : MeasureTheory.Integrable (pgWeight Ω g) (pgAng.prod pgAng) :=
    MeasureTheory.Integrable.of_bound (pg_weight_meas Ω hmeas g hg).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun p => pg_weight_norm Ω g B hB' p))
  have hWs : MeasureTheory.Integrable (fun p : PgPair => pgWeight Ω g (Prod.swap p))
      (pgAng.prod pgAng) :=
    MeasureTheory.Integrable.of_bound
      ((pg_weight_meas Ω hmeas g hg).comp measurable_swap).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun p => pg_weight_norm Ω g B hB' (Prod.swap p)))
  have hEint (i : ι) : MeasureTheory.Integrable (pgEdgeW (v i) (v (e i)) g) (pgAng.prod pgAng) :=
    MeasureTheory.Integrable.of_bound
      (pgEdgeW_meas q (v i) (v (e i)) (hd i) g hg).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun p => pg_edgeW_norm (v i) (v (e i)) g B hB' p))
  have hEdge (i : ι) : (∫ p, pgEdgeW (v i) (v (e i)) g p ∂(pgAng.prod pgAng)) ≤
      8 * Real.arccos (v i ⬝ᵥ v (e i)) * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := by
    have h := hedge i g hg hg0 ⟨B, hB⟩
    change (SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4R
        (fun θ φ θ' φ' => pgEdgeW (v i) (v (e i)) g ((θ,φ),(θ',φ')) * Real.sin θ * Real.sin θ')) ≤
      8 * Real.arccos (v i ⬝ᵥ v (e i)) * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u at h
    rw [← pg_bridge_gen (pgEdgeW (v i) (v (e i)) g)
      (pgEdgeW_meas q (v i) (v (e i)) (hd i) g hg)
      (fun p => pg_edgeW_norm (v i) (v (e i)) g B hB' p)] at h
    exact h
  have hswap : (∫ p, pgWeight Ω g (Prod.swap p) ∂(pgAng.prod pgAng))
      = ∫ p, pgWeight Ω g p ∂(pgAng.prod pgAng) :=
    MeasureTheory.integral_prod_swap (pgWeight Ω g)
  have hcover : ∀ᵐ p ∂pgAng.prod pgAng,
      pgWeight Ω g p + pgWeight Ω g (Prod.swap p) ≤ ∑ i, pgEdgeW (v i) (v (e i)) g p :=
    pg_cover_symm e v q hd g hg0
  have hsum : MeasureTheory.Integrable
      (fun p : PgPair => ∑ i, pgEdgeW (v i) (v (e i)) g p) (pgAng.prod pgAng) :=
    MeasureTheory.integrable_finsetSum Finset.univ (fun i _ => hEint i)
  have hadd : MeasureTheory.Integrable
      (fun p : PgPair => pgWeight Ω g p + pgWeight Ω g (Prod.swap p)) (pgAng.prod pgAng) :=
    hW.add hWs
  have h2 : 2 * (∫ p, pgWeight Ω g p ∂(pgAng.prod pgAng))
      ≤ ∑ i, ∫ p, pgEdgeW (v i) (v (e i)) g p ∂(pgAng.prod pgAng) := by
    calc 2 * (∫ p, pgWeight Ω g p ∂(pgAng.prod pgAng))
        = (∫ p, pgWeight Ω g p ∂(pgAng.prod pgAng))
            + (∫ p, pgWeight Ω g (Prod.swap p) ∂(pgAng.prod pgAng)) := by
          rw [hswap]
          ring
      _ = ∫ p, pgWeight Ω g p + pgWeight Ω g (Prod.swap p) ∂(pgAng.prod pgAng) :=
        (MeasureTheory.integral_add hW hWs).symm
      _ ≤ ∫ p, (∑ i, pgEdgeW (v i) (v (e i)) g p) ∂(pgAng.prod pgAng) :=
        MeasureTheory.integral_mono_ae hadd hsum hcover
      _ = ∑ i, ∫ p, pgEdgeW (v i) (v (e i)) g p ∂(pgAng.prod pgAng) :=
        MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hEint i)
  have hsumedge : (∑ i, ∫ p, pgEdgeW (v i) (v (e i)) g p ∂(pgAng.prod pgAng))
      ≤ 8 * (∑ i, Real.arccos (v i ⬝ᵥ v (e i)))
          * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := by
    calc (∑ i, ∫ p, pgEdgeW (v i) (v (e i)) g p ∂(pgAng.prod pgAng))
        ≤ ∑ i, 8 * Real.arccos (v i ⬝ᵥ v (e i))
            * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u :=
          Finset.sum_le_sum (fun i _ => hEdge i)
      _ = ∑ i, (8 * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u)
            * Real.arccos (v i ⬝ᵥ v (e i)) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = 8 * (∑ i, Real.arccos (v i ⬝ᵥ v (e i)))
          * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := by
          rw [← Finset.mul_sum]
          ring
  have hfinal : (∫ p, pgWeight Ω g p ∂(pgAng.prod pgAng))
      ≤ 4 * (∑ i, Real.arccos (v i ⬝ᵥ v (e i)))
          * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := by
    calc (∫ p, pgWeight Ω g p ∂(pgAng.prod pgAng))
        = (2 * (∫ p, pgWeight Ω g p ∂(pgAng.prod pgAng))) / 2 := by ring
      _ ≤ (8 * (∑ i, Real.arccos (v i ⬝ᵥ v (e i)))
          * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) / 2 :=
        div_le_div_of_nonneg_right (h2.trans hsumedge) (by norm_num)
      _ = 4 * (∑ i, Real.arccos (v i ⬝ᵥ v (e i)))
          * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := by ring
  change SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4R
      (fun θ φ θ' φ' => pgWeight Ω g ((θ,φ),(θ',φ')) * Real.sin θ * Real.sin θ') ≤
    4 * (∑ i, Real.arccos (v i ⬝ᵥ v (e i))) * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u
  rw [← pg_bridge_gen (pgWeight Ω g) (pg_weight_meas Ω hmeas g hg)
    (fun p => pg_weight_norm Ω g B hB' p)]
  exact hfinal

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
    (∀ i, Matrix.det ![q, v i, v (finRotate (n + 3) i)] ≠ 0) →
    (∀ i (g : ℝ → ℝ), Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
      pgEvent (pgHit (v i) (v (finRotate (n + 3) i))) g ≤
        8 * Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) →
    SphereLib.Slepian.crossingBound
      {p : ℝ × ℝ | Odd (Nat.card {i // ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        SphereLib.Slepian.toSphere p.1 p.2 = a • (-q) + b • v i + c • v (finRotate (n + 3) i)})}
      (∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))) := by
  intro n v q hd hedge
  exact pg_assemble (finRotate (n + 3)) v q hd hedge


end SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
