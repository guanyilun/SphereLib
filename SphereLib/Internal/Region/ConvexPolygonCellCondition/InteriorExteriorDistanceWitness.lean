import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
import SphereLib.Internal.Crossing.RotationInvariantCrossingBound
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet_pf_near of blueprint POLYCELLS2_pl_feet -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness

-- POLYCELLS2_pl_feet_pf_near: for x = toSphere theta phi in Omega and y = toSphere theta' phi' not
-- in Omega, some edge normal n has 0 <= n . x <= sphereDist x y.
-- Plan (analysis/slepian/plunge.org, "The feet estimate, split"): y outside Omega gives an edge i
-- with det ![v i, v (i+1), y] < 0, i.e. n_i . y < 0; x inside gives n_i . x >= 0; then
-- 0 <= n_i . x <= n_i . (x - y) <= |x - y| <= sphereDist (chord <= arc).

-- Bridge between the cross product and the determinant (rows of ![a, b, c] are a, b, c).
theorem dot_cross_det (a b c : Fin 3 → ℝ) :
    c ⬝ᵥ (crossProduct a b) = Matrix.det ![a, b, c] := by
  rw [triple_product_permutation c a b, triple_product_eq_det a b c]

theorem cross_dot_det (a b c : Fin 3 → ℝ) :
    crossProduct a b ⬝ᵥ c = Matrix.det ![a, b, c] := by
  rw [dotProduct_comm, dot_cross_det a b c]

-- A strict turn at the edge forces the edge cross product to be nonzero.
theorem cross_ne_zero_of_turn (a b c : Fin 3 → ℝ)
    (h : 0 < Matrix.det ![a, b, c]) : crossProduct a b ≠ 0 := by
  intro hz
  have h2 := cross_dot_det a b c
  rw [hz, zero_dotProduct] at h2
  rw [← h2] at h
  exact (lt_irrefl 0) h

-- Basic facts about Matrix.dotProduct on Fin 3 -> R.
theorem dot_self_nonneg {w : Fin 3 → ℝ} : 0 ≤ w ⬝ᵥ w := by
  show 0 ≤ ∑ i : Fin 3, w i * w i
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))

theorem dot_self_pos {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w :=
  lt_of_le_of_ne dot_self_nonneg (fun h => hw (dotProduct_self_eq_zero.mp h.symm))

-- Cauchy-Schwarz for Matrix.dotProduct on Fin 3.
theorem cs_dot (a b : Fin 3 → ℝ) : |a ⬝ᵥ b| ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b) := by
  have h : |∑ j : Fin 3, a j * b j| ≤ Real.sqrt (∑ j : Fin 3, a j ^ 2) * Real.sqrt (∑ j : Fin 3, b j ^ 2) :=
    SphereLib.Slepian.Internal.CapFormBound.Proof.capform_sum_cs a b
  have A : (∑ j : Fin 3, a j * b j) = a ⬝ᵥ b := rfl
  have B : (∑ j : Fin 3, a j ^ 2) = a ⬝ᵥ a := by simp only [pow_two]; rfl
  have C : (∑ j : Fin 3, b j ^ 2) = b ⬝ᵥ b := by simp only [pow_two]; rfl
  rw [A, B, C] at h
  exact h

-- (a - b) . (a - b) = a . a - 2 a . b + b . b
theorem sub_dot_sub (a b : Fin 3 → ℝ) :
    (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]
  have hc : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm b a
  linarith

-- 2 - 2 cos d = 4 sin (d / 2) ^ 2
theorem two_sub_two_cos (d : ℝ) : 2 - 2 * Real.cos d = 4 * (Real.sin (d / 2)) ^ 2 := by
  have h2 : 2 * (d / 2) = d := by ring
  have hc := Real.cos_two_mul_eq_one_sub (d / 2)
  rw [h2] at hc
  nlinarith

-- chord <= arc: sqrt (2 - 2 c) <= arccos c for c in [-1, 1].
theorem chord_le_arccos (c : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) :
    Real.sqrt (2 - 2 * c) ≤ Real.arccos c := by
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc hc'
  have hd0 : 0 ≤ Real.arccos c := Real.arccos_nonneg c
  have h2 : 2 - 2 * c = 4 * (Real.sin (Real.arccos c / 2)) ^ 2 := by
    have h2' := two_sub_two_cos (Real.arccos c)
    nlinarith [hcos]
  have hsq : Real.sin (Real.arccos c / 2) ^ 2 ≤ (Real.arccos c / 2) ^ 2 := Real.sin_sq_le_sq
  have hle : 2 - 2 * c ≤ (Real.arccos c) ^ 2 := by rw [h2]; nlinarith
  have hnn : 0 ≤ 2 - 2 * c := by nlinarith
  have hge : Real.sqrt (2 - 2 * c) ≤ Real.sqrt ((Real.arccos c) ^ 2) := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq hd0] at hge

-- |toSphere p . toSphere q| <= 1
theorem sphere_dot_mem (θ φ θ' φ' : ℝ) :
    -1 ≤ SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' ∧
      SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' ≤ 1 := by
  have hcs : |SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'| ≤ 1 := by
    have h := cs_dot (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
    rw [SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ φ,
      SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ' φ', Real.sqrt_one, one_mul] at h
    exact h
  exact ⟨neg_le_of_abs_le hcs, le_of_abs_le hcs⟩

-- chord <= arc for two points of the sphere: |x - y| <= sphereDist x y
theorem chord_le_arc (θ φ θ' φ' : ℝ) :
    Real.sqrt ((SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') ⬝ᵥ
        (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')) ≤
      SphereLib.Slepian.sphereDist θ φ θ' φ' := by
  have hxy : SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'
      = Real.cos (SphereLib.Slepian.sphereDist θ φ θ' φ') := by
    rw [SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_cos_sphereDist θ φ θ' φ',
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_dot θ φ θ' φ']
  have hsub : (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') ⬝ᵥ
      (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')
      = 2 - 2 * (SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ') := by
    rw [sub_dot_sub, SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ φ,
      SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ' φ']
    linarith
  have hsd : SphereLib.Slepian.sphereDist θ φ θ' φ'
      = Real.arccos (SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ') :=
    SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot θ φ θ' φ'
  have hle := sphere_dot_mem θ φ θ' φ'
  rw [hsub, hsd]
  exact chord_le_arccos _ hle.1 hle.2

-- The edge normal is a unit vector (sqrt normalization).
theorem scaled_self_dot_one {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) ⬝ᵥ ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = 1 := by
  have hpos : 0 < w ⬝ᵥ w := dot_self_pos hw
  have hsqr : Real.sqrt (w ⬝ᵥ w) * Real.sqrt (w ⬝ᵥ w) = w ⬝ᵥ w := Real.mul_self_sqrt (le_of_lt hpos)
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← _root_.mul_inv_rev, hsqr, _root_.inv_mul_cancel₀ (ne_of_gt hpos)]

theorem pgNrm_self (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3))
    (hne : crossProduct (v i) (v (finRotate (n + 3) i)) ≠ 0) :
    pgNrm n v i ⬝ᵥ pgNrm n v i = 1 :=
  scaled_self_dot_one (w := crossProduct (v i) (v (finRotate (n + 3) i))) hne

-- The edge normal dotted with y is (positive factor) * det ![v i, v (i+1), y].
theorem pgNrm_dot (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (y : Fin 3 → ℝ) :
    pgNrm n v i ⬝ᵥ y
      = (Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
          crossProduct (v i) (v (finRotate (n + 3) i))))⁻¹ *
        Matrix.det ![v i, v (finRotate (n + 3) i), y] := by
  have h : ((Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
          crossProduct (v i) (v (finRotate (n + 3) i))))⁻¹ •
        crossProduct (v i) (v (finRotate (n + 3) i))) ⬝ᵥ y
      = (Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
          crossProduct (v i) (v (finRotate (n + 3) i))))⁻¹ *
        Matrix.det ![v i, v (finRotate (n + 3) i), y] := by
    rw [smul_dotProduct, cross_dot_det (v i) (v (finRotate (n + 3) i)) y, smul_eq_mul]
  exact h

theorem main : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∀ θ φ θ' φ' : ℝ, (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
    ∃ i, 0 ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧
      pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := by
  intro n v hp θ φ θ' φ' hx hy
  obtain ⟨_hinj, _hunit, _hleft, hstrict, _hc⟩ := hp
  change ∀ i : Fin (n + 3),
    0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere θ φ] at hx
  change ¬ ∀ i : Fin (n + 3),
    0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere θ' φ'] at hy
  obtain ⟨i, hi⟩ := not_forall.mp hy
  have hdy : Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere θ' φ'] < 0 :=
    lt_of_not_ge hi
  have hdx : 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere θ φ] := hx i
  have hne : crossProduct (v i) (v (finRotate (n + 3) i)) ≠ 0 :=
    cross_ne_zero_of_turn (v i) (v (finRotate (n + 3) i))
      (v (finRotate (n + 3) (finRotate (n + 3) i))) (hstrict i)
  have hq : 0 < (Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i))))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (dot_self_pos hne))
  have hny : pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' < 0 := by
    rw [pgNrm_dot n v i (SphereLib.Slepian.toSphere θ' φ')]
    exact mul_neg_of_pos_of_neg hq hdy
  have hnx : 0 ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ := by
    rw [pgNrm_dot n v i (SphereLib.Slepian.toSphere θ φ)]
    exact mul_nonneg (le_of_lt hq) hdx
  refine ⟨i, hnx, ?_⟩
  have h1 : pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ
      ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ
        - pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' := by linarith
  have h2 : pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ
        - pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'
      = pgNrm n v i ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') :=
    (dotProduct_sub (pgNrm n v i) (SphereLib.Slepian.toSphere θ φ)
      (SphereLib.Slepian.toSphere θ' φ')).symm
  have h3 : pgNrm n v i ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')
      ≤ |pgNrm n v i ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')| :=
    le_abs_self _
  have h4 : |pgNrm n v i ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')|
      ≤ Real.sqrt (pgNrm n v i ⬝ᵥ pgNrm n v i) *
        Real.sqrt ((SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') ⬝ᵥ
          (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')) :=
    cs_dot (pgNrm n v i) (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')
  have h5 : Real.sqrt ((SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') ⬝ᵥ
      (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ'))
      ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := chord_le_arc θ φ θ' φ'
  rw [pgNrm_self n v i hne, Real.sqrt_one] at h4
  nlinarith


end SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness
