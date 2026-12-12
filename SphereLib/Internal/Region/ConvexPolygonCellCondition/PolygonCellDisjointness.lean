import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_disj2 of blueprint POLYCELLS2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness

-- POLYCELLS2_pl_disj2: cells of the convex polygon layout are pairwise disjoint, and so
-- are the vertex exceptions, assuming pgPoly and plCore.  Cases:
--   (A) two cells of one edge: separated by the tangent functional at the midpoint of the
--       two cell centres (longitudes differ by (l-k)δ ≥ δ) -- same_edge;
--   (B) two cells of different edges: plCore gives N_i·p < N_j·p < N_i·p -- crossEdge;
--   (C) two vertex exceptions: balls of radius (K+2)δ about distinct vertices are disjoint
--       once 2(K+2)δ < the least vertex distance, by the arccos triangle inequality -- exc_disj.
-- The dot-product and arccos-triangle infrastructure below is copied verbatim from the
-- judge-passed work/POLYCELLS2_pl_disj/proof.lean (case (C) block).
-- infrastructure (cs3, dot_* lemmas, arccos_triangle).
-- infrastructure (cs3, dot_* lemmas, arccos_triangle).

-- ---------- dotProduct infrastructure (arccos triangle) ----------
theorem cs3 (x y : Fin 3 → ℝ) : (dotProduct x y) ^ 2 ≤ (dotProduct x x) * (dotProduct y y) := by
  have lag : (dotProduct x x) * (dotProduct y y) - (dotProduct x y) ^ 2 =
      (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 2 * y 0 - x 0 * y 2) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
    sq_nonneg (x 2 * y 0 - x 0 * y 2)]

theorem dot_comm (x y : Fin 3 → ℝ) : dotProduct x y = dotProduct y x := by
  simp only [dotProduct, Fin.sum_univ_three]; ring

theorem dot_sub_left (u v y : Fin 3 → ℝ) :
    dotProduct (u - v) y = dotProduct u y - dotProduct v y := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring

theorem dot_sub_right (x u v : Fin 3 → ℝ) :
    dotProduct x (u - v) = dotProduct x u - dotProduct x v := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring

theorem dot_add_left (u v y : Fin 3 → ℝ) :
    dotProduct (u + v) y = dotProduct u y + dotProduct v y := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply]; ring

theorem dot_add_right (x u v : Fin 3 → ℝ) :
    dotProduct x (u + v) = dotProduct x u + dotProduct x v := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply]; ring

theorem dot_smul_left (r : ℝ) (u y : Fin 3 → ℝ) :
    dotProduct (r • u) y = r * dotProduct u y := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring

theorem dot_smul_right (r : ℝ) (x u : Fin 3 → ℝ) :
    dotProduct x (r • u) = r * dotProduct x u := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring

theorem dot_sub_self (x y : Fin 3 → ℝ) :
    dotProduct (x - y) (x - y) = dotProduct x x - 2 * dotProduct x y + dotProduct y y := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring

theorem dot_abs_le_one (x y : Fin 3 → ℝ) (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    |dotProduct x y| ≤ 1 := by
  have h := cs3 x y
  rw [hx, hy, one_mul] at h
  exact (sq_le_one_iff_abs_le_one _).mp h

theorem dot_ne_one {x y : Fin 3 → ℝ} (hx : dotProduct x x = 1) (hy : dotProduct y y = 1)
    (h : x ≠ y) : dotProduct x y < 1 := by
  have hne : x - y ≠ 0 := sub_ne_zero.mpr h
  have hnn : (0:ℝ) ≤ dotProduct (x - y) (x - y) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have hne0 : dotProduct (x - y) (x - y) ≠ 0 := fun heq => hne (dotProduct_self_eq_zero.mp heq)
  have hpos : (0:ℝ) < dotProduct (x - y) (x - y) := lt_of_le_of_ne hnn hne0.symm
  rw [dot_sub_self, hx, hy] at hpos
  linarith

theorem dot_orth_sq (x z : Fin 3 → ℝ) (A : ℝ) (hA : A = dotProduct x z) (hx : dotProduct x x = 1)
    (hz : dotProduct z z = 1) : dotProduct (x - A • z) (x - A • z) = 1 - A ^ 2 := by
  have hzx : dotProduct z x = A := by rw [dot_comm, hA]
  simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
  rw [hx, hz, ← hA, ← hzx]
  ring

theorem dot_orth_z (x z : Fin 3 → ℝ) (A : ℝ) (hA : A = dotProduct x z) (hz : dotProduct z z = 1) :
    dotProduct (x - A • z) z = 0 := by
  rw [dot_sub_left, dot_smul_left, hz, hA]; ring

theorem main_expand (x y z : Fin 3 → ℝ) (A B : ℝ) (hA : A = dotProduct x z) (hB : B = dotProduct z y)
    (hz : dotProduct z z = 1) :
    dotProduct x y = A * B + dotProduct (x - A • z) (y - B • z) := by
  set u := x - A • z with hudef
  set w := y - B • z with hwdef
  have hx1 : x = A • z + u := by rw [hudef]; abel
  have hy1 : y = B • z + w := by rw [hwdef]; abel
  have huz : dotProduct u z = 0 := by
    rw [hudef, dot_sub_left, dot_smul_left, hz, hA]; ring
  have hzw : dotProduct z w = 0 := by
    rw [hwdef, dot_sub_right, dot_smul_right, hz, hB]; ring
  rw [hx1, hy1]
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
  rw [hz, huz, hzw]
  ring

theorem dot_cross_ge (u w : Fin 3 → ℝ) (q r : ℝ) (hu : dotProduct u u = q) (hw : dotProduct w w = r)
    (hq : 0 ≤ q) (hr : 0 ≤ r) : -(Real.sqrt q * Real.sqrt r) ≤ dotProduct u w := by
  have h := cs3 u w
  rw [hu, hw] at h
  have hsq : (dotProduct u w) ^ 2 ≤ (Real.sqrt q * Real.sqrt r) ^ 2 := by
    have h1 : (Real.sqrt q * Real.sqrt r) ^ 2 = q * r := by
      rw [mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hr]
    rw [h1]; exact h
  have hnn : 0 ≤ Real.sqrt q * Real.sqrt r := by positivity
  have habs : |dotProduct u w| ≤ Real.sqrt q * Real.sqrt r := by
    have h2 := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hnn] at h2
  exact neg_le_of_abs_le habs

theorem arccos_triangle (x y z : Fin 3 → ℝ) (hx : dotProduct x x = 1) (hy : dotProduct y y = 1)
    (hz : dotProduct z z = 1) :
    Real.arccos (dotProduct x y) ≤ Real.arccos (dotProduct x z) + Real.arccos (dotProduct z y) := by
  have hxy : |dotProduct x y| ≤ 1 := dot_abs_le_one x y hx hy
  have hxz : |dotProduct x z| ≤ 1 := dot_abs_le_one x z hx hz
  have hzy : |dotProduct z y| ≤ 1 := dot_abs_le_one z y hz hy
  set A := dotProduct x z with hAdef
  set B := dotProduct z y with hBdef
  set a := Real.arccos A with hadef
  set b := Real.arccos B with hbdef
  have hA1 : A ^ 2 ≤ 1 := by have t := abs_le.mp hxz; nlinarith
  have hB1 : B ^ 2 ≤ 1 := by have t := abs_le.mp hzy; nlinarith
  have hn1 : (0:ℝ) ≤ 1 - A ^ 2 := by nlinarith [hA1]
  have hn2 : (0:ℝ) ≤ 1 - B ^ 2 := by nlinarith [hB1]
  have hkey : Real.cos (a + b) ≤ dotProduct x y := by
    have hca : Real.cos a = A := Real.cos_arccos (abs_le.mp hxz).1 (abs_le.mp hxz).2
    have hcb : Real.cos b = B := Real.cos_arccos (abs_le.mp hzy).1 (abs_le.mp hzy).2
    have hsa : Real.sin a = Real.sqrt (1 - A ^ 2) := by rw [← Real.sin_arccos A]
    have hsb : Real.sin b = Real.sqrt (1 - B ^ 2) := by rw [← Real.sin_arccos B]
    rw [Real.cos_add, hca, hcb, hsa, hsb]
    have hexp := main_expand x y z A B hAdef hBdef hz
    have hu := dot_orth_sq x z A hAdef hx hz
    have hBy : B = dotProduct y z := by rw [hBdef, dot_comm]
    have hw := dot_orth_sq y z B hBy hy hz
    have hle := dot_cross_ge (x - A • z) (y - B • z) (1 - A ^ 2) (1 - B ^ 2) hu hw hn1 hn2
    nlinarith [Real.sqrt_nonneg (1 - A ^ 2), Real.sqrt_nonneg (1 - B ^ 2),
      Real.mul_self_sqrt hn1, Real.mul_self_sqrt hn2]
  by_cases h : Real.pi < a + b
  · have : Real.arccos (dotProduct x y) ≤ Real.pi := Real.arccos_le_pi _
    linarith [Real.pi_pos]
  · have hmem : 0 ≤ a + b ∧ a + b ≤ Real.pi :=
      ⟨add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _), le_of_not_gt h⟩
    have hcos : Real.arccos (Real.cos (a + b)) = a + b := Real.arccos_cos hmem.1 hmem.2
    have := Real.arccos_le_arccos hkey
    rw [hcos] at this
    exact this

-- ---------- least vertex distance ----------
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

theorem arccos_dot_pos {x y : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hne : x ≠ y) : 0 < Real.arccos (x ⬝ᵥ y) :=
  Real.arccos_pos.mpr (dot_ne_one hx hy hne)

noncomputable def dsum (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : ℝ :=
  ∑ p : Fin (n + 3) × Fin (n + 3), (Real.arccos (v p.1 ⬝ᵥ v p.2))⁻¹

noncomputable def pgD (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : ℝ :=
  (dsum n v)⁻¹

theorem dmin_pos (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hp : pgPoly n v) :
    0 < pgD n v := by
  have ⟨hinj, hunit, _, _, _⟩ := hp
  have hne01 : ((0 : Fin (n + 3)) ≠ (1 : Fin (n + 3))) := by
    intro h
    apply Nat.zero_ne_one
    exact congrArg Fin.val h
  have hv01 : v (0 : Fin (n + 3)) ≠ v (1 : Fin (n + 3)) := hinj.ne hne01
  have hpos : 0 < (Real.arccos (v (0 : Fin (n + 3)) ⬝ᵥ v (1 : Fin (n + 3))))⁻¹ :=
    inv_pos.mpr (arccos_dot_pos (hunit 0) (hunit 1) hv01)
  have hterm : ∀ p : Fin (n + 3) × Fin (n + 3),
      (0:ℝ) ≤ (Real.arccos (v p.1 ⬝ᵥ v p.2))⁻¹ := fun p =>
    inv_nonneg.mpr (Real.arccos_nonneg (v p.1 ⬝ᵥ v p.2))
  set S : Finset (Fin (n + 3) × Fin (n + 3)) := Finset.univ
  set f : Fin (n + 3) × Fin (n + 3) → ℝ := fun p => (Real.arccos (v p.1 ⬝ᵥ v p.2))⁻¹
  have hmem : (((0 : Fin (n + 3)), (1 : Fin (n + 3))) : Fin (n + 3) × Fin (n + 3)) ∈ S :=
    Finset.mem_univ _
  have hle : f ((0 : Fin (n + 3)), (1 : Fin (n + 3))) ≤ S.sum f :=
    Finset.single_le_sum (fun p _ => hterm p) hmem
  have hS : 0 < S.sum f := lt_of_lt_of_le hpos hle
  have hsum : S.sum f = dsum n v := rfl
  rw [hsum] at hS
  exact inv_pos.mpr hS

theorem dmin_le (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hp : pgPoly n v)
    (i j : Fin (n + 3)) (hij : i ≠ j) :
    pgD n v ≤ Real.arccos (v i ⬝ᵥ v j) := by
  have ⟨hinj, hunit, _, _, _⟩ := hp
  have hv : v i ≠ v j := hinj.ne hij
  have ht : 0 < Real.arccos (v i ⬝ᵥ v j) := arccos_dot_pos (hunit i) (hunit j) hv
  have hterm : ∀ p : Fin (n + 3) × Fin (n + 3),
      (0:ℝ) ≤ (Real.arccos (v p.1 ⬝ᵥ v p.2))⁻¹ := fun p =>
    inv_nonneg.mpr (Real.arccos_nonneg (v p.1 ⬝ᵥ v p.2))
  set S : Finset (Fin (n + 3) × Fin (n + 3)) := Finset.univ
  set f : Fin (n + 3) × Fin (n + 3) → ℝ := fun p => (Real.arccos (v p.1 ⬝ᵥ v p.2))⁻¹
  have hmem : ((i, j) : Fin (n + 3) × Fin (n + 3)) ∈ S := Finset.mem_univ _
  have hle : f (i, j) ≤ S.sum f := Finset.single_le_sum (fun p _ => hterm p) hmem
  have hS : 0 < S.sum f := lt_of_lt_of_le (inv_pos.mpr ht) hle
  have h1 : 1 ≤ S.sum f * Real.arccos (v i ⬝ᵥ v j) :=
    (inv_le_iff_one_le_mul₀ ht).mp hle
  have h2 : (S.sum f)⁻¹ ≤ Real.arccos (v i ⬝ᵥ v j) :=
    (inv_le_iff_one_le_mul₀ hS).mpr (by nlinarith [h1])
  have hsum : S.sum f = dsum n v := rfl
  rw [hsum] at h2
  exact h2

-- ---------- case (C): exceptions of distinct vertices are disjoint ----------
theorem exc_disj (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hp : pgPoly n v)
    (δ : ℝ) (hδ : 0 < δ) (hK : 2 * (pgK n v + 2) * δ < pgD n v)
    (σ : Fin (n + 3) → ℝ) (i j : Fin (n + 3)) (hij : i ≠ j)
    (p : ℝ × ℝ) : p ∈ pgExc n v δ (pgK n v * δ) σ i →
      ¬ p ∈ pgExc n v δ (pgK n v * δ) σ j := by
  have ⟨_, hunit, _, _, _⟩ := hp
  intro hi hj
  have hx : SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 1 :=
    SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm p.1 p.2
  have hi' : Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < pgK n v * δ + 2 * δ := by
    have hmem : p ∈ {q | Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere q.1 q.2) <
        pgK n v * δ + 2 * δ} := Set.mem_of_mem_sdiff hi
    exact Set.mem_setOf_eq.mp hmem
  have hj' : Real.arccos (v j ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < pgK n v * δ + 2 * δ := by
    have hmem : p ∈ {q | Real.arccos (v j ⬝ᵥ SphereLib.Slepian.toSphere q.1 q.2) <
        pgK n v * δ + 2 * δ} := Set.mem_of_mem_sdiff hj
    exact Set.mem_setOf_eq.mp hmem
  have hj2 : Real.arccos (SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ v j) < pgK n v * δ + 2 * δ := by
    rw [dot_comm (SphereLib.Slepian.toSphere p.1 p.2) (v j)]
    exact hj'
  have htri : Real.arccos (v i ⬝ᵥ v j) ≤
      Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) +
      Real.arccos (SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ v j) :=
    arccos_triangle (v i) (v j) (SphereLib.Slepian.toSphere p.1 p.2) (hunit i) (hunit j) hx
  have hdmin : pgD n v ≤ Real.arccos (v i ⬝ᵥ v j) := dmin_le n v hp i j hij
  have hsum : Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) +
      Real.arccos (SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ v j) < pgD n v := by
    have : pgK n v * δ + 2 * δ + (pgK n v * δ + 2 * δ) = 2 * (pgK n v + 2) * δ := by ring
    linarith
  linarith

-- ===================== (i) sign clash =====================
-- The real-arithmetic heart of the same-edge disjointness: with the midpoint readout W,
-- the two cell angles force W to have both signs.

theorem sign_clash (y0 y0' lam lam' Δ δ W : ℝ)
    (hy0 : 0 < y0) (hy0' : 0 < y0')
    (hcoslam : 0 < Real.cos lam) (hcoslam' : 0 < Real.cos lam')
    (hval : W * Real.cos lam = y0 * Real.sin (lam - Δ / 2))
    (hval' : W * Real.cos lam' = y0' * Real.sin (lam' + Δ / 2))
    (hlamlo : -(δ / 2) ≤ lam) (hlamhi : lam < δ / 2)
    (hlam'lo : -(δ / 2) ≤ lam') (hlam'hi : lam' < δ / 2)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hΔ1 : δ ≤ Δ) (hΔ2 : Δ ≤ Real.pi) : False := by
  have hneg : Real.sin (lam - Δ / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith [Real.pi_gt_three])
  have hpos : 0 ≤ Real.sin (lam' + Δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [Real.pi_gt_three])
  have hlt : W * Real.cos lam < 0 := by
    rw [hval]
    exact mul_neg_of_pos_of_neg hy0 hneg
  have hge : 0 ≤ W * Real.cos lam' := by
    rw [hval']
    exact mul_nonneg (le_of_lt hy0') hpos
  by_cases hw : 0 ≤ W
  · have : (0:ℝ) ≤ W * Real.cos lam := mul_nonneg hw (le_of_lt hcoslam)
    linarith
  · have hwn : W < 0 := lt_of_not_ge hw
    have : W * Real.cos lam' < 0 := mul_neg_of_neg_of_pos hwn hcoslam'
    linarith

-- ===================== (ii) arctan bookkeeping =====================

theorem y_sin_eq (y0 y1 : ℝ) (hy0 : 0 < y0) :
    y0 * Real.sin (Real.arctan (y1 / y0)) = y1 * Real.cos (Real.arctan (y1 / y0)) := by
  have hy : y0 ≠ 0 := ne_of_gt hy0
  have hs : Real.sin (Real.arctan (y1 / y0)) = (y1 / y0) / Real.sqrt (1 + (y1 / y0) ^ 2) :=
    Real.sin_arctan (y1 / y0)
  have hc : Real.cos (Real.arctan (y1 / y0)) = 1 / Real.sqrt (1 + (y1 / y0) ^ 2) :=
    Real.cos_arctan (y1 / y0)
  rw [hs, hc]
  field_simp

-- ===================== (iii) edge direction and its addition formula =====================

/-- the edge direction at arclength c on edge i: the second column of the edge frame. -/
noncomputable def pgDir (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c : ℝ) :
    Fin 3 → ℝ :=
  -Real.sin c • v i + Real.cos c • pgTng n v i

theorem pgDir_add (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c d : ℝ) :
    pgDir n v i (c + d) = Real.cos d • pgDir n v i c - Real.sin d • pgPt n v i c := by
  funext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pgDir, pgPt, neg_mul]
  rw [Real.sin_add, Real.cos_add]
  ring

-- ===================== (iv) the frame readouts as dot products =====================

theorem yc0_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (p : ℝ × ℝ) :
    pgPt n v i (pgCentre n v δ σ i k) ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2
      = SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i k p 0 := by
  rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc_col n v δ σ i k 0 p]
  have h : (fun r => pgFrame n v i (pgCentre n v δ σ i k) r 0)
      = pgPt n v i (pgCentre n v δ σ i k) := rfl
  rw [h]

theorem yc1_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (p : ℝ × ℝ) :
    pgDir n v i (pgCentre n v δ σ i k) ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2
      = SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i k p 1 := by
  rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc_col n v δ σ i k 1 p]
  have h : (fun r => pgFrame n v i (pgCentre n v δ σ i k) r 1)
      = pgDir n v i (pgCentre n v δ σ i k) := rfl
  rw [h]

-- the two cell centres of one edge differ by (l - k) * delta
theorem centre_rel (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k l : ℕ) :
    pgCentre n v δ σ i l = pgCentre n v δ σ i k + ((l : ℝ) - k) * δ := by
  show pgStart n v δ (pgK n v * δ) σ i + ((l : ℝ) + 1 / 2) * δ
      = (pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ) + ((l : ℝ) - k) * δ
  ring

/-- the midpoint readout from the side of cell k -/
theorem wk_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k l : ℕ) (p : ℝ × ℝ) :
    pgDir n v i (pgCentre n v δ σ i k + (((l : ℝ) - k) * δ) / 2) ⬝ᵥ
        SphereLib.Slepian.toSphere p.1 p.2
      = Real.cos ((((l : ℝ) - k) * δ) / 2)
          * (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i k p 1)
        - Real.sin ((((l : ℝ) - k) * δ) / 2)
          * (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i k p 0) := by
  have h1 := pgDir_add n v i (pgCentre n v δ σ i k) ((((l : ℝ) - k) * δ) / 2)
  rw [h1, sub_dotProduct, smul_dotProduct, smul_dotProduct]
  rw [yc1_eq, yc0_eq]
  ring

/-- the midpoint readout from the side of cell l -/
theorem wl_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k l : ℕ) (p : ℝ × ℝ) :
    pgDir n v i (pgCentre n v δ σ i k + (((l : ℝ) - k) * δ) / 2) ⬝ᵥ
        SphereLib.Slepian.toSphere p.1 p.2
      = Real.cos ((((l : ℝ) - k) * δ) / 2)
          * (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i l p 1)
        + Real.sin ((((l : ℝ) - k) * δ) / 2)
          * (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i l p 0) := by
  have hcle := centre_rel n v δ σ i k l
  have hm : pgCentre n v δ σ i l + -((((l : ℝ) - k) * δ) / 2)
      = pgCentre n v δ σ i k + ((((l : ℝ) - k) * δ) / 2) := by
    rw [hcle]
    ring
  have h1 := pgDir_add n v i (pgCentre n v δ σ i l) (-((((l : ℝ) - k) * δ) / 2))
  rw [← hm, h1]
  rw [Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add]
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
  rw [yc1_eq, yc0_eq]
  ring

-- ===================== (v) same edge =====================

/-- two cells of one edge cannot share a point: the midpoint direction gets both signs. -/
theorem same_edge_core (Δ δ y0 y1 y0' y1' W : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hΔ1 : δ ≤ Δ) (hΔ2 : Δ ≤ Real.pi)
    (hy0 : 0 < y0) (hy0' : 0 < y0')
    (hlo : -(δ / 2) ≤ Real.arctan (y1 / y0)) (hhi : Real.arctan (y1 / y0) < δ / 2)
    (hlo' : -(δ / 2) ≤ Real.arctan (y1' / y0')) (hhi' : Real.arctan (y1' / y0') < δ / 2)
    (hWk : W = Real.cos (Δ / 2) * y1 - Real.sin (Δ / 2) * y0)
    (hWl : W = Real.cos (Δ / 2) * y1' + Real.sin (Δ / 2) * y0') : False := by
  have hsin : y0 * Real.sin (Real.arctan (y1 / y0)) = y1 * Real.cos (Real.arctan (y1 / y0)) :=
    y_sin_eq y0 y1 hy0
  have hsin' : y0' * Real.sin (Real.arctan (y1' / y0')) = y1' * Real.cos (Real.arctan (y1' / y0')) :=
    y_sin_eq y0' y1' hy0'
  have hcos : 0 < Real.cos (Real.arctan (y1 / y0)) := Real.cos_arctan_pos (y1 / y0)
  have hcos' : 0 < Real.cos (Real.arctan (y1' / y0')) := Real.cos_arctan_pos (y1' / y0')
  have hk1 : y1 * Real.cos (Real.arctan (y1 / y0)) - y0 * Real.sin (Real.arctan (y1 / y0)) = 0 := by
    nlinarith [hsin]
  have hz : Real.cos (Δ / 2) *
      (y1 * Real.cos (Real.arctan (y1 / y0)) - y0 * Real.sin (Real.arctan (y1 / y0))) = 0 := by
    rw [hk1, mul_zero]
  have hval : W * Real.cos (Real.arctan (y1 / y0))
      = y0 * Real.sin (Real.arctan (y1 / y0) - Δ / 2) := by
    rw [hWk, Real.sin_sub]
    nlinarith [hz]
  have hk1' : y1' * Real.cos (Real.arctan (y1' / y0')) - y0' * Real.sin (Real.arctan (y1' / y0')) = 0 := by
    nlinarith [hsin']
  have hz' : Real.cos (Δ / 2) *
      (y1' * Real.cos (Real.arctan (y1' / y0')) - y0' * Real.sin (Real.arctan (y1' / y0'))) = 0 := by
    rw [hk1', mul_zero]
  have hval' : W * Real.cos (Real.arctan (y1' / y0'))
      = y0' * Real.sin (Real.arctan (y1' / y0') + Δ / 2) := by
    rw [hWl, Real.sin_add]
    nlinarith [hz']
  exact sign_clash y0 y0' (Real.arctan (y1 / y0)) (Real.arctan (y1' / y0')) Δ δ W hy0 hy0'
    hcos hcos' hval hval' hlo hhi hlo' hhi' hδ hδ1 hΔ1 hΔ2

theorem same_edge (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hp : pgPoly n v)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (σ : Fin (n + 3) → ℝ) (hsh : pgShift n δ σ)
    (i : Fin (n + 3)) (k l : ℕ) (hkl : k < l)
    (hk : k < pgCount n v δ (pgK n v * δ) i) (hl : l < pgCount n v δ (pgK n v * δ) i)
    (p : ℝ × ℝ) : p ∈ pgCell n v δ (pgK n v * δ) σ i k →
      ¬ p ∈ pgCell n v δ (pgK n v * δ) σ i l := by
  intro hkin hlin
  have hk' := (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_cell_yc n v δ σ i k p).mp hkin
  have hl' := (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_cell_yc n v δ σ i l p).mp hlin
  have hΔ1 : (δ:ℝ) ≤ ((l : ℝ) - k) * δ := by
    have : ((k : ℝ) + 1) ≤ (l : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hkl)
    nlinarith [hδ]
  have hΔ2 : ((l : ℝ) - k) * δ ≤ Real.pi := by
    have hmδ : (pgCount n v δ (pgK n v * δ) i : ℝ) * δ ≤ pgLen n v i :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.count_delta_le n v δ hδ i
    have hlen : pgLen n v i ≤ Real.pi := Real.arccos_le_pi _
    have hlm : ((l : ℝ) + 1) ≤ (pgCount n v δ (pgK n v * δ) i : ℝ) := by exact_mod_cast hl
    nlinarith [hδ]
  refine same_edge_core (((l : ℝ) - k) * δ) δ
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i k p 0)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i k p 1)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i l p 0)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc n v δ σ i l p 1)
      (pgDir n v i (pgCentre n v δ σ i k + (((l : ℝ) - k) * δ) / 2) ⬝ᵥ
        SphereLib.Slepian.toSphere p.1 p.2)
      hδ hδ1 hΔ1 hΔ2 hk'.1 hl'.1 hk'.2.1 hk'.2.2.1 hl'.2.1 hl'.2.2.1
      (wk_eq n v δ σ i k l p) (wl_eq n v δ σ i k l p)

-- ===================== (vi) distinct edges: plCore at once =====================

theorem crossEdge (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (hcore : ∀ (a : Fin (n + 3)) (m : ℕ), m < pgCount n v δ (pgK n v * δ) a →
      ∀ θ φ : ℝ, (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ a m → ∀ b : Fin (n + 3), b ≠ a →
        pgNrm n v a ⬝ᵥ SphereLib.Slepian.toSphere θ φ
          < pgNrm n v b ⬝ᵥ SphereLib.Slepian.toSphere θ φ)
    (i j : Fin (n + 3)) (hij : i ≠ j) (k l : ℕ)
    (hk : k < pgCount n v δ (pgK n v * δ) i) (hl : l < pgCount n v δ (pgK n v * δ) j)
    (p : ℝ × ℝ) : p ∈ pgCell n v δ (pgK n v * δ) σ i k →
      ¬ p ∈ pgCell n v δ (pgK n v * δ) σ j l := by
  intro hin hjn
  have h1 : pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2
      < pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 :=
    hcore i k hk p.1 p.2 hin j hij.symm
  have h2 : pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2
      < pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 :=
    hcore j l hl p.1 p.2 hjn i hij
  exact absurd h1 (not_lt.mpr (le_of_lt h2))

-- ===================== (vii) top: plDisj from plCore =====================
theorem main : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v → plDisj n v := by
  intro n v hp hcore
  have hdmin : 0 < pgD n v := dmin_pos n v hp
  have hk2 : (2:ℝ) ≤ pgK n v := pgK_ge_two n v
  obtain ⟨τc, hτc, hc⟩ := hcore
  refine ⟨min (pgD n v / (2 * (pgK n v + 2))) (min 1 τc), ?_, ?_⟩
  · have h1 : 0 < pgD n v / (2 * (pgK n v + 2)) := by
      apply div_pos hdmin
      nlinarith [hk2]
    have h2 : 0 < min 1 τc := lt_min one_pos hτc
    exact lt_min h1 h2
  · intro δ hδ hδτ σ hsh
    have hδ1 : δ < 1 := lt_of_lt_of_le hδτ (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδc : δ < τc := lt_of_lt_of_le hδτ (le_trans (min_le_right _ _) (min_le_right _ _))
    have hK2 : 2 * (pgK n v + 2) * δ < pgD n v := by
      have hlt : δ < pgD n v / (2 * (pgK n v + 2)) :=
        lt_of_lt_of_le hδτ (min_le_left _ _)
      have h3 : (0:ℝ) < 2 * (pgK n v + 2) := by nlinarith [hk2]
      have h4 : δ * (2 * (pgK n v + 2)) < pgD n v := (lt_div_iff₀ h3).mp hlt
      nlinarith
    have hcoreδ : ∀ (a : Fin (n + 3)) (m : ℕ), m < pgCount n v δ (pgK n v * δ) a →
        ∀ θ φ : ℝ, (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ a m → ∀ b : Fin (n + 3), b ≠ a →
          pgNrm n v a ⬝ᵥ SphereLib.Slepian.toSphere θ φ
            < pgNrm n v b ⬝ᵥ SphereLib.Slepian.toSphere θ φ :=
      fun a m hm θ φ hin b hb => hc δ hδ hδc σ hsh a m hm θ φ hin b hb
    constructor
    · intro i k j l hk hl hne
      show Disjoint (pgCell n v δ (pgK n v * δ) σ i k) (pgCell n v δ (pgK n v * δ) σ j l)
      rw [Set.disjoint_left]
      intro p hpq hqq
      by_cases hij : i = j
      · subst hij
        have hkl : k ≠ l := fun hh => hne (by rw [hh])
        rcases lt_or_gt_of_ne hkl with hlt | hgt
        · exact same_edge n v hp δ hδ hδ1 σ hsh i k l hlt hk hl p hpq hqq
        · exact same_edge n v hp δ hδ hδ1 σ hsh i l k hgt hl hk p hqq hpq
      · exact crossEdge n v δ σ hcoreδ i j hij k l hk hl p hpq hqq
    · intro i j hij
      show Disjoint (pgExc n v δ (pgK n v * δ) σ i) (pgExc n v δ (pgK n v * δ) σ j)
      rw [Set.disjoint_left]
      intro p hpq hqq
      exact exc_disj n v hp δ hδ hK2 σ i j hij p hpq hqq



end SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
