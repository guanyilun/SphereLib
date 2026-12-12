import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet2_pf_cases2_fc_lon of blueprint POLYCELLS2_pl_feet2_pf_cases2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound

-- POLYCELLS2_pl_feet2_pf_cases2_fc_lon : leaf of blueprint node POLYCELLS2_pl_feet2_pf_cases2.
-- Along-edge (longitude) estimate: with
--   x = cos h • pgPt n v j s  + sin h • pgNrm n v j,
--   y = cos h' • pgPt n v j s' + sin h' • pgNrm n v j,
-- one has |s - s'| ≤ (11/10) * Real.arccos (x ⬝ᵥ y) whenever |s - s'| ≤ 1 and |h|, |h'| ≤ 1/4.
-- Route: x ⬝ᵥ y = cos h * cos h' * cos(s - s') + sin h * sin h' (frame {pgPt, pgTng, pgNrm}
-- orthonormal), so with t = s - s',
--   1 - x⋅y = cos h cos h' (1 - cos t) + (1 - cos(h - h')) ≥ (31/32)^2 * (529/1152) * t^2
-- (cos h ≥ 1 - h^2/2 ≥ 31/32, 1 - cos t = 2 sin(t/2)^2 ≥ (529/1152) t^2), while for
-- δ = Real.arccos (x⋅y) ∈ [0, π], 1 - cos δ = 2 sin(δ/2)^2 ≤ δ^2 / 2.  Hence
--   δ^2 ≥ (508369/589824) t^2 > t^2 / 1.21,  i.e.  |t| ≤ (11/10) δ.

-- ---------- bilinear expansion of a two-term dot product ----------
theorem dot_add_smul4 (a b c d : ℝ) (P Q N : Fin 3 → ℝ) :
    (a • P + b • N) ⬝ᵥ (c • Q + d • N) =
      a * c * (P ⬝ᵥ Q) + a * d * (P ⬝ᵥ N) + b * c * (N ⬝ᵥ Q) + b * d * (N ⬝ᵥ N) := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

-- ---------- orthogonality of the edge frame ----------
theorem tng_dot_nrm (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (j : Fin (n + 3)) :
    pgTng n v j ⬝ᵥ pgNrm n v j = 0 := by
  show crossProduct (pgNrm n v j) (v j) ⬝ᵥ pgNrm n v j = 0
  rw [dotProduct_comm]
  exact dot_self_cross (pgNrm n v j) (v j)

theorem pt_dot_nrm (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (j : Fin (n + 3)) (s : ℝ) :
    pgPt n v j s ⬝ᵥ pgNrm n v j = 0 := by
  show (Real.cos s • v j + Real.sin s • pgTng n v j) ⬝ᵥ pgNrm n v j = 0
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.nrm_dot_v_zero' n v j,
    tng_dot_nrm n v j, mul_zero, mul_zero, add_zero]

theorem nrm_dot_pt (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (j : Fin (n + 3)) (s : ℝ) :
    pgNrm n v j ⬝ᵥ pgPt n v j s = 0 := by
  rw [dotProduct_comm]
  exact pt_dot_nrm n v j s

-- ---------- trigonometric bounds ----------
-- sin x ≥ (23/24) x on [0, 1/2] (from x - x^3/6 ≤ sin x and x ≤ 1/2).
theorem sin_ge_23_24 (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) : (23 / 24 : ℝ) * x ≤ Real.sin x := by
  have hsq : x ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
  have hcube : x ^ 3 ≤ x / 4 := by
    have e : x ^ 3 = x * x ^ 2 := by ring
    have h1 : x * x ^ 2 ≤ x * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hsq hx
    have h2 : x * (1 / 4 : ℝ) = x / 4 := by ring
    rw [e, ← h2]
    exact h1
  have h1 : x - x ^ 3 / 6 ≤ Real.sin x := Real.sin_ge_sub_cube hx
  have h2 : x ^ 3 / 6 ≤ (x / 4) / 6 := div_le_div_of_nonneg_right hcube (by norm_num)
  have h3 : (x / 4 : ℝ) / 6 = x / 24 := by ring
  rw [h3] at h2
  have h4 : x - x / 24 = (23 / 24 : ℝ) * x := by ring
  rw [← h4]
  linarith

-- 1 - cos t = 2 sin(t/2)^2.
theorem one_sub_cos_eq (t : ℝ) : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
  have h := Real.cos_two_mul_eq_one_sub (t / 2)
  have e : (2 : ℝ) * (t / 2) = t := by ring
  rw [e] at h
  linarith

-- |t| ≤ 1 implies 1 - cos t ≥ (529/1152) t^2.
theorem one_sub_cos_lower (t : ℝ) (ht : |t| ≤ 1) : (529 / 1152 : ℝ) * t ^ 2 ≤ 1 - Real.cos t := by
  have habs : 0 ≤ |t| / 2 := div_nonneg (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 2)
  have habs2 : |t| / 2 ≤ 1 / 2 := by nlinarith
  have hsin : (23 / 24 : ℝ) * (|t| / 2) ≤ Real.sin (|t| / 2) := sin_ge_23_24 _ habs habs2
  have hpos : (0 : ℝ) ≤ Real.sin (|t| / 2) := by nlinarith
  have hlow : ((23 / 24 : ℝ) * (|t| / 2)) ^ 2 ≤ Real.sin (|t| / 2) ^ 2 := by
    rw [sq, sq]
    exact (mul_self_le_mul_self_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 23 / 24) habs) hpos).mp hsin
  have heq : ((23 / 24 : ℝ) * (|t| / 2)) ^ 2 = (529 / 2304 : ℝ) * t ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]
    field_simp
    ring
  have hsqs : Real.sin (t / 2) ^ 2 = Real.sin (|t| / 2) ^ 2 := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      have e : ((-t : ℝ) / 2) = -(t / 2) := by ring
      rw [e, Real.sin_neg, neg_sq]
  have h2 : (529 / 2304 : ℝ) * t ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
    rw [hsqs, ← heq]
    exact hlow
  rw [one_sub_cos_eq]
  nlinarith

-- 0 ≤ d implies 1 - cos d ≤ d^2 / 2.
theorem one_sub_cos_upper (d : ℝ) (_hd : 0 ≤ d) : 1 - Real.cos d ≤ d ^ 2 / 2 := by
  rw [one_sub_cos_eq]
  have hs : Real.sin (d / 2) ^ 2 ≤ (d / 2) ^ 2 := Real.sin_sq_le_sq
  have e : (d / 2 : ℝ) ^ 2 = d ^ 2 / 4 := by rw [div_pow, show (2:ℝ) ^ 2 = 4 by norm_num]
  rw [e] at hs
  nlinarith

-- ---------- the numeric core: q * u + b with 961/1024 ≤ q, (529/1152) t^2 ≤ u, 0 ≤ b ----------
theorem key_bound (X q u b t : ℝ) (hX : 1 - X = q * u + b) (hq : (961 / 1024 : ℝ) ≤ q)
    (hu : (529 / 1152 : ℝ) * t ^ 2 ≤ u) (hb : 0 ≤ b) :
    (508369 / 1179648 : ℝ) * t ^ 2 ≤ 1 - X := by
  have hq0 : (0 : ℝ) ≤ q := le_trans (by norm_num) hq
  have hu0 : (0 : ℝ) ≤ u := le_trans (by nlinarith [sq_nonneg t]) hu
  have h1 : (961 / 1024 : ℝ) * ((529 / 1152) * t ^ 2) ≤ (961 / 1024 : ℝ) * u :=
    mul_le_mul_of_nonneg_left hu (by norm_num)
  have h2 : (961 / 1024 : ℝ) * u ≤ q * u := mul_le_mul_of_nonneg_right hq hu0
  have h3 : (961 / 1024 : ℝ) * ((529 / 1152) * t ^ 2) ≤ q * u := le_trans h1 h2
  have h4 : (961 / 1024 : ℝ) * ((529 / 1152) * t ^ 2) ≤ q * u + b := by nlinarith
  have heq : (961 / 1024 : ℝ) * ((529 / 1152) * t ^ 2) = (508369 / 1179648 : ℝ) * t ^ 2 := by ring
  rw [hX, ← heq]
  exact h4

-- ---------- main ----------
theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∀ (j : Fin (n + 3)) (s h s' h' : ℝ), |s - s'| ≤ 1 → |h| ≤ 1 / 4 → |h'| ≤ 1 / 4 →
      |s - s'| ≤ 11 / 10 * Real.arccos
        ((Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) ⬝ᵥ
          (Real.cos h' • pgPt n v j s' + Real.sin h' • pgNrm n v j)) := by
  intro n v hp j s h s' h' hss hh hh'
  obtain ⟨_, hunit, _, hturn, _⟩ := hp
  -- edge frame is orthonormal
  have hne : crossProduct (v j) (v (finRotate (n + 3) j)) ≠ 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v j hturn
  have hnn : pgNrm n v j ⬝ᵥ pgNrm n v j = 1 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_self n v j hne
  have htt : pgTng n v j ⬝ᵥ pgTng n v j = 1 := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.tt_eq_nn n v hunit j]
    exact hnn
  have hpq : pgPt n v j s ⬝ᵥ pgPt n v j s' = Real.cos (s - s') := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.pt_cross n v hunit j s s', htt, one_mul]
    rw [← Real.cos_sub]
  -- abbreviate the inner product
  set X : ℝ := ((Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) ⬝ᵥ
      (Real.cos h' • pgPt n v j s' + Real.sin h' • pgNrm n v j)) with hXdf
  -- x ⬝ᵥ y = cos h cos h' cos(s - s') + sin h sin h'
  have hX : X = Real.cos h * Real.cos h' * Real.cos (s - s') + Real.sin h * Real.sin h' := by
    rw [hXdf, dot_add_smul4, hpq, pt_dot_nrm n v j s, nrm_dot_pt n v j s', hnn]
    ring
  -- two rearrangements of x ⬝ᵥ y
  have hcs : Real.sin h * Real.sin h' = Real.cos (h - h') - Real.cos h * Real.cos h' := by
    have := Real.cos_sub h h'
    linarith
  have hcs1 : Real.sin h * Real.sin h' = Real.cos h * Real.cos h' - Real.cos (h + h') := by
    have := Real.cos_add h h'
    linarith
  have hX2 : 1 - X = Real.cos h * Real.cos h' * (1 - Real.cos (s - s')) + (1 - Real.cos (h - h')) := by
    rw [hX, show Real.sin h * Real.sin h' = Real.cos (h - h') - Real.cos h * Real.cos h' from hcs]
    ring
  have hX1 : X = Real.cos h * Real.cos h' * (1 + Real.cos (s - s')) - Real.cos (h + h') := by
    rw [hX, show Real.sin h * Real.sin h' = Real.cos h * Real.cos h' - Real.cos (h + h') from hcs1]
    ring
  -- cos h ≥ 31/32, cos h' ≥ 31/32
  have hhh : h ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have h1 : |h| ≤ |(1 / 4 : ℝ)| := by rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)]
    exact sq_le_sq.mpr h1
  have hhh' : h' ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have h1 : |h'| ≤ |(1 / 4 : ℝ)| := by rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)]
    exact sq_le_sq.mpr h1
  have hcos : (31 / 32 : ℝ) ≤ Real.cos h := by
    have h1 : (1 : ℝ) - h ^ 2 / 2 ≤ Real.cos h := Real.one_sub_sq_div_two_le_cos
    have h2 : (31 / 32 : ℝ) ≤ 1 - h ^ 2 / 2 := by nlinarith
    linarith
  have hcos' : (31 / 32 : ℝ) ≤ Real.cos h' := by
    have h1 : (1 : ℝ) - h' ^ 2 / 2 ≤ Real.cos h' := Real.one_sub_sq_div_two_le_cos
    have h2 : (31 / 32 : ℝ) ≤ 1 - h' ^ 2 / 2 := by nlinarith
    linarith
  have hcpos : (0 : ℝ) ≤ Real.cos h := by have := hcos; norm_num at this; linarith
  have hcpos' : (0 : ℝ) ≤ Real.cos h' := by have := hcos'; norm_num at this; linarith
  have hprod : (961 / 1024 : ℝ) ≤ Real.cos h * Real.cos h' := by
    have h1 : (31 / 32 : ℝ) * (31 / 32) ≤ Real.cos h * Real.cos h' :=
      mul_le_mul hcos hcos' (by norm_num) hcpos
    norm_num at h1
    exact h1
  -- 1 - x⋅y ≥ (961/1024) * (529/1152) * (s - s')^2
  have hlower : (508369 / 1179648 : ℝ) * (s - s') ^ 2 ≤ 1 - X :=
    key_bound X (Real.cos h * Real.cos h') (1 - Real.cos (s - s')) (1 - Real.cos (h - h'))
      (s - s') hX2 hprod (one_sub_cos_lower (s - s') hss) (sub_nonneg.mpr (Real.cos_le_one (h - h')))
  -- |X| ≤ 1, so cos (arccos X) = X
  have hAB : 0 ≤ Real.cos h * Real.cos h' * (1 - Real.cos (s - s')) + (1 - Real.cos (h - h')) :=
    add_nonneg (mul_nonneg (mul_nonneg hcpos hcpos') (sub_nonneg.mpr (Real.cos_le_one (s - s'))))
      (sub_nonneg.mpr (Real.cos_le_one (h - h')))
  have hXle1 : X ≤ 1 := by linarith [hX2, hAB]
  have hC : 0 ≤ Real.cos h * Real.cos h' * (1 + Real.cos (s - s')) :=
    mul_nonneg (mul_nonneg hcpos hcpos')
      (by have := Real.neg_one_le_cos (s - s'); linarith)
  have hD : Real.cos (h + h') ≤ 1 := Real.cos_le_one (h + h')
  have hXge1 : -1 ≤ X := by linarith [hX1, hC, hD]
  -- δ = arccos X ∈ [0, π] and cos δ = X
  have hδ : (0:ℝ) ≤ Real.arccos X := Real.arccos_nonneg X
  have hcosδ : Real.cos (Real.arccos X) = X := Real.cos_arccos hXge1 hXle1
  -- 1 - X = 1 - cos δ ≤ δ^2 / 2
  have hupper : 1 - X ≤ (Real.arccos X) ^ 2 / 2 := by
    have h := one_sub_cos_upper (Real.arccos X) hδ
    rw [hcosδ] at h
    exact h
  -- δ^2 ≥ (508369/589824) (s - s')^2
  have hkey : (508369 / 589824 : ℝ) * (s - s') ^ 2 ≤ (Real.arccos X) ^ 2 := by
    nlinarith
  -- conclude |s - s'| ≤ (11/10) δ
  have hs : (s - s') ^ 2 ≤ (121 / 100 : ℝ) * (Real.arccos X) ^ 2 := by nlinarith
  have hfin : (0:ℝ) ≤ 11 / 10 * Real.arccos X := mul_nonneg (by norm_num) hδ
  rw [← abs_of_nonneg hfin]
  rw [← sq_le_sq]
  have he : ((11 / 10 : ℝ) * Real.arccos X) ^ 2 = (121 / 100) * Real.arccos X ^ 2 := by ring
  rw [he]
  exact hs


end SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound
