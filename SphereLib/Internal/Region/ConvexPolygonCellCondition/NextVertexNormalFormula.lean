import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PreviousVertexNormalFormula
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame
import SphereLib.Internal.Region.ConvexPolygonCellCondition.CrossProductNormalAngleBound
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_adj_aa_next of blueprint POLYCELLS2_pl_core_pc_adj -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.NextVertexNormalFormula

-- POLYCELLS2_pl_core_pc_adj_aa_next : leaf `aa_next` of the POLYCELLS2 blueprint.
-- For every edge i of a convex spherical polygon there is eps in (0, pi) with
--   pgNrm (finRotate i) = cos eps • pgNrm i - sin eps • T_end,
--   T_end = -sin (pgLen i) • v i + cos (pgLen i) • pgTng i,
-- and 1 + cos(eps/2) <= (pgK - 1) * cos(eps/2).
-- Style mirrors SphereLib.Internal.Region.ConvexPolygonCellCondition.PreviousVertexNormalFormula (judge PASS).
-- With N = pgNrm i, b = v i, T = pgTng i, N2 = pgNrm (finRotate i): Parseval in the
-- orthonormal frame {N, b, T} gives (N2.N)^2 + (N2.b)^2 + (N2.T)^2 = 1; the end tangent
-- E = -sin Lr • b + cos Lr • T satisfies N2.E = -sin Lr (N2.b) + cos Lr (N2.T), while
-- cos Lr (N2.b) + sin Lr (N2.T) = N2 . (pgPt i Lr) = N2 . v (i+1) = 0, hence
-- (N2.N)^2 + (N2.E)^2 = 1.  With D = det ![v i, v (i+1), v (i+2)] > 0, s = sin Lr,
-- t = |v (i+1) x v (i+2)| one gets (t * s) * (N2.E) = -D < 0, so eps = arccos (N2.N)
-- lies in (0, pi) with cos eps = N2.N, sin eps = -N2.E.  The K bound takes the
-- k = finRotate i term of pgK's sum.

theorem dot_sa (a b : ℝ) (p q w : Fin 3 → ℝ) :
    w ⬝ᵥ (a • p + b • q) = a * (w ⬝ᵥ p) + b * (w ⬝ᵥ q) := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem dot_as (a b : ℝ) (p q w : Fin 3 → ℝ) :
    (a • p + b • q) ⬝ᵥ w = a * (p ⬝ᵥ w) + b * (q ⬝ᵥ w) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∀ (i : Fin (n + 3)), ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v (finRotate (n + 3) i) = Real.cos ε • pgNrm n v i -
        Real.sin ε • (-Real.sin (pgLen n v i) • v i + Real.cos (pgLen n v i) • pgTng n v i) ∧
      1 + Real.cos (ε / 2) ≤ (pgK n v - 1) * Real.cos (ε / 2) := by
  intro n v hp i
  rcases hp with ⟨_, hunit, _, hturn, _⟩
  set j : Fin (n + 3) := finRotate (n + 3) i
  set N := pgNrm n v i
  set T := pgTng n v i
  set N2 := pgNrm n v j
  set Lr := pgLen n v i
  set E := -Real.sin Lr • v i + Real.cos Lr • T
  set c0 := v i ⬝ᵥ v j
  set s := Real.sqrt (1 - c0 ^ 2)
  set Cp := crossProduct (v j) (v (finRotate (n + 3) j))
  set t := Real.sqrt (Cp ⬝ᵥ Cp)
  set D := Matrix.det ![v i, v j, v (finRotate (n + 3) j)]
  set a := N2 ⬝ᵥ N
  set s0 := N2 ⬝ᵥ E
  -- frame facts at the two vertices
  have Fi := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.nrm_facts n v i hunit hturn
  have Fj := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.nrm_facts n v j hunit hturn
  have NNN : N ⬝ᵥ N = 1 := Fi.1
  have TTT : T ⬝ᵥ T = 1 := Fi.2.1
  have Tvi : T ⬝ᵥ v i = 0 := Fi.2.2.1
  have Nvi : N ⬝ᵥ v i = 0 := Fi.2.2.2.2.1
  have viT : v i ⬝ᵥ T = 0 := Fi.2.2.2.1
  have N2N2 : N2 ⬝ᵥ N2 = 1 := Fj.1
  have N2vj : N2 ⬝ᵥ v j = 0 := Fj.2.2.2.2.1
  have hbb : v i ⬝ᵥ v i = 1 := hunit i
  have hb'b' : v j ⬝ᵥ v j = 1 := hunit j
  have NT : N ⬝ᵥ T = 0 := by
    change pgNrm n v i ⬝ᵥ crossProduct (pgNrm n v i) (v i) = 0
    exact dot_self_cross (pgNrm n v i) (v i)
  have hDpos : 0 < D := hturn i
  -- dots of the end tangent E
  have hVE' : v i ⬝ᵥ E = (-Real.sin Lr) * (v i ⬝ᵥ v i) + Real.cos Lr * (v i ⬝ᵥ T) :=
    dot_sa (-Real.sin Lr) (Real.cos Lr) (v i) T (v i)
  have hVE : v i ⬝ᵥ E = -Real.sin Lr := by
    rw [hVE', hbb, viT]
    ring
  have hTE' : T ⬝ᵥ E = (-Real.sin Lr) * (T ⬝ᵥ v i) + Real.cos Lr * (T ⬝ᵥ T) :=
    dot_sa (-Real.sin Lr) (Real.cos Lr) (v i) T T
  have hTE : T ⬝ᵥ E = Real.cos Lr := by
    rw [hTE', Tvi, TTT]
    ring
  have hEE : E ⬝ᵥ E = 1 := by
    have hd : E ⬝ᵥ E = (-Real.sin Lr) * (v i ⬝ᵥ E) + Real.cos Lr * (T ⬝ᵥ E) :=
      dot_as (-Real.sin Lr) (Real.cos Lr) (v i) T E
    rw [hd, hVE, hTE]
    have h1 : (-Real.sin Lr) * (-Real.sin Lr) = (Real.sin Lr) ^ 2 := by ring
    have h2 : Real.cos Lr * Real.cos Lr = (Real.cos Lr) ^ 2 := by ring
    rw [h1, h2, Real.sin_sq_add_cos_sq]
  have hNE : N ⬝ᵥ E = 0 := by
    have hd : N ⬝ᵥ E = (-Real.sin Lr) * (N ⬝ᵥ v i) + Real.cos Lr * (N ⬝ᵥ T) :=
      dot_sa (-Real.sin Lr) (Real.cos Lr) (v i) T N
    rw [hd, Nvi, NT]
    ring
  have hEN : E ⬝ᵥ N = 0 := by
    rw [dotProduct_comm E N]
    exact hNE
  -- the two cross products have positive square length
  have hCposE : (0:ℝ) < crossProduct (v i) (v j) ⬝ᵥ crossProduct (v i) (v j) := by
    change (0:ℝ) < crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i))
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v i hturn)
  have hCppos : (0:ℝ) < Cp ⬝ᵥ Cp := by
    change (0:ℝ) < crossProduct (v j) (v (finRotate (n + 3) j)) ⬝ᵥ
      crossProduct (v j) (v (finRotate (n + 3) j))
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v j hturn)
  have htpos : 0 < t := Real.sqrt_pos.mpr hCppos
  -- |v i . v j| <= 1 and the length facts
  have hcs : (v i ⬝ᵥ v j) ^ 2 ≤ (v i ⬝ᵥ v i) * (v j ⬝ᵥ v j) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.cs3 (v i) (v j)
  have hcs1 : (v i ⬝ᵥ v j) ^ 2 ≤ 1 := by
    rw [hunit i, hunit j, mul_one] at hcs
    exact hcs
  have hcabs : |v i ⬝ᵥ v j| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hcs1
  have hcle : -1 ≤ v i ⬝ᵥ v j ∧ v i ⬝ᵥ v j ≤ 1 := abs_le.mp hcabs
  have hcosE : Real.cos (pgLen n v i) = v i ⬝ᵥ v j := by
    change Real.cos (Real.arccos (v i ⬝ᵥ v j)) = v i ⬝ᵥ v j
    exact Real.cos_arccos hcle.1 hcle.2
  have hsinE : Real.sin (pgLen n v i) = Real.sqrt (1 - (v i ⬝ᵥ v j) ^ 2) := by
    change Real.sin (Real.arccos (v i ⬝ᵥ v j)) = Real.sqrt (1 - (v i ⬝ᵥ v j) ^ 2)
    rw [Real.sin_arccos]
  have hCCE : crossProduct (v i) (v j) ⬝ᵥ crossProduct (v i) (v j) = 1 - (v i ⬝ᵥ v j) ^ 2 := by
    rw [cross_dot_cross (v i) (v j) (v i) (v j), hunit i, hunit j,
      dotProduct_comm (v j) (v i)]
    ring
  have h1mcp : (0:ℝ) < 1 - (v i ⬝ᵥ v j) ^ 2 := by nlinarith only [hCposE, hCCE]
  have hspos : 0 < s := Real.sqrt_pos.mpr h1mcp
  have hsqne : Real.sqrt (1 - (v i ⬝ᵥ v j) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr h1mcp
  -- the tangent of edge i at its far end
  have hTng0 : pgTng n v i = crossProduct (pgNrm n v i) (v i) := rfl
  have hNrm0 : pgNrm n v i =
      (Real.sqrt (crossProduct (v i) (v j) ⬝ᵥ crossProduct (v i) (v j)))⁻¹ •
        crossProduct (v i) (v j) := rfl
  have hcrossE : crossProduct (crossProduct (v i) (v j)) (v i) = v j - (v i ⬝ᵥ v j) • v i := by
    rw [cross_cross_eq_smul_sub_smul (v i) (v j) (v i), hunit i, one_smul,
      dotProduct_comm (v j) (v i)]
  have hTngE : pgTng n v i =
      (Real.sqrt (1 - (v i ⬝ᵥ v j) ^ 2))⁻¹ • (v j - (v i ⬝ᵥ v j) • v i) := by
    rw [hTng0, hNrm0, SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame.pf_cross_smul_left,
      hCCE, hcrossE]
  -- the far endpoint of edge i is v (i+1)
  have hPt : ∀ t : ℝ, pgPt n v i t = Real.cos t • v i + Real.sin t • pgTng n v i := fun _ => rfl
  have hptEnd : pgPt n v i (pgLen n v i) = v j := by
    rw [hPt (pgLen n v i), hcosE, hsinE, hTngE, ← mul_smul,
      mul_inv_cancel₀ hsqne, one_smul, add_sub_cancel]
  -- local bridges
  have hcosL : Real.cos Lr = c0 := hcosE
  have hsinL : Real.sin Lr = s := hsinE
  have hs2 : s ^ 2 = 1 - c0 ^ 2 := by
    change (Real.sqrt (1 - c0 ^ 2)) ^ 2 = 1 - c0 ^ 2
    exact Real.sq_sqrt (le_of_lt h1mcp)
  have hptL : Real.cos Lr • v i + Real.sin Lr • T = pgPt n v i (pgLen n v i) := rfl
  -- Parseval in the orthonormal frame {N, v i, T}
  have hNbT : crossProduct N (v i) = T := rfl
  have hpar : (N2 ⬝ᵥ N) ^ 2 + (N2 ⬝ᵥ v i) ^ 2 + (N2 ⬝ᵥ T) ^ 2 = 1 := by
    rw [← hNbT]
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.CrossProductNormalAngleBound.parseval_three
      N2 N (v i) N2N2 NNN (hunit i) Nvi
  -- the two linear forms of N2 against b and T
  have e1 : s0 = (-Real.sin Lr) * (N2 ⬝ᵥ v i) + Real.cos Lr * (N2 ⬝ᵥ T) :=
    dot_sa (-Real.sin Lr) (Real.cos Lr) (v i) T N2
  have e2 : Real.cos Lr * (N2 ⬝ᵥ v i) + Real.sin Lr * (N2 ⬝ᵥ T) = 0 := by
    rw [← dot_sa (Real.cos Lr) (Real.sin Lr) (v i) T N2, hptL, hptEnd]
    exact N2vj
  -- a^2 + s0^2 = 1 by the rotation identity
  have hrot : (Real.cos Lr * (N2 ⬝ᵥ v i) + Real.sin Lr * (N2 ⬝ᵥ T)) ^ 2
        + (Real.cos Lr * (N2 ⬝ᵥ T) - Real.sin Lr * (N2 ⬝ᵥ v i)) ^ 2
      = ((Real.cos Lr) ^ 2 + (Real.sin Lr) ^ 2) * ((N2 ⬝ᵥ v i) ^ 2 + (N2 ⬝ᵥ T) ^ 2) := by
    ring
  have htrig : (Real.cos Lr) ^ 2 + (Real.sin Lr) ^ 2 = 1 := Real.cos_sq_add_sin_sq Lr
  have z2 : (0:ℝ) ^ 2 = 0 := by norm_num
  rw [e2, z2, htrig, one_mul] at hrot
  have hrot' : (Real.cos Lr * (N2 ⬝ᵥ T) - Real.sin Lr * (N2 ⬝ᵥ v i)) ^ 2
      = (N2 ⬝ᵥ v i) ^ 2 + (N2 ⬝ᵥ T) ^ 2 := by linarith only [hrot]
  have hs0form : s0 = Real.cos Lr * (N2 ⬝ᵥ T) - Real.sin Lr * (N2 ⬝ᵥ v i) := by
    rw [e1]
    ring
  have hs0sq' : s0 ^ 2 = (N2 ⬝ᵥ v i) ^ 2 + (N2 ⬝ᵥ T) ^ 2 := by
    rw [hs0form]
    exact hrot'
  have hsq1 : (N2 ⬝ᵥ N) ^ 2 + s0 ^ 2 = 1 := by
    rw [hs0sq']
    linarith only [hpar]
  have hsq1' : a ^ 2 + s0 ^ 2 = 1 := hsq1
  -- the sign of N2 . E
  have hCpb : Cp ⬝ᵥ v i = D := by
    change crossProduct (v j) (v (finRotate (n + 3) j)) ⬝ᵥ v i
      = Matrix.det ![v i, v j, v (finRotate (n + 3) j)]
    rw [dotProduct_comm (crossProduct (v j) (v (finRotate (n + 3) j))) (v i)]
    exact triple_product_eq_det (v i) (v j) (v (finRotate (n + 3) j))
  have eN2b : N2 ⬝ᵥ v i = t⁻¹ * (Cp ⬝ᵥ v i) := by
    change (t⁻¹ • Cp) ⬝ᵥ v i = t⁻¹ * (Cp ⬝ᵥ v i)
    rw [smul_dotProduct, smul_eq_mul]
  have hnb : t * (N2 ⬝ᵥ v i) = D := by
    rw [eN2b, hCpb]
    rw [← mul_assoc t t⁻¹ D, mul_inv_cancel₀ (ne_of_gt htpos), one_mul]
  have hz : s * (N2 ⬝ᵥ T) = -c0 * (N2 ⬝ᵥ v i) := by
    rw [← hsinL, ← hcosL]
    linarith only [e2]
  have hss0 : s * s0 = -(N2 ⬝ᵥ v i) := by
    rw [e1, hsinL, hcosL]
    have h1 : s * (-s * (N2 ⬝ᵥ v i) + c0 * (N2 ⬝ᵥ T))
        = -(s * s * (N2 ⬝ᵥ v i)) + c0 * (s * (N2 ⬝ᵥ T)) := by ring
    rw [h1, hz]
    have h2 : -(s * s * (N2 ⬝ᵥ v i)) + c0 * (-c0 * (N2 ⬝ᵥ v i))
        = -(s * s + c0 * c0) * (N2 ⬝ᵥ v i) := by ring
    rw [h2]
    have hsum : s * s + c0 * c0 = 1 := by
      rw [← pow_two s, ← pow_two c0]
      linarith only [hs2]
    rw [hsum]
    ring
  have hts : (0:ℝ) < t * s := mul_pos htpos hspos
  have hs0num : s0 * (t * s) = -D := by
    have h1 : s0 * (t * s) = t * (s * s0) := by ring
    rw [h1, hss0]
    have h2 : t * (-(N2 ⬝ᵥ v i)) = -(t * (N2 ⬝ᵥ v i)) := by ring
    rw [h2, hnb]
  have hs0 : s0 = -D / (t * s) := by
    rw [eq_div_iff (ne_of_gt hts)]
    exact hs0num
  have hs0neg : s0 < 0 := by
    rw [hs0]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hDpos) hts
  -- -1 < a < 1
  have hs0sq : (0:ℝ) < s0 ^ 2 := sq_pos_iff.mpr (ne_of_lt hs0neg)
  have ha2 : a ^ 2 < 1 := by linarith only [hsq1', hs0sq]
  have ha1 : a < 1 := by nlinarith only [ha2, sq_nonneg (a - 1)]
  have hagt : -1 < a := by nlinarith only [ha2, sq_nonneg (a + 1)]
  -- the angle
  set eps := Real.arccos a
  have hε1 : 0 < eps := Real.arccos_pos.mpr ha1
  have hε2 : eps < Real.pi := Real.arccos_lt_pi.mpr hagt
  have hcosε : Real.cos eps = a := Real.cos_arccos (le_of_lt hagt) (le_of_lt ha1)
  have hsinε : Real.sin eps = -s0 := by
    change Real.sin (Real.arccos a) = -s0
    rw [Real.sin_arccos]
    have hs : 1 - a ^ 2 = s0 ^ 2 := by linarith only [hsq1']
    rw [hs, Real.sqrt_sq_eq_abs, abs_of_neg hs0neg]
  -- decomposition N2 = a • N + s0 • E
  have hDD : (N2 - a • N - s0 • E) ⬝ᵥ (N2 - a • N - s0 • E) = 0 := by
    have h1 : (N2 - a • N - s0 • E) ⬝ᵥ (N2 - a • N - s0 • E)
        = N2 ⬝ᵥ N2 - 2 * a * (N2 ⬝ᵥ N) - 2 * s0 * (N2 ⬝ᵥ E)
            + a ^ 2 * (N ⬝ᵥ N) + s0 ^ 2 * (E ⬝ᵥ E) + 2 * a * s0 * (N ⬝ᵥ E) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm N N2, dotProduct_comm E N2, hEN, hNE]
      ring
    have ha : N2 ⬝ᵥ N = a := rfl
    have hs0e : N2 ⬝ᵥ E = s0 := rfl
    rw [h1, N2N2, NNN, hEE, hNE, ha, hs0e]
    ring_nf
    nlinarith only [hsq1']
  have hD0 : N2 - a • N - s0 • E = 0 := dotProduct_self_eq_zero.mp hDD
  have hdec : N2 = a • N + s0 • E := by
    have hsub : N2 - (a • N + s0 • E) = N2 - a • N - s0 • E :=
      (sub_sub N2 (a • N) (s0 • E)).symm
    rw [← hsub] at hD0
    exact sub_eq_zero.mp hD0
  have hvec : N2 = Real.cos eps • N - Real.sin eps • E := by
    rw [hcosε, hsinε, neg_smul, sub_neg_eq_add]
    exact hdec
  -- K bound: take the k = finRotate i term of the pgK sum
  set f : Fin (n + 3) → ℝ := fun k =>
    (1:ℝ) / Real.sin ((Real.pi - Real.arccos (pgNrm n v ((finRotate (n + 3)).symm k) ⬝ᵥ
      pgNrm n v k)) / 2)
  have hk : pgK n v = 2 + ∑ k, f k := rfl
  have fj : f j = 1 / Real.cos (eps / 2) := by
    change (1:ℝ) / Real.sin ((Real.pi - Real.arccos (pgNrm n v ((finRotate (n + 3)).symm j) ⬝ᵥ
      pgNrm n v j)) / 2) = 1 / Real.cos (eps / 2)
    have h1 : (finRotate (n + 3)).symm j = i := Equiv.symm_apply_apply (finRotate (n + 3)) i
    rw [h1]
    have h2 : pgNrm n v i ⬝ᵥ pgNrm n v j = a := dotProduct_comm (pgNrm n v i) (pgNrm n v j)
    rw [h2]
    have h3 : Real.arccos a = eps := rfl
    rw [h3]
    have h4 : (Real.pi - eps) / 2 = Real.pi / 2 - eps / 2 := by ring
    rw [h4, Real.sin_pi_div_two_sub]
  have fge : ∀ k : Fin (n + 3), 0 ≤ f k := by
    intro k
    have ha1' : (0:ℝ) ≤ Real.arccos (pgNrm n v ((finRotate (n + 3)).symm k) ⬝ᵥ pgNrm n v k) :=
      Real.arccos_nonneg _
    have ha2' : Real.arccos (pgNrm n v ((finRotate (n + 3)).symm k) ⬝ᵥ pgNrm n v k) ≤ Real.pi :=
      Real.arccos_le_pi _
    have hsin0 : (0:ℝ) ≤ Real.sin ((Real.pi - Real.arccos
        (pgNrm n v ((finRotate (n + 3)).symm k) ⬝ᵥ pgNrm n v k)) / 2) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · linarith only [ha2']
      · linarith only [ha1', Real.pi_pos]
    exact div_nonneg zero_le_one hsin0
  have hsum : 1 / Real.cos (eps / 2) ≤ ∑ k, f k := by
    rw [← fj]
    exact Finset.single_le_sum (fun k _ => fge k) (Finset.mem_univ j)
  have hcos2 : 0 < Real.cos (eps / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith only [hε1, Real.pi_pos]
    · linarith only [hε2]
  have hK : 1 + Real.cos (eps / 2) ≤ (pgK n v - 1) * Real.cos (eps / 2) := by
    have h2 : (2:ℝ) + 1 / Real.cos (eps / 2) ≤ pgK n v := by
      rw [hk]
      linarith only [hsum]
    have hcosne : Real.cos (eps / 2) ≠ 0 := ne_of_gt hcos2
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hcos2)
    have heq1 : ((2:ℝ) + 1 / Real.cos (eps / 2)) * Real.cos (eps / 2)
        = 2 * Real.cos (eps / 2) + 1 := by
      rw [add_mul, one_div_mul_cancel hcosne]
    rw [heq1] at hmul
    have heq2 : (pgK n v - 1) * Real.cos (eps / 2)
        = pgK n v * Real.cos (eps / 2) - Real.cos (eps / 2) := by ring
    rw [heq2]
    linarith only [hmul]
  exact ⟨eps, hε1, hε2, hvec, hK⟩


end SphereLib.Internal.Region.ConvexPolygonCellCondition.NextVertexNormalFormula
