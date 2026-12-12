import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.CrossProductNormalAngleBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PreviousVertexNormalFormula
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCrossingCellGlue
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.NextVertexNormalFormula
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_near of blueprint POLYCELLS2_pl_feet2_pf_cases2_fc_out -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.NearestBoundarySide

-- POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_near : the foot of a near-boundary point with
-- minimal edge pairing lies on the edge itself.  Take tau = 1.  Write
--   x = toSphere θ φ, N = pgNrm i, T = pgTng i, b0 = v i, L = pgLen i.
-- Parseval in the ONB {N, b0, T} gives t^2 + a^2 + b^2 = 1 with t = N·x, a = b0·x, b = T·x.
-- Let r = sqrt(1 - t^2) = sqrt(a^2 + b^2) > 0 (t ∈ [0,1)), s = arccos(a/r) ∈ [0,π].
-- (1) b >= 0: else the previous edge normal N⁻ = cos ε • N + sin ε • T (aa_prev,
--     sin ε > 0) pairs with x to cos ε • t + sin ε • b < t (as t >= 0, cos ε <= 1),
--     contradicting minimality of t.
-- (2) s <= L: else the next edge normal N⁺ = cos ε • N - sin ε • (-sin L • b0 + cos L • T)
--     (aa_next) pairs with x to cos ε • t - sin ε • r • sin(s - L) < t since
--     0 < s - L < π (L > 0 by injectivity of v), again contradicting minimality.
-- Then with h = arcsin t: cos h = r, sin h = t, and
--   cos h • pgPt i s + sin h • N = (r cos s) • b0 + (r sin s) • T + t • N = x.

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ (θ φ : ℝ) (i : Fin (n + 3)), (θ, φ) ∈ pgOmega n v →
      (∀ e, pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤
        pgNrm n v e ⬝ᵥ SphereLib.Slepian.toSphere θ φ) →
      pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ < τ →
      ∃ s h : ℝ, 0 ≤ s ∧ s ≤ pgLen n v i ∧ 0 ≤ h ∧
        Real.sin h = pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧ h ≤ Real.pi / 2 ∧
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i := by
  intro n v hp
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro θ φ i hin hmin hsmall
  obtain ⟨hinj, hunit, hleft, hturn, hcentre⟩ := hp
  have hpg : pgPoly n v := ⟨hinj, hunit, hleft, hturn, hcentre⟩
  -- abbreviations (set abstracts the goal and the hypotheses above)
  set N : Fin 3 → ℝ := pgNrm n v i with hN
  set T : Fin 3 → ℝ := pgTng n v i with hT
  set b0 : Fin 3 → ℝ := v i with hb0
  set x : Fin 3 → ℝ := SphereLib.Slepian.toSphere θ φ with hx
  set L : ℝ := pgLen n v i with hL
  set a : ℝ := b0 ⬝ᵥ x with ha
  set b : ℝ := T ⬝ᵥ x with hb
  set t : ℝ := N ⬝ᵥ x with ht
  -- ---------- 0. orthonormal frame facts ----------
  have hF := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.nrm_facts n v i hunit hturn
  have hNN : N ⬝ᵥ N = 1 := by rw [hN]; exact hF.1
  have hTT : T ⬝ᵥ T = 1 := by rw [hT]; exact hF.2.1
  have hbb : b0 ⬝ᵥ b0 = 1 := by rw [hb0]; exact hunit i
  have hTv : T ⬝ᵥ b0 = 0 := by rw [hT, hb0]; exact hF.2.2.1
  have hbT : b0 ⬝ᵥ T = 0 := by rw [hb0, hT]; exact hF.2.2.2.1
  have hNv : N ⬝ᵥ b0 = 0 := by rw [hN, hb0]; exact hF.2.2.2.2.1
  have hbN : b0 ⬝ᵥ N = 0 := by rw [hb0, hN]; exact hF.2.2.2.2.2
  have hNT : N ⬝ᵥ T = 0 := by
    rw [hN, hT]
    exact dot_self_cross (pgNrm n v i) (v i)
  have hTN : T ⬝ᵥ N = 0 := by rw [dotProduct_comm T N, hNT]
  have hxx : x ⬝ᵥ x = 1 := by
    rw [hx]
    exact SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ φ
  have hxa : x ⬝ᵥ b0 = a := (dotProduct_comm x b0).trans ha.symm
  have hxb : x ⬝ᵥ T = b := (dotProduct_comm x T).trans hb.symm
  have hxN : x ⬝ᵥ N = t := (dotProduct_comm x N).trans ht.symm
  -- ---------- 0'. signs and bounds on t ----------
  have hdet : ∀ j : Fin (n + 3), 0 ≤ Matrix.det ![v j, v (finRotate (n + 3) j), x] := by
    intro j
    have h1 : 0 ≤ Matrix.det ![v j, v (finRotate (n + 3) j), SphereLib.Slepian.toSphere θ φ] :=
      hin j
    rw [← hx] at h1
    exact h1
  have hnj : ∀ j : Fin (n + 3), 0 ≤ pgNrm n v j ⬝ᵥ x := by
    intro j
    have h1 := hdet j
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.det_norm_pgNrm n v j x hturn] at h1
    have h2 : 0 < Real.sqrt
        (crossProduct (v j) (v (finRotate (n + 3) j)) ⬝ᵥ
          crossProduct (v j) (v (finRotate (n + 3) j))) :=
      Real.sqrt_pos.mpr
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v j hturn))
    exact nonneg_of_mul_nonneg_right h1 h2
  have ht0 : 0 ≤ t := by rw [ht, hN]; exact hnj i
  have ht1 : t < 1 := hsmall
  -- ---------- 1. expansion x = a • b0 + b • T + t • N ----------
  have hpow : a ^ 2 + b ^ 2 + t ^ 2 = 1 := by
    have hpar := SphereLib.Internal.Region.ConvexPolygonCellCondition.CrossProductNormalAngleBound.parseval_three
      x N b0 hxx hNN hbb hNv
    have hcross : crossProduct N b0 = T := by rw [hN, hb0, hT]; rfl
    rw [hcross, hxN, hxa, hxb] at hpar
    linarith
  have hexp : x = a • b0 + b • T + t • N := by
    have hpx : (a • b0 + b • T + t • N) ⬝ᵥ x = 1 := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [← ha, ← hb, ← ht]
      linarith [hpow]
    have hxp : x ⬝ᵥ (a • b0 + b • T + t • N) = 1 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hxa, hxb, hxN]
      linarith [hpow]
    have hpp : (a • b0 + b • T + t • N) ⬝ᵥ (a • b0 + b • T + t • N) = 1 := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hbb, hbT, hbN, hTv, hTT, hTN, hNv, hNT, hNN]
      ring_nf
      linarith [hpow]
    have hww : (x - (a • b0 + b • T + t • N)) ⬝ᵥ (x - (a • b0 + b • T + t • N)) = 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hxx, hxp, hpx, hpp]
      ring
    have hzero : x - (a • b0 + b • T + t • N) = 0 :=
      dotProduct_self_eq_zero.mp hww
    exact sub_eq_zero.mp hzero
  -- ---------- 2. 0 <= b (previous edge) ----------
  have hb0' : 0 ≤ b := by
    by_contra hc
    push_neg at hc
    obtain ⟨ε, hε0, hεπ, hprev, _⟩ :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PreviousVertexNormalFormula.main n v hpg i
    have hPx : pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ x
        = Real.cos ε * t + Real.sin ε * b := by
      rw [hprev, ← hN, ← hT]
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [← ht, ← hb]
    have hPge : t ≤ pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ x :=
      hmin ((finRotate (n + 3)).symm i)
    have hcos1 : Real.cos ε - 1 ≤ 0 := sub_nonpos.mpr (Real.cos_le_one ε)
    have hkey : pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ x - t
        = (Real.cos ε - 1) * t + Real.sin ε * b := by rw [hPx]; ring
    have hneg : pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ x - t < 0 := by
      rw [hkey]
      have e1 : (Real.cos ε - 1) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcos1 ht0
      have e2 : Real.sin ε * b < 0 :=
        mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi hε0 hεπ) hc
      linarith
    linarith
  -- ---------- 3. s = arccos(a/r), 0 <= s <= pi, cos s = a/r, sin s = b/r ----------
  have htsq : t ^ 2 < 1 := by
    have e1 : (t - 1) * (t + 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    ring_nf at e1
    linarith
  have hcpos : 0 < (1 : ℝ) - t ^ 2 := by linarith
  set r : ℝ := Real.sqrt (1 - t ^ 2) with hr
  have hrpos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hcpos
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hreq : r ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hr, Real.sq_sqrt (le_of_lt hcpos)]
    linarith [hpow]
  have habsa : |a| ≤ r := by
    have h1 : a ^ 2 ≤ r ^ 2 := by linarith [hreq, sq_nonneg b]
    have h2 : |a| ≤ |r| := sq_le_sq.mp h1
    rwa [abs_of_nonneg (le_of_lt hrpos)] at h2
  have hsub : |a / r| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (le_of_lt hrpos)]
    exact (div_le_one hrpos).mpr habsa
  have hlo : -1 ≤ a / r := (abs_le.mp hsub).1
  have hhi : a / r ≤ 1 := (abs_le.mp hsub).2
  set s : ℝ := Real.arccos (a / r) with hs
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.arccos_nonneg (a / r)
  have hsL : s ≤ Real.pi := by rw [hs]; exact Real.arccos_le_pi (a / r)
  have hcos_s : Real.cos s = a / r := by rw [hs]; exact Real.cos_arccos hlo hhi
  have hsin_s : Real.sin s = b / r := by
    rw [hs, Real.sin_arccos]
    have h1 : (1 : ℝ) - (a / r) ^ 2 = b ^ 2 / r ^ 2 := by
      have h2 : r ^ 2 - a ^ 2 = b ^ 2 := by linarith
      calc (1 : ℝ) - (a / r) ^ 2
          = (r ^ 2 - a ^ 2) / r ^ 2 := by field_simp [hrne]
        _ = b ^ 2 / r ^ 2 := by rw [h2]
    rw [h1, Real.sqrt_div (sq_nonneg b) (r ^ 2), Real.sqrt_sq hb0',
      Real.sqrt_sq (le_of_lt hrpos)]
  -- ---------- 4. L > 0 ----------
  have hne : v i ≠ v (finRotate (n + 3) i) := by
    intro he
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCrossingCellGlue.gl_rot_ne n i (hinj he).symm
  have hdot1 : v i ⬝ᵥ v (finRotate (n + 3) i) < 1 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_ne_one (hunit i)
      (hunit (finRotate (n + 3) i)) hne
  have hLpos : 0 < L := by
    rw [hL]
    exact Real.arccos_pos.mpr hdot1
  -- ---------- 5. s <= L (next edge) ----------
  have hs_le_L : s ≤ L := by
    by_contra hc
    push_neg at hc
    obtain ⟨ε, hε0, hεπ, hnext, _⟩ :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.NextVertexNormalFormula.main n v hpg i
    have hEx : (-Real.sin L • b0 + Real.cos L • T) ⬝ᵥ x = r * Real.sin (s - L) := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [← ha, ← hb]
      have h1 : a = r * Real.cos s := by
        rw [hcos_s, mul_comm r (a / r), div_mul_cancel₀ a hrne]
      have h2 : b = r * Real.sin s := by
        rw [hsin_s, mul_comm r (b / r), div_mul_cancel₀ b hrne]
      rw [h1, h2, Real.sin_sub]
      ring
    have hsub2 : 0 < Real.sin (s - L) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith
      · linarith
    have hExpos : 0 < (-Real.sin L • b0 + Real.cos L • T) ⬝ᵥ x := by
      rw [hEx]
      exact mul_pos hrpos hsub2
    have hnextx : pgNrm n v (finRotate (n + 3) i) ⬝ᵥ x
        = Real.cos ε * t - Real.sin ε * ((-Real.sin L • b0 + Real.cos L • T) ⬝ᵥ x) := by
      rw [hnext, ← hN, ← hT, ← hb0, ← hL]
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [← ht]
    have hge : t ≤ pgNrm n v (finRotate (n + 3) i) ⬝ᵥ x := hmin (finRotate (n + 3) i)
    have hcos1 : Real.cos ε - 1 ≤ 0 := sub_nonpos.mpr (Real.cos_le_one ε)
    have h1 : Real.sin ε * ((-Real.sin L • b0 + Real.cos L • T) ⬝ᵥ x)
        ≤ (Real.cos ε - 1) * t := by
      linarith
    have h2 : (Real.cos ε - 1) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcos1 ht0
    have h3 : 0 < Real.sin ε * ((-Real.sin L • b0 + Real.cos L • T) ⬝ᵥ x) :=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi hε0 hεπ) hExpos
    linarith
  -- ---------- 6. conclusion ----------
  have hch : Real.cos (Real.arcsin t) = r := by rw [Real.cos_arcsin, hr]
  have hsh : Real.sin (Real.arcsin t) = t :=
    Real.sin_arcsin (by linarith) (le_of_lt ht1)
  have hpt : pgPt n v i s = Real.cos s • b0 + Real.sin s • T := by
    rw [hb0, hT]
    rfl
  refine ⟨s, Real.arcsin t, hs0, hs_le_L, Real.arcsin_nonneg.mpr ht0, ?_⟩
  refine ⟨by rw [hsh], (Real.arcsin_mem_Icc t).2, ?_⟩
  rw [hch, hsh, hpt]
  simp only [smul_add, smul_smul]
  have hra : r * (a / r) = a := by rw [mul_comm r (a / r), div_mul_cancel₀ a hrne]
  have hrb : r * (b / r) = b := by rw [mul_comm r (b / r), div_mul_cancel₀ b hrne]
  rw [hcos_s, hsin_s, hra, hrb]
  exact hexp


end SphereLib.Internal.Region.ConvexPolygonCellCondition.NearestBoundarySide
