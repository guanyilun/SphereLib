import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.CrossProductNormalAngleBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_adj_aa_prev of blueprint POLYCELLS2_pl_core_pc_adj -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.PreviousVertexNormalFormula

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i : Fin (n + 3)), ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi ∧
      pgNrm n v ((finRotate (n + 3)).symm i) = Real.cos ε • pgNrm n v i + Real.sin ε • pgTng n v i ∧
        1 + Real.cos (ε / 2) ≤ (pgK n v - 1) * Real.cos (ε / 2) := by
  intro n v hp i
  rcases hp with ⟨_, hunit, _, hturn, _⟩
  set p : Fin (n + 3) := (finRotate (n + 3)).symm i
  have hri : finRotate (n + 3) p = i := (finRotate (n + 3)).apply_symm_apply i
  set N := pgNrm n v i
  set T := pgTng n v i
  set N' := pgNrm n v p
  set b := v i
  set a := v p
  -- turn determinant at p (its "next" vertex is i)
  have hturn' : (0:ℝ) < Matrix.det ![v p, v i, v (finRotate (n + 3) i)] := by
    have h := hturn p
    rw [hri] at h
    exact h
  -- frame facts at i and at p
  have Fi := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.nrm_facts n v i hunit hturn
  have Fp := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.nrm_facts n v p hunit hturn
  have NNN : N ⬝ᵥ N = 1 := Fi.1
  have TTT : T ⬝ᵥ T = 1 := Fi.2.1
  have Nbb : N ⬝ᵥ b = 0 := Fi.2.2.2.2.1
  have bN : b ⬝ᵥ N = 0 := Fi.2.2.2.2.2
  have NTN : N' ⬝ᵥ N' = 1 := Fp.1
  have NT : N ⬝ᵥ T = 0 := by
    show pgNrm n v i ⬝ᵥ crossProduct (pgNrm n v i) (v i) = 0
    exact dot_self_cross (pgNrm n v i) (v i)
  have TN : T ⬝ᵥ N = 0 := (dotProduct_comm T N).trans NT
  have hTcross : crossProduct N b = T := rfl
  -- N' ⟂ v i
  have N'b : N' ⬝ᵥ b = 0 := by
    have h1 : N' = (Real.sqrt (crossProduct (v p) (v (finRotate (n + 3) p)) ⬝ᵥ
        crossProduct (v p) (v (finRotate (n + 3) p))))⁻¹ •
        crossProduct (v p) (v (finRotate (n + 3) p)) := rfl
    rw [h1, hri, smul_dotProduct]
    rw [dotProduct_comm (crossProduct (v p) (v i)) (v i), dot_cross_self (v p) (v i)]
    rw [smul_eq_mul, mul_zero]
  -- Parseval in the ONB {N, b, N×b = T}
  have hpar : (N' ⬝ᵥ N) ^ 2 + (N' ⬝ᵥ b) ^ 2 + (N' ⬝ᵥ crossProduct N b) ^ 2 = 1 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.CrossProductNormalAngleBound.parseval_three N' N b NTN NNN (hunit i) Nbb
  set c := N' ⬝ᵥ N
  set s0 := N' ⬝ᵥ T
  have z2 : (0:ℝ) ^ 2 = 0 := by norm_num
  have hsq : c ^ 2 + s0 ^ 2 = 1 := by
    rw [N'b, z2, add_zero, hTcross] at hpar
    exact hpar
  -- decomposition N' = c • N + s0 • T
  have hDD : (N' - c • N - s0 • T) ⬝ᵥ (N' - c • N - s0 • T) = 0 := by
    have h1 : (N' - c • N - s0 • T) ⬝ᵥ (N' - c • N - s0 • T)
        = N' ⬝ᵥ N' - 2 * c * (N' ⬝ᵥ N) - 2 * s0 * (N' ⬝ᵥ T)
            + c ^ 2 * (N ⬝ᵥ N) + s0 ^ 2 * (T ⬝ᵥ T) + 2 * c * s0 * (N ⬝ᵥ T) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm N N', dotProduct_comm T N', TN, NT]
      ring
    rw [h1, NTN, NNN, TTT, NT]
    nlinarith only [hsq]
  have hD : N' - c • N - s0 • T = 0 := dotProduct_self_eq_zero.mp hDD
  have hdec : N' = c • N + s0 • T := by
    have hsub : N' - (c • N + s0 • T) = N' - c • N - s0 • T := (sub_sub N' (c • N) (s0 • T)).symm
    rw [← hsub] at hD
    exact sub_eq_zero.mp hD
  -- positivity of the two normalization factors
  have hti := hturn i
  have cra_pos : 0 < crossProduct (v p) (v i) ⬝ᵥ crossProduct (v p) (v i) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.dot_self_pos
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.cross_ne_zero_of_turn
        (v p) (v i) (v (finRotate (n + 3) i)) hturn')
  have crb_pos : 0 < crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i)) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.dot_self_pos
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.cross_ne_zero_of_turn
        (v i) (v (finRotate (n + 3) i)) (v (finRotate (n + 3) (finRotate (n + 3) i))) hti)
  -- a · N > 0 (strict turn at p)
  have aN_pos : 0 < a ⬝ᵥ N := by
    have hN : N = (Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
        crossProduct (v i) (v (finRotate (n + 3) i))))⁻¹ •
        crossProduct (v i) (v (finRotate (n + 3) i)) := rfl
    rw [hN, dotProduct_smul, smul_eq_mul]
    have htrip : v p ⬝ᵥ crossProduct (v i) (v (finRotate (n + 3) i))
        = Matrix.det ![v p, v i, v (finRotate (n + 3) i)] :=
      triple_product_eq_det (v p) (v i) (v (finRotate (n + 3) i))
    rw [htrip]
    exact mul_pos (by { rw [inv_pos]; exact (Real.sqrt_pos).mpr crb_pos }) hturn'
  -- s0 = (|v p × v i|)⁻¹ * (v p · N) > 0
  have s0_eq : s0 = (Real.sqrt (crossProduct (v p) (v i) ⬝ᵥ crossProduct (v p) (v i)))⁻¹
      * (v p ⬝ᵥ N) := by
    show N' ⬝ᵥ T = _
    have heq : crossProduct (v p) (v i) ⬝ᵥ T = v p ⬝ᵥ N := by
      have hT : T = crossProduct N (v i) := rfl
      rw [hT]
      have hcross : crossProduct (v p) (v i) ⬝ᵥ crossProduct N (v i)
          = (v p ⬝ᵥ N) * (v i ⬝ᵥ v i) - (v p ⬝ᵥ v i) * (v i ⬝ᵥ N) :=
        cross_dot_cross (v p) (v i) N (v i)
      rw [hcross]
      have viN : v i ⬝ᵥ N = 0 := bN
      have vib : v i ⬝ᵥ v i = 1 := hunit i
      rw [vib, viN]
      ring
    have hN' : N' = (Real.sqrt (crossProduct (v p) (v (finRotate (n + 3) p)) ⬝ᵥ
        crossProduct (v p) (v (finRotate (n + 3) p))))⁻¹ •
        crossProduct (v p) (v (finRotate (n + 3) p)) := rfl
    rw [hN', hri, smul_dotProduct, smul_eq_mul, heq]
  have s0_pos : 0 < s0 := by
    rw [s0_eq]
    exact mul_pos (by { rw [inv_pos]; exact (Real.sqrt_pos).mpr cra_pos }) aN_pos
  -- c ∈ (-1, 1)
  have hs0sq : 0 < s0 ^ 2 := sq_pos_iff.mpr (ne_of_gt s0_pos)
  have hc2 : c ^ 2 < 1 := by linarith only [hsq, hs0sq]
  have hclt : c < 1 := by nlinarith only [hc2, sq_nonneg (c - 1)]
  have hcgt : -1 < c := by nlinarith only [hc2, sq_nonneg (c + 1)]
  -- the angle
  set ε0 := Real.arccos c
  have hε1 : 0 < ε0 := Real.arccos_pos.mpr hclt
  have hε2 : ε0 < Real.pi := Real.arccos_lt_pi.mpr hcgt
  have hcos : Real.cos ε0 = c := Real.cos_arccos (le_of_lt hcgt) (le_of_lt hclt)
  have hsin : Real.sin ε0 = s0 := by
    show Real.sin (Real.arccos c) = s0
    rw [Real.sin_arccos]
    have hs : 1 - c ^ 2 = s0 ^ 2 := by linarith only [hsq]
    rw [hs, Real.sqrt_sq_eq_abs, abs_of_pos s0_pos]
  have hvec : N' = Real.cos ε0 • N + Real.sin ε0 • T := by
    rw [hcos, hsin]
    exact hdec
  -- K bound
  set f : Fin (n + 3) → ℝ := fun j =>
    (1:ℝ) / Real.sin ((Real.pi - Real.arccos (pgNrm n v ((finRotate (n + 3)).symm j) ⬝ᵥ pgNrm n v j)) / 2)
  have hk : pgK n v = 2 + ∑ j, f j := rfl
  have fi : f i = 1 / Real.cos (ε0 / 2) := by
    show (1:ℝ) / Real.sin ((Real.pi - Real.arccos (pgNrm n v ((finRotate (n + 3)).symm i) ⬝ᵥ pgNrm n v i)) / 2)
      = 1 / Real.cos (ε0 / 2)
    have h1 : (finRotate (n + 3)).symm i = p := rfl
    rw [h1]
    have h2 : pgNrm n v p ⬝ᵥ pgNrm n v i = c := rfl
    rw [h2]
    have h3 : Real.arccos c = ε0 := rfl
    rw [h3]
    have h4 : (Real.pi - ε0) / 2 = Real.pi / 2 - ε0 / 2 := by ring
    rw [h4, Real.sin_pi_div_two_sub]
  have fge : ∀ j : Fin (n + 3), 0 ≤ f j := by
    intro j
    have ha1 : (0:ℝ) ≤ Real.arccos (pgNrm n v ((finRotate (n + 3)).symm j) ⬝ᵥ pgNrm n v j) :=
      Real.arccos_nonneg _
    have ha2 : Real.arccos (pgNrm n v ((finRotate (n + 3)).symm j) ⬝ᵥ pgNrm n v j) ≤ Real.pi :=
      Real.arccos_le_pi _
    have hsin0 : (0:ℝ) ≤ Real.sin ((Real.pi - Real.arccos
        (pgNrm n v ((finRotate (n + 3)).symm j) ⬝ᵥ pgNrm n v j)) / 2) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · linarith only [ha2]
      · linarith only [ha1, Real.pi_pos]
    exact div_nonneg zero_le_one hsin0
  have hsum : 1 / Real.cos (ε0 / 2) ≤ ∑ j, f j := by
    rw [← fi]
    exact Finset.single_le_sum (fun j _ => fge j) (Finset.mem_univ i)
  have hcos2 : 0 < Real.cos (ε0 / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith only [hε1, Real.pi_pos]
    · linarith only [hε2]
  have hK : 1 + Real.cos (ε0 / 2) ≤ (pgK n v - 1) * Real.cos (ε0 / 2) := by
    have h2 : (2:ℝ) + 1 / Real.cos (ε0 / 2) ≤ pgK n v := by
      rw [hk]
      linarith only [hsum]
    have hcosne : Real.cos (ε0 / 2) ≠ 0 := ne_of_gt hcos2
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hcos2)
    have heq1 : ((2:ℝ) + 1 / Real.cos (ε0 / 2)) * Real.cos (ε0 / 2)
        = 2 * Real.cos (ε0 / 2) + 1 := by
      rw [add_mul, one_div_mul_cancel hcosne]
    rw [heq1] at hmul
    have heq2 : (pgK n v - 1) * Real.cos (ε0 / 2)
        = pgK n v * Real.cos (ε0 / 2) - Real.cos (ε0 / 2) := by ring
    rw [heq2]
    linarith only [hmul]
  exact ⟨ε0, hε1, hε2, hvec, hK⟩


end SphereLib.Internal.Region.ConvexPolygonCellCondition.PreviousVertexNormalFormula
