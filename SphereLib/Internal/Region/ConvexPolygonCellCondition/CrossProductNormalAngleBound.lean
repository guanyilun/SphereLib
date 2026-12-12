import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet_pf_perp of blueprint POLYCELLS2_pl_feet -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.CrossProductNormalAngleBound

-- POLYCELLS2_pl_feet_pf_perp: for orthonormal n1, n2 and unit x with |x.n1|, |x.n2| <= s <= 1/2
-- and 0 <= x.(n1 x n2), one has  Real.arccos (x.(n1 x n2)) <= 2 * s.
--
-- Plan (Parseval in the orthonormal frame n1, n2, F = n1 x n2):
--   1. F is a unit vector orthogonal to n1 and n2 (cross_dot_cross).
--   2. x x F = (x.n2) n1 - (x.n1) n2  (cross_cross_eq_smul_sub_smul'), so
--      |x x F|^2 = (x.n1)^2 + (x.n2)^2, while |x x F|^2 = |x|^2 |F|^2 - (x.F)^2
--      (cross_dot_cross).  Hence (x.n1)^2 + (x.n2)^2 + (x.F)^2 = 1 (Parseval).
--   3. So (x.F)^2 >= 1 - 2 s^2 and, with 0 <= x.F, x.F >= sqrt (1 - 2 s^2).
--   4. arccos antitone gives arccos (x.F) <= arccos (sqrt (1 - 2 s^2)) <= arccos (cos (2 s)) = 2 s.
--   5. cos (2 s) <= sqrt (1 - 2 s^2)  is equivalent to  sin^2 (2 s) >= 2 s^2 since
--      cos^2 (2 s) = 1 - sin^2 (2 s), and sin (2 s) >= (5/3) s follows from
--      sin t >= t - t^3 / 6 and s ^ 3 <= s / 4.

theorem parseval_three (x n₁ n₂ : Fin 3 → ℝ)
    (hxx : x ⬝ᵥ x = 1) (h11 : n₁ ⬝ᵥ n₁ = 1) (h22 : n₂ ⬝ᵥ n₂ = 1) (h12 : n₁ ⬝ᵥ n₂ = 0) :
    (x ⬝ᵥ n₁) ^ 2 + (x ⬝ᵥ n₂) ^ 2 + (x ⬝ᵥ crossProduct n₁ n₂) ^ 2 = 1 := by
  have h21 : n₂ ⬝ᵥ n₁ = 0 := (dotProduct_comm n₂ n₁).trans h12
  have hFF : crossProduct n₁ n₂ ⬝ᵥ crossProduct n₁ n₂ = 1 := by
    rw [cross_dot_cross n₁ n₂ n₁ n₂, h11, h22, h12, h21]
    ring
  have h1x : n₁ ⬝ᵥ x = x ⬝ᵥ n₁ := dotProduct_comm n₁ x
  have hex : crossProduct x (crossProduct n₁ n₂) = (x ⬝ᵥ n₂) • n₁ - (x ⬝ᵥ n₁) • n₂ := by
    rw [cross_cross_eq_smul_sub_smul' x n₁ n₂, h1x]
  have hexp : ((x ⬝ᵥ n₂) • n₁ - (x ⬝ᵥ n₁) • n₂) ⬝ᵥ ((x ⬝ᵥ n₂) • n₁ - (x ⬝ᵥ n₁) • n₂)
      = (x ⬝ᵥ n₂) ^ 2 * (n₁ ⬝ᵥ n₁) + (x ⬝ᵥ n₁) ^ 2 * (n₂ ⬝ᵥ n₂)
        - (x ⬝ᵥ n₂) * (x ⬝ᵥ n₁) * (n₁ ⬝ᵥ n₂) - (x ⬝ᵥ n₁) * (x ⬝ᵥ n₂) * (n₂ ⬝ᵥ n₁) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hcross : crossProduct x (crossProduct n₁ n₂) ⬝ᵥ crossProduct x (crossProduct n₁ n₂)
      = (x ⬝ᵥ x) * (crossProduct n₁ n₂ ⬝ᵥ crossProduct n₁ n₂)
        - (x ⬝ᵥ crossProduct n₁ n₂) * (crossProduct n₁ n₂ ⬝ᵥ x) :=
    cross_dot_cross x (crossProduct n₁ n₂) x (crossProduct n₁ n₂)
  have hcomm : crossProduct n₁ n₂ ⬝ᵥ x = x ⬝ᵥ crossProduct n₁ n₂ :=
    dotProduct_comm (crossProduct n₁ n₂) x
  rw [hxx, hFF, hcomm, hex, hexp, h11, h22, h12, h21] at hcross
  nlinarith

theorem sq_le_one_fourth (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) : s ^ 2 ≤ 1 / 4 := by
  have h := mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - s) (by linarith : (0:ℝ) ≤ 1 / 2 + s)
  have heq : (1 / 2 - s) * (1 / 2 + s) = 1 / 4 - s ^ 2 := by ring
  rw [heq] at h
  linarith

theorem sin_two_mul_lower (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (5 / 3 : ℝ) * s ≤ Real.sin (2 * s) := by
  have hsub : (2 * s) - (2 * s) ^ 3 / 6 ≤ Real.sin (2 * s) :=
    Real.sin_ge_sub_cube (by linarith)
  have hcube : s ^ 3 ≤ s / 4 := by
    have hp : s ^ 2 - 1 / 4 ≤ 0 := sub_nonpos.mpr (sq_le_one_fourth s hs0 hs1)
    have h := mul_nonpos_of_nonneg_of_nonpos hs0 hp
    have heq : s * (s ^ 2 - 1 / 4) = s ^ 3 - s / 4 := by ring
    rw [heq] at h
    linarith
  have hnorm : (2 * s) ^ 3 / 6 = (4 / 3 : ℝ) * s ^ 3 := by ring
  rw [hnorm] at hsub
  linarith

theorem sin_two_sq_lower (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    2 * s ^ 2 ≤ Real.sin (2 * s) ^ 2 := by
  have hsin := sin_two_mul_lower s hs0 hs1
  have h := mul_nonneg (by linarith : (0:ℝ) ≤ Real.sin (2 * s) - (5 / 3) * s)
    (by linarith : (0:ℝ) ≤ Real.sin (2 * s) + (5 / 3) * s)
  have heq : (Real.sin (2 * s) - (5 / 3) * s) * (Real.sin (2 * s) + (5 / 3) * s)
      = Real.sin (2 * s) ^ 2 - (25 / 9) * s ^ 2 := by ring
  rw [heq] at h
  nlinarith [sq_nonneg s]

theorem cos_le_sqrt_one_sub (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.cos (2 * s) ≤ Real.sqrt (1 - 2 * s ^ 2) := by
  have h2spi2 : 2 * s ≤ Real.pi / 2 := by
    have : (2:ℝ) ≤ Real.pi := Real.two_le_pi
    linarith
  have hcos0 : 0 ≤ Real.cos (2 * s) :=
    Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; linarith, h2spi2⟩
  have h1m : 0 ≤ 1 - 2 * s ^ 2 := by nlinarith
  rw [Real.le_sqrt hcos0 h1m]
  have htrig : Real.cos (2 * s) ^ 2 = 1 - Real.sin (2 * s) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * s)]
  rw [htrig]
  nlinarith [sin_two_sq_lower s hs0 hs1]

theorem main (x n₁ n₂ : Fin 3 → ℝ) (s : ℝ)
    (hxx : x ⬝ᵥ x = 1) (h11 : n₁ ⬝ᵥ n₁ = 1) (h22 : n₂ ⬝ᵥ n₂ = 1) (h12 : n₁ ⬝ᵥ n₂ = 0)
    (h1 : |x ⬝ᵥ n₁| ≤ s) (h2 : |x ⬝ᵥ n₂| ≤ s) (hs : s ≤ 1 / 2)
    (hF : 0 ≤ x ⬝ᵥ crossProduct n₁ n₂) :
    Real.arccos (x ⬝ᵥ crossProduct n₁ n₂) ≤ 2 * s := by
  have hs0 : 0 ≤ s := le_trans (abs_nonneg (x ⬝ᵥ n₁)) h1
  have h1s : (x ⬝ᵥ n₁) ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hs0])
  have h2s : (x ⬝ᵥ n₂) ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hs0])
  have hpar := parseval_three x n₁ n₂ hxx h11 h22 h12
  have hlow : 1 - 2 * s ^ 2 ≤ (x ⬝ᵥ crossProduct n₁ n₂) ^ 2 := by nlinarith
  have hsF : Real.sqrt (1 - 2 * s ^ 2) ≤ x ⬝ᵥ crossProduct n₁ n₂ :=
    (Real.sqrt_le_left hF).mpr hlow
  have hcos : Real.cos (2 * s) ≤ Real.sqrt (1 - 2 * s ^ 2) :=
    cos_le_sqrt_one_sub s hs0 hs
  calc Real.arccos (x ⬝ᵥ crossProduct n₁ n₂)
      ≤ Real.arccos (Real.sqrt (1 - 2 * s ^ 2)) := Real.arccos_le_arccos hsF
    _ ≤ Real.arccos (Real.cos (2 * s)) := Real.arccos_le_arccos hcos
    _ = 2 * s := Real.arccos_cos (by linarith)
      (by have := Real.two_le_pi; linarith)


end SphereLib.Internal.Region.ConvexPolygonCellCondition.CrossProductNormalAngleBound
