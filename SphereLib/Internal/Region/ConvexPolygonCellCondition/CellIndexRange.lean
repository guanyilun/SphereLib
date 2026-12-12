import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_range of blueprint POLYCELLS2_pl_core -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.CellIndexRange

-- POLYCELLS2_pl_core_pc_range : every occupied cell k of edge i lies in
--   [ (K-1)δ , len(i) - (K-1)δ ]  along the edge arc, where K = pgK n v and R = K*δ.
-- Pure arithmetic on the definitions
--   pgCount n v δ R i = Nat.floor ((pgLen n v i - 2 * R) / δ)
--   pgStart n v δ R σ i = (pgLen n v i - (pgCount n v δ R i : ℝ) * δ) / 2 + σ i
-- together with pgShift (0 ≤ σ i ≤ δ/4) and Nat.floor_le.

-- Arithmetic core, stated for L = pgLen n v i, K = pgK n v, si = σ i.
theorem pc_arith (L K δ si : ℝ) (C : ℕ) (k : ℕ)
    (hδ : 0 < δ)
    (hC : C = Nat.floor ((L - 2 * (K * δ)) / δ))
    (hk : k < C)
    (hσ0 : 0 ≤ si)
    (hσ1 : si ≤ δ / 4) :
    (K - 1) * δ ≤ (L - (C : ℝ) * δ) / 2 + si + (k : ℝ) * δ ∧
      (L - (C : ℝ) * δ) / 2 + si + ((k : ℝ) + 1) * δ ≤ L - (K - 1) * δ := by
  have hδ0 : (0:ℝ) ≤ δ := le_of_lt hδ
  -- the floor argument is nonnegative (otherwise C = 0 and k < C is impossible)
  have hx0 : (0:ℝ) ≤ (L - 2 * (K * δ)) / δ := by
    by_contra h
    have hlt : (L - 2 * (K * δ)) / δ < 0 := by linarith
    have hle : (L - 2 * (K * δ)) / δ ≤ 0 := le_of_lt hlt
    have hz : C = 0 := by
      rw [hC]
      exact Nat.floor_of_nonpos hle
    omega
  -- Nat.floor_le : count * δ ≤ len - 2 * K * δ
  have hfl : (C:ℝ) ≤ (L - 2 * (K * δ)) / δ := by
    rw [hC]
    exact Nat.floor_le hx0
  have hCδ : (C:ℝ) * δ ≤ L - 2 * (K * δ) := by
    have h := mul_le_mul_of_nonneg_right hfl hδ0
    rw [div_mul_cancel₀ _ (ne_of_gt hδ)] at h
    exact h
  -- k < C in ℕ gives (k : ℝ) + 1 ≤ C
  have hk1 : (k:ℝ) + 1 ≤ C := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hTwo : 2 * (K * δ) ≤ L - (C:ℝ) * δ := by linarith
  have e : (K - 1) * δ = K * δ - δ := by ring
  constructor
  · -- lower end: start + kδ ≥ (L - Cδ)/2 ≥ Kδ ≥ (K-1)δ
    rw [e]
    have m1 : (0:ℝ) ≤ (k:ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ0
    have m2 : (0:ℝ) ≤ si := hσ0
    nlinarith [hTwo]
  · -- upper end: start + (k+1)δ ≤ (L + Cδ)/2 + δ/4 ≤ L - Kδ + δ/4 ≤ L - (K-1)δ
    rw [e]
    have p : ((k:ℝ) + 1) * δ ≤ (C:ℝ) * δ := mul_le_mul_of_nonneg_right hk1 hδ0
    nlinarith [hTwo, p, hσ1]

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∀ (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ), 0 < δ → pgShift n δ σ →
      k < pgCount n v δ (pgK n v * δ) i →
      (pgK n v - 1) * δ ≤ pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ ∧
        pgStart n v δ (pgK n v * δ) σ i + ((k : ℝ) + 1) * δ ≤ pgLen n v i - (pgK n v - 1) * δ := by
  intro n v hpoly δ σ i k hδ hsh hk
  have hσ0 : (0:ℝ) ≤ σ i := (hsh i).1
  have hσ1 : σ i ≤ δ / 4 := (hsh i).2
  have hC : pgCount n v δ (pgK n v * δ) i
      = Nat.floor ((pgLen n v i - 2 * (pgK n v * δ)) / δ) := rfl
  exact pc_arith (pgLen n v i) (pgK n v) δ (σ i) (pgCount n v δ (pgK n v * δ) i) k
    hδ hC hk hσ0 hσ1


end SphereLib.Internal.Region.ConvexPolygonCellCondition.CellIndexRange
