import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
import SphereLib.Internal.CapLaw.BulkPhaseGapBound.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
open SphereLib.Internal.CapLaw.BulkPhaseGapBound.Defs

/-! leaf H3AP_ap_ratio of blueprint H3AP -/

namespace SphereLib.Internal.CapLaw.BulkPhaseGapBound.RegularityRatioIdentity

theorem main : SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs.crRatio := by
  intro Θ δ d L m l t hΘ hΘpi hδ hδ1 hgood hbulk hl ht
  change (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) at hbulk
  rcases hgood with ⟨hd, hΘd, hdpi, hgood⟩
  have hsinΘ : 0 < Real.sin Θ := by
    apply Real.sin_pos_of_pos_of_lt_pi hΘ
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  have hfloor : (1 - δ / 2) * Real.sin Θ ≤ Real.sin t := hgood t ht
  let A : ℝ := 1 - δ
  let D : ℝ := 1 - δ / 2
  let S : ℝ := Real.sin Θ
  let T : ℝ := Real.sin t
  let c : ℝ := (m : ℝ) / SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l
  have hA : 0 < A := by
    dsimp [A]
    linarith
  have hD : 0 < D := by
    dsimp [D]
    linarith
  have hS : 0 < S := by
    exact hsinΘ
  have hfloor' : D * S ≤ T := by
    simpa [D, S, T] using hfloor
  have hT : 0 < T := lt_of_lt_of_le (mul_pos hD hS) hfloor'
  have hLk : (L : ℝ) ≤ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l := by
    rcases hl with hl | hl
    · subst l
      dsimp [SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k]
      linarith
    · rw [hl]
      dsimp [SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k]
      push_cast
      linarith
  have hk : 0 < SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l := by
    dsimp [SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k]
    positivity
  have hAS : 0 ≤ A * S := mul_nonneg (le_of_lt hA) (le_of_lt hS)
  have hmbound : (m : ℝ) ≤ (A * S) * (L : ℝ) := by
    simpa [A, S] using hbulk
  have hmboundK : (m : ℝ) ≤ (A * S) * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l :=
    le_trans hmbound (mul_le_mul_of_nonneg_left hLk hAS)
  have hc_le : c ≤ A * S := by
    dsimp [c]
    exact (div_le_iff₀ hk).2 (by nlinarith [hmboundK])
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (Nat.cast_nonneg m) (le_of_lt hk)
  have hSle1 : S ≤ 1 := by
    dsimp [S]
    exact Real.sin_le_one Θ
  have hASle1 : A * S ≤ 1 := by
    calc
      A * S ≤ 1 * S := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (le_of_lt hS)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hSle1 (by norm_num)
      _ = 1 := by ring
  have hc1 : c ≤ 1 := le_trans hc_le hASle1
  have hratio : c / T ≤ A / D := by
    rw [div_le_div_iff₀ hT hD]
    calc
      c * D ≤ (A * S) * D := mul_le_mul_of_nonneg_right hc_le (le_of_lt hD)
      _ = A * (D * S) := by ring
      _ ≤ A * T := mul_le_mul_of_nonneg_left hfloor' (le_of_lt hA)
  exact ⟨hfloor, by simpa [c], by simpa [c] using hc1, by simpa [c, A, D, T] using hratio⟩


end SphereLib.Internal.CapLaw.BulkPhaseGapBound.RegularityRatioIdentity
