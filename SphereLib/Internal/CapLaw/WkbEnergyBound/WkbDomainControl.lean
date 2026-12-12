import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.WkbEnergyBound.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.WkbEnergyBound.Defs

/-! leaf H3WE_we_domain of blueprint H3WE -/

namespace SphereLib.Internal.CapLaw.WkbEnergyBound.WkbDomainControl

theorem main : SphereLib.Internal.CapLaw.WkbEnergyBound.Defs.weDomain := by
  intro Θ δ d L m l hΘ hΘpi hδ hδ1 hg hbulk hl
  change (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) at hbulk
  have hhalf : Real.pi / 2 < Real.pi := by nlinarith [Real.pi_pos]
  have hsinΘ : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ (lt_of_le_of_lt hΘpi hhalf)
  have hcoefle : (1 - δ) * Real.sin Θ ≤ 1 := by
    calc
      (1 - δ) * Real.sin Θ ≤ 1 * Real.sin Θ := by
        apply mul_le_mul_of_nonneg_right
        · linarith
        · exact le_of_lt hsinΘ
      _ ≤ 1 := by simpa using Real.sin_le_one Θ
  have hLbound : (m : ℝ) ≤ (L : ℝ) := by
    calc
      (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) := hbulk
      _ ≤ (L : ℝ) := by
        calc
          (1 - δ) * Real.sin Θ * (L : ℝ) ≤ 1 * (L : ℝ) :=
            mul_le_mul_of_nonneg_right hcoefle (Nat.cast_nonneg L)
          _ = (L : ℝ) := by ring
  have hmL : m ≤ L := by exact_mod_cast hLbound
  have hLm : L ≤ l := by
    rcases hl with h | h
    · exact h ▸ Nat.le_refl L
    · rw [h]
      exact Nat.le_succ L
  have hml : m ≤ l := le_trans hmL hLm
  refine ⟨hml, ?_⟩
  intro t ht
  change 0 < t ∧ t < Real.pi ∧ (m : ℝ) <
    SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l * Real.sin t
  have htpos : 0 < t := lt_of_lt_of_le hg.2.1 ht.1
  have htlt : t < Real.pi := lt_of_le_of_lt ht.2 hg.2.2.1
  have hsinT : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi htpos htlt
  have hkpos : 0 < SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l := by
    simp [SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k]
    positivity
  have hkL : (L : ℝ) ≤ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l := by
    have hcast : (L : ℝ) ≤ (l : ℝ) := by exact_mod_cast hLm
    simp [SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k]
    linarith
  have hsinbound : (1 - δ / 2) * Real.sin Θ ≤ Real.sin t := hg.2.2.2 t ht
  have hBpos : 0 < (1 - δ / 2) * Real.sin Θ := by
    apply mul_pos
    · linarith
    · exact hsinΘ
  refine ⟨htpos, htlt, ?_⟩
  change (m : ℝ) < SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l * Real.sin t
  by_cases hLzero : L = 0
  · have hmzero : m = 0 := by
      have hmreal : (m : ℝ) ≤ 0 := by simpa [hLzero] using hbulk
      exact_mod_cast (le_antisymm hmreal (Nat.cast_nonneg m))
    simpa [hmzero] using mul_pos hkpos hsinT
  · have hLpos : 0 < (L : ℝ) := by
      have : 0 < L := Nat.pos_of_ne_zero hLzero
      exact_mod_cast this
    have hcoeflt : (1 - δ) * Real.sin Θ < (1 - δ / 2) * Real.sin Θ := by
      have hδmul : 0 < δ * Real.sin Θ := mul_pos hδ hsinΘ
      nlinarith
    have hmajor : (1 - δ) * Real.sin Θ * (L : ℝ) <
        (1 - δ / 2) * Real.sin Θ * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l := by
      calc
        (1 - δ) * Real.sin Θ * (L : ℝ) < (1 - δ / 2) * Real.sin Θ * (L : ℝ) :=
          mul_lt_mul_of_pos_right hcoeflt hLpos
        _ ≤ (1 - δ / 2) * Real.sin Θ * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l :=
          mul_le_mul_of_nonneg_left hkL (le_of_lt hBpos)
    have hlast : (1 - δ / 2) * Real.sin Θ * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l ≤
        SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l * Real.sin t := by
      calc
        (1 - δ / 2) * Real.sin Θ * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l ≤
            Real.sin t * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l :=
          mul_le_mul_of_nonneg_right hsinbound (le_of_lt hkpos)
        _ = SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l * Real.sin t := by ring
    exact lt_of_le_of_lt hbulk (lt_of_lt_of_le hmajor hlast)


end SphereLib.Internal.CapLaw.WkbEnergyBound.WkbDomainControl
