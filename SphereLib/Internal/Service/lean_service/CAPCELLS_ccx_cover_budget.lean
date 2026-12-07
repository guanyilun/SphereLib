import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.CAPCELLSDefs
import SphereLib.Internal.Service.lean_service.HEMICELLS_whole
open Matrix
open SphereLib.Internal.Service.lean_service.CAPCELLSDefs

/-! leaf CAPCELLS_ccx_cover_budget of blueprint CAPCELLS -/

namespace SphereLib.Internal.Service.lean_service.CAPCELLS_ccx_cover_budget

/-- the `hcBox`-measure of a product rectangle is at most its euclidean area -/
theorem ccx_rect_le (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    MeasureTheory.Measure.real
      (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (Set.Icc a b ×ˢ Set.Icc c d)
      ≤ (b - a) * (d - c) := by
  have hvol : MeasureTheory.volume (Set.Icc a b ×ˢ Set.Icc c d)
      = ENNReal.ofReal ((b - a) * (d - c)) := by
    change ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume)
      (Set.Icc a b ×ˢ Set.Icc c d) = _
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
  have hle : SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox (Set.Icc a b ×ˢ Set.Icc c d)
      ≤ ENNReal.ofReal ((b - a) * (d - c)) :=
    (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox_le_volume
      (Set.Icc a b ×ˢ Set.Icc c d)).trans_eq hvol
  change ENNReal.toReal (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox
      (Set.Icc a b ×ˢ Set.Icc c d)) ≤ (b - a) * (d - c)
  exact ((ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).2 hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)))

/-- union bound for the `hcBox`-measure over a finite family with a uniform area bound -/
theorem ccx_iUnion_le {ι : Type} [Fintype ι] (f : ι → Set (ℝ × ℝ)) (X : ℝ)
    (h : ∀ i : ι, MeasureTheory.Measure.real
      (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (f i) ≤ X) :
    MeasureTheory.Measure.real
      (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (Set.iUnion f)
      ≤ (Fintype.card ι : ℝ) * X := by
  have h1 : MeasureTheory.Measure.real
      (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (Set.iUnion f)
      ≤ ∑ i : ι, MeasureTheory.Measure.real
        (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (f i) :=
    MeasureTheory.measureReal_iUnion_fintype_le f
  have h2 : (∑ i : ι, MeasureTheory.Measure.real
        (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (f i)) ≤ (∑ _i : ι, X) :=
    Finset.sum_le_sum (fun i _ => h i)
  have h3 : (∑ _i : ι, X) = (Fintype.card ι : ℝ) * X := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact h1.trans (h2.trans_eq h3)

theorem main (Θ δ u : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ)
    (hδs : δ < Real.sin Θ / 64) (hu : 0 ≤ u) :
    MeasureTheory.Measure.real
      (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (coverOf Θ δ u)
      ≤ 1000000 / δ * u ^ 2 := by
  have hs : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hΘπ
  have h64 : (64:ℝ) * δ < Real.sin Θ := by
    have h' : δ * 64 < Real.sin Θ := (lt_div_iff₀ (by norm_num : (0:ℝ) < 64)).1 hδs
    linarith
  have hmf : (mOf Θ δ : ℝ) ≤ 2 * Real.pi * Real.sin Θ / δ := by
    have hnn : 0 ≤ 2 * Real.pi * Real.sin Θ / δ := by positivity
    exact Nat.floor_le hnn
  have hm' : (mOf Θ δ : ℝ) * δ ≤ 2 * Real.pi * Real.sin Θ := (le_div_iff₀ hδ0).1 hmf
  have h2pi : (2:ℝ) * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have hm8 : (mOf Θ δ : ℝ) * δ ≤ 8 * Real.sin Θ :=
    hm'.trans (mul_le_mul_of_nonneg_right h2pi (le_of_lt hs))
  have hcross : ((mOf Θ δ : ℝ) + 2) * 32 * δ ≤ 1000000 * Real.sin Θ := by
    nlinarith [hm8, h64, hs]
  have hconst : ((mOf Θ δ : ℝ) + 2) * (32 / Real.sin Θ) ≤ 1000000 / δ := by
    have heq : ((mOf Θ δ : ℝ) + 2) * (32 / Real.sin Θ) * δ
        = ((mOf Θ δ : ℝ) + 2) * 32 * δ / Real.sin Θ := by ring
    rw [le_div_iff₀ hδ0, heq]
    exact (div_le_iff₀ hs).2 hcross
  have harith : ((mOf Θ δ : ℝ) + 2) * (u * (32 * u / Real.sin Θ))
      ≤ 1000000 / δ * u ^ 2 := by
    have heq : ((mOf Θ δ : ℝ) + 2) * (u * (32 * u / Real.sin Θ))
        = (((mOf Θ δ : ℝ) + 2) * (32 / Real.sin Θ)) * u ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hconst (sq_nonneg u)
  unfold coverOf
  split_ifs with h
  · have hrect : MeasureTheory.Measure.real
        (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox)
        (Set.Icc (Θ - u) Θ ×ˢ Set.Icc 0 (2 * Real.pi)) ≤ u * (2 * Real.pi) :=
      (ccx_rect_le (Θ - u) Θ 0 (2 * Real.pi) (by linarith) (by positivity)).trans_eq
        (by ring)
    have huu : u ≤ u ^ 2 / δ :=
      (le_div_iff₀ hδ0).2 (by nlinarith [mul_nonneg hu (sub_nonneg.mpr h)])
    have h2 : (2:ℝ) * Real.pi ≤ 1000000 := by linarith [Real.pi_lt_four]
    calc MeasureTheory.Measure.real
          (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox)
          (Set.Icc (Θ - u) Θ ×ˢ Set.Icc 0 (2 * Real.pi))
          ≤ u * (2 * Real.pi) := hrect
      _ = (2 * Real.pi) * u := by ring
      _ ≤ (2 * Real.pi) * (u ^ 2 / δ) := mul_le_mul_of_nonneg_left huu (by positivity)
      _ ≤ 1000000 * (u ^ 2 / δ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1000000 / δ * u ^ 2 := by ring
  · have hrect : ∀ j : Fin (mOf Θ δ + 2),
        MeasureTheory.Measure.real
          (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox)
          (Set.Icc (Θ - u) Θ ×ˢ Set.Icc (seamOf Θ δ j.val - 16 * u / Real.sin Θ)
            (seamOf Θ δ j.val + 16 * u / Real.sin Θ))
          ≤ u * (32 * u / Real.sin Θ) := by
      intro j
      have hlo : seamOf Θ δ j.val - 16 * u / Real.sin Θ
          ≤ seamOf Θ δ j.val + 16 * u / Real.sin Θ := by
        have h16 : (0:ℝ) ≤ 16 * u / Real.sin Θ :=
          div_nonneg (mul_nonneg (by norm_num) hu) (le_of_lt hs)
        linarith
      have h0 := ccx_rect_le (Θ - u) Θ (seamOf Θ δ j.val - 16 * u / Real.sin Θ)
        (seamOf Θ δ j.val + 16 * u / Real.sin Θ) (by linarith) hlo
      have heq : (Θ - (Θ - u)) * ((seamOf Θ δ j.val + 16 * u / Real.sin Θ)
          - (seamOf Θ δ j.val - 16 * u / Real.sin Θ))
          = u * (32 * u / Real.sin Θ) := by ring
      exact h0.trans_eq heq
    have h1 := ccx_iUnion_le
      (fun j : Fin (mOf Θ δ + 2) => Set.Icc (Θ - u) Θ ×ˢ
        Set.Icc (seamOf Θ δ j.val - 16 * u / Real.sin Θ)
          (seamOf Θ δ j.val + 16 * u / Real.sin Θ))
      (u * (32 * u / Real.sin Θ)) hrect
    have hcard : (Fintype.card (Fin (mOf Θ δ + 2)) : ℝ) = (mOf Θ δ : ℝ) + 2 := by
      rw [Fintype.card_fin]
      push_cast
      norm_num
    rw [hcard] at h1
    exact le_trans h1 harith


end SphereLib.Internal.Service.lean_service.CAPCELLS_ccx_cover_budget
