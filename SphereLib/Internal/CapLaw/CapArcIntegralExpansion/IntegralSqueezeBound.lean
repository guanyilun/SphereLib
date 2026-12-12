import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs

/-! leaf CAPSQ_cs_squeeze of blueprint CAPSQ -/

namespace SphereLib.Internal.CapLaw.CapArcIntegralExpansion.IntegralSqueezeBound

theorem main : SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs.csSqueeze := by
  intro f c d A B hf hbound hA hAB hBd hfirst hlast
  have hca : c ≤ c + A := by linarith
  have hcb : c ≤ c + B := by linarith
  have hcab : c + A ≤ c + B := by linarith
  have hcad : c + A ≤ d := le_trans hcab hBd
  have hcd : c ≤ d := le_trans hca hcad
  have hfca : IntervalIntegrable f MeasureTheory.volume c (c + A) :=
    hf.mono_set' (by
      intro x hx
      rw [Set.uIoc_of_le hca] at hx
      rw [Set.uIoc_of_le hcd]
      exact ⟨hx.1, le_trans hx.2 hcad⟩)
  have hfab : IntervalIntegrable f MeasureTheory.volume (c + A) (c + B) :=
    hf.mono_set' (by
      intro x hx
      rw [Set.uIoc_of_le hcab] at hx
      rw [Set.uIoc_of_le hcd]
      exact ⟨lt_of_le_of_lt hca hx.1, le_trans hx.2 hBd⟩)
  have hfbd : IntervalIntegrable f MeasureTheory.volume (c + B) d :=
    hf.mono_set' (by
      intro x hx
      rw [Set.uIoc_of_le hBd] at hx
      rw [Set.uIoc_of_le hcd]
      exact ⟨lt_of_le_of_lt hcb hx.1, hx.2⟩)
  have hfirstInt : (∫ x in c..(c + A), f x) = A := by
    have hEq : (Set.Ioo c (c + A)).EqOn f (fun _ => (1 : ℝ)) := by
      intro x hx
      exact hfirst x ⟨le_of_lt hx.1, hx.2⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) hca hEq]
    simp
  have hlastInt : (∫ x in (c + B)..d, f x) = 0 := by
    have hEq : (Set.Ioo (c + B) d).EqOn f (fun _ => (0 : ℝ)) := by
      intro x hx
      exact hlast x ⟨hx.1, hx.2.le⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) hBd hEq]
    simp
  have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume (c + A) (c + B) := by
    simp
  have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (c + A) (c + B) := by
    simp
  have hmidLower : 0 ≤ (∫ x in (c + A)..(c + B), f x) := by
    have hh := intervalIntegral.integral_mono_on hcab hzero hfab (by
      intro x hx
      exact (hbound x).1)
    simpa using hh
  have hmidUpper : (∫ x in (c + A)..(c + B), f x) ≤ B - A := by
    have hh := intervalIntegral.integral_mono_on hcab hfab hone (by
      intro x hx
      exact (hbound x).2)
    calc
      (∫ x in (c + A)..(c + B), f x) ≤ ∫ x in (c + A)..(c + B), (1 : ℝ) := hh
      _ = B - A := by simp
  have hfcg : IntervalIntegrable f MeasureTheory.volume c (c + B) := hfca.trans hfab
  have hsplit : (∫ x in c..d, f x) =
      (∫ x in c..(c + A), f x) + (∫ x in (c + A)..(c + B), f x) +
        (∫ x in (c + B)..d, f x) := by
    calc
      (∫ x in c..d, f x) = (∫ x in c..(c + B), f x) + (∫ x in (c + B)..d, f x) :=
        (intervalIntegral.integral_add_adjacent_intervals hfcg hfbd).symm
      _ = (∫ x in c..(c + A), f x) + (∫ x in (c + A)..(c + B), f x) +
          (∫ x in (c + B)..d, f x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals hfca hfab]
  rw [hsplit, hfirstInt, hlastInt]
  constructor <;> linarith [hmidLower, hmidUpper]


end SphereLib.Internal.CapLaw.CapArcIntegralExpansion.IntegralSqueezeBound
