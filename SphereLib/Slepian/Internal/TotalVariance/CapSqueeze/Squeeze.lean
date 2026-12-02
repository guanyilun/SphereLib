import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! The proof of `TotalVariance.CapSqueeze.Squeeze`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Squeeze

theorem main : SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csSqueeze := by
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


end SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Squeeze
