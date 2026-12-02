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
import SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! The proof of `TotalVariance.Radialize.CutRestrict`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Radialize.CutRestrict

theorem cut_eq (c y : ℝ) : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y = if y < c then (1 : ℝ) else 0 := rfl

theorem main : SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs.radzCutRestrict := by
  show ∀ (c : ℝ) (h : ℝ → ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
    IntervalIntegrable h MeasureTheory.volume (-1) 1 →
    (∫ y in (-1 : ℝ)..c, h y) =
      ∫ y in (-1 : ℝ)..1, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y
  intro c h hc hi
  have hneg : (-1 : ℝ) ≤ c := (Set.mem_Icc.mp hc).1
  have hle : c ≤ (1 : ℝ) := (Set.mem_Icc.mp hc).2
  have hcu : c ∈ Set.uIcc (-1 : ℝ) 1 := Set.mem_uIcc_of_le hneg hle
  have hhs : IntervalIntegrable h MeasureTheory.volume (-1) c ∧
      IntervalIntegrable h MeasureTheory.volume c 1 :=
    (IntervalIntegrable.trans_iff hcu).mp hi
  have hF1 : Set.EqOn (fun y => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y) h
      (Set.Ioo (-1 : ℝ) c) := by
    intro y hy
    show SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y = h y
    rw [cut_eq c y, if_pos hy.2, one_mul]
  have hF2 : Set.EqOn (fun y => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y)
      (fun _ => (0 : ℝ)) (Set.uIoc c 1) := by
    intro y hy
    show SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y = (0 : ℝ)
    have hgt : c < y := lt_of_le_of_lt (le_min le_rfl hle) hy.1
    rw [cut_eq c y, if_neg (not_lt.mpr hgt.le), zero_mul]
  have hF3 : Set.EqOn (fun y => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y)
      (fun _ => (0 : ℝ)) (Set.uIcc c 1) := by
    intro y hy
    show SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y = (0 : ℝ)
    have hgc : c ≤ y := le_trans (le_min le_rfl hle) hy.1
    rw [cut_eq c y, if_neg (not_lt.mpr hgc), zero_mul]
  have hFc : IntervalIntegrable (fun y => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y)
      MeasureTheory.volume (-1) c := by
    refine (intervalIntegrable_congr_uIoo ?_).mpr hhs.1
    intro y hy
    show SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y = h y
    rw [cut_eq c y, if_pos (lt_of_lt_of_le hy.2 (max_le hneg le_rfl)), one_mul]
  have hFd : IntervalIntegrable (fun y => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y)
      MeasureTheory.volume c 1 := by
    refine (intervalIntegrable_congr ?_).mpr IntervalIntegrable.zero
    intro y hy
    show SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y = (0 : ℝ)
    have hgt : c < y := lt_of_le_of_lt (le_min le_rfl hle) hy.1
    rw [cut_eq c y, if_neg (not_lt.mpr hgt.le), zero_mul]
  have hI1 : (∫ y in (-1 : ℝ)..c, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y) =
      ∫ y in (-1 : ℝ)..c, h y :=
    intervalIntegral.integral_congr_Ioo_of_le hneg hF1
  have hI2 : (∫ y in (c : ℝ)..1, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y) = 0 :=
    (intervalIntegral.integral_congr hF3).trans intervalIntegral.integral_zero
  calc ∫ y in (-1 : ℝ)..c, h y
      = (∫ y in (-1 : ℝ)..c, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y) + 0 := by
        rw [← hI1, add_zero]
    _ = (∫ y in (-1 : ℝ)..c, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y) +
          ∫ y in (c : ℝ)..1, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y := by
        rw [hI2]
    _ = ∫ y in (-1 : ℝ)..1, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y * h y :=
        intervalIntegral.integral_add_adjacent_intervals hFc hFd


end SphereLib.Slepian.Internal.TotalVariance.Radialize.CutRestrict
