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
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs

/-! The proof of `BulkVariance.AdjacentPhase.Primitive`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Primitive

theorem main : SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs.apPrimitive := by
  intro μ t hμ0 hμ1 hsin
  let s : ℝ := Real.sqrt (1 - μ ^ 2)
  have hbase : 0 < 1 - μ ^ 2 := by nlinarith
  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hbase
  have hs2 : s ^ 2 = 1 - μ ^ 2 := by
    dsimp [s]
    exact Real.sq_sqrt (le_of_lt hbase)
  let f : ℝ → ℝ := fun z => 1 / Real.sqrt (1 - (μ / Real.sin z) ^ 2)
  have hcont : ContinuousOn f (Set.uIcc (Real.pi / 2) t) := by
    dsimp [f]
    have hsincont : ContinuousOn Real.sin (Set.uIcc (Real.pi / 2) t) :=
      Real.continuous_sin.continuousOn
    have hratio : ContinuousOn (fun z : ℝ => μ / Real.sin z) (Set.uIcc (Real.pi / 2) t) := by
      apply ContinuousOn.div continuousOn_const hsincont
      intro z hz
      exact ne_of_gt (lt_of_le_of_lt hμ0 (hsin z hz))
    have hrad : ContinuousOn (fun z : ℝ => 1 - (μ / Real.sin z) ^ 2)
        (Set.uIcc (Real.pi / 2) t) := by
      exact continuousOn_const.sub (hratio.pow 2)
    have hsqrt : ContinuousOn (fun z : ℝ => Real.sqrt (1 - (μ / Real.sin z) ^ 2))
        (Set.uIcc (Real.pi / 2) t) := Real.continuous_sqrt.comp_continuousOn hrad
    apply ContinuousOn.div continuousOn_const hsqrt
    intro z hz
    have hμz : μ < Real.sin z := hsin z hz
    have hsinpos : 0 < Real.sin z := lt_of_le_of_lt hμ0 hμz
    have hμsq : μ ^ 2 < Real.sin z ^ 2 := by nlinarith
    have hradpos : 0 < 1 - (μ / Real.sin z) ^ 2 := by
      rw [div_pow, sub_pos]
      exact (div_lt_iff₀ (sq_pos_of_pos hsinpos)).2 (by nlinarith)
    exact ne_of_gt (Real.sqrt_pos.2 hradpos)
  have hint : IntervalIntegrable f MeasureTheory.volume (Real.pi / 2) t :=
    hcont.intervalIntegrable
  have hderiv : ∀ z ∈ Set.uIcc (Real.pi / 2) t,
      HasDerivAt (fun x : ℝ => Real.arccos (Real.cos x / s)) (f z) z := by
    intro z hz
    have hμz : μ < Real.sin z := hsin z hz
    have hsinpos : 0 < Real.sin z := lt_of_le_of_lt hμ0 hμz
    have hμsq : μ ^ 2 < Real.sin z ^ 2 := by nlinarith
    have hDpos : 0 < Real.sin z ^ 2 - μ ^ 2 := by nlinarith
    have hcosD : Real.cos z ^ 2 < s ^ 2 := by
      rw [hs2]
      nlinarith [Real.sin_sq_add_cos_sq z]
    have hargSq : (Real.cos z / s) ^ 2 < 1 := by
      rw [div_pow]
      apply (div_lt_iff₀ (sq_pos_of_pos hspos)).2
      nlinarith
    have hargNeg : Real.cos z / s ≠ -1 := by
      intro heq
      have heqSq := congrArg (fun x : ℝ => x ^ 2) heq
      nlinarith [hargSq]
    have hargPos : Real.cos z / s ≠ 1 := by
      intro heq
      have heqSq := congrArg (fun x : ℝ => x ^ 2) heq
      nlinarith [hargSq]
    have hAeq : 1 - (Real.cos z / s) ^ 2 =
        (Real.sin z ^ 2 - μ ^ 2) / s ^ 2 := by
      rw [div_pow]
      rw [hs2]
      field_simp [ne_of_gt hspos] <;> nlinarith [Real.sin_sq_add_cos_sq z]
    have hBeq : 1 - (μ / Real.sin z) ^ 2 =
        (Real.sin z ^ 2 - μ ^ 2) / Real.sin z ^ 2 := by
      rw [div_pow]
      field_simp [ne_of_gt hsinpos] <;> ring
    have hrootA : Real.sqrt (1 - (Real.cos z / s) ^ 2) =
        Real.sqrt (Real.sin z ^ 2 - μ ^ 2) / s := by
      rw [hAeq, Real.sqrt_div (le_of_lt hDpos), Real.sqrt_sq_eq_abs] <;>
        simp [abs_of_pos hspos]
    have hrootB : Real.sqrt (1 - (μ / Real.sin z) ^ 2) =
        Real.sqrt (Real.sin z ^ 2 - μ ^ 2) / Real.sin z := by
      rw [hBeq, Real.sqrt_div (le_of_lt hDpos), Real.sqrt_sq_eq_abs] <;>
        simp [abs_of_pos hsinpos]
    have hcalc : (-(1 / Real.sqrt (1 - (Real.cos z / s) ^ 2))) *
          (-Real.sin z / s) = f z := by
      dsimp [f]
      rw [hrootA, hrootB]
      field_simp [ne_of_gt hspos, ne_of_gt hsinpos,
        ne_of_gt (Real.sqrt_pos.2 hDpos)] <;> ring
    have hargder : HasDerivAt (fun x : ℝ => Real.cos x / s)
        (-Real.sin z / s) z := by
      convert (Real.hasDerivAt_cos z).div_const s using 1 <;> ring
    have hcomp := (Real.hasDerivAt_arccos hargNeg hargPos).comp z hargder
    rw [← hcalc]
    exact hcomp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmid : Real.arccos (Real.cos (Real.pi / 2) / s) = Real.pi / 2 := by
    simp
  change (∫ z in Real.pi / 2..t, f z) =
    Real.arccos (Real.cos t / s) - Real.pi / 2
  rw [hFTC, hmid]


end SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Primitive
