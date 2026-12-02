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
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! The proof of `TotalVariance.Fresnel.GaussSplit`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Fresnel.GaussSplit

theorem main : h2fGaussSplit := by
  intro b hb
  let f : ℝ → ℂ := fun x => Complex.exp (-b * (x : ℂ) ^ 2)
  have h0 : MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    exact (integrable_cexp_neg_mul_sq hb).integrableOn
  have h1 : MeasureTheory.IntegrableOn f (Set.Ioi (1 : ℝ)) :=
    h0.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hsplit := intervalIntegral.integral_interval_add_Ioi (μ := MeasureTheory.volume)
    (f := f) h0 h1
  have hgauss := integral_gaussian_complex_Ioi hb
  change (∫ u in (0 : ℝ)..1, f u) =
    ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) / 2 - ∫ u in Set.Ioi (1 : ℝ), f u
  rw [hgauss] at hsplit
  linear_combination hsplit


end SphereLib.Slepian.Internal.TotalVariance.Fresnel.GaussSplit
