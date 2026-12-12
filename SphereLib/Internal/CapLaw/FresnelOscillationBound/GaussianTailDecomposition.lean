import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.FresnelOscillationBound.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.FresnelOscillationBound.Defs

/-! leaf H2F_h2f_gauss_split of blueprint H2F -/

namespace SphereLib.Internal.CapLaw.FresnelOscillationBound.GaussianTailDecomposition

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


end SphereLib.Internal.CapLaw.FresnelOscillationBound.GaussianTailDecomposition
