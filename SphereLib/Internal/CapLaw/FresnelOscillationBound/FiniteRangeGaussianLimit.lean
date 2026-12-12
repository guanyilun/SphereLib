import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.FresnelOscillationBound.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.FresnelOscillationBound.Defs

/-! leaf H2F_h2f_finite_limit of blueprint H2F -/

namespace SphereLib.Internal.CapLaw.FresnelOscillationBound.FiniteRangeGaussianLimit

theorem main : h2fFiniteLimit := by
  intro T
  have hcont : Continuous (fun ε : ℝ => ∫ u in (0:ℝ)..1,
      Complex.exp (-((ε:ℂ) + Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hzero := (hcont.continuousAt (x := (0:ℝ))).tendsto
  have hwithin := hzero.mono_left
    (nhdsWithin_le_nhds : nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0)
  have hval : (∫ u in (0:ℝ)..1,
      Complex.exp (-((0:ℂ) + Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) =
      ∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2) := by
    congr 1
    funext u
    congr 1
    ring
  rw [← hval]
  exact hwithin


end SphereLib.Internal.CapLaw.FresnelOscillationBound.FiniteRangeGaussianLimit
