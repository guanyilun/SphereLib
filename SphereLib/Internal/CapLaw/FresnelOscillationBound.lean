import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.FresnelOscillationBound.Defs
import SphereLib.Internal.CapLaw.FresnelOscillationBound.FresnelIntegralSubstitution
import SphereLib.Internal.CapLaw.FresnelOscillationBound.GaussianTailDecomposition
import SphereLib.Internal.CapLaw.FresnelOscillationBound.OscillatoryTailBound
import SphereLib.Internal.CapLaw.FresnelOscillationBound.FiniteRangeGaussianLimit
import SphereLib.Internal.CapLaw.FresnelOscillationBound.GaussianRootIntegral
import SphereLib.Internal.CapLaw.FresnelOscillationBound.OscillatoryIntegralLimitBound
import SphereLib.Internal.CapLaw.FresnelOscillationBound.FresnelSineApproximation
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.FresnelOscillationBound.Defs

/-! node H2F assembled -/

namespace SphereLib.Internal.CapLaw.FresnelOscillationBound

theorem h2f_subst : ∀ T : ℝ, t2Osc (fun _ => 1) T =
    (Complex.exp (Complex.I * (T:ℂ)) * (2 * ∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im := SphereLib.Internal.CapLaw.FresnelOscillationBound.FresnelIntegralSubstitution.main

theorem h2f_gauss_split : h2fGaussSplit := SphereLib.Internal.CapLaw.FresnelOscillationBound.GaussianTailDecomposition.main

theorem h2f_tail_bound : h2fTailBound := SphereLib.Internal.CapLaw.FresnelOscillationBound.OscillatoryTailBound.main

theorem h2f_finite_limit : h2fFiniteLimit := SphereLib.Internal.CapLaw.FresnelOscillationBound.FiniteRangeGaussianLimit.main

theorem h2f_root_limit : h2fRootLimit := SphereLib.Internal.CapLaw.FresnelOscillationBound.GaussianRootIntegral.main

theorem h2f_limit_bound : h2fGaussSplit → h2fTailBound → h2fFiniteLimit → h2fRootLimit →
    ∀ T : ℝ, 1 ≤ T →
      ‖(∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) -
        (Real.sqrt (Real.pi / T) : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2‖ ≤ 1 / T := SphereLib.Internal.CapLaw.FresnelOscillationBound.OscillatoryIntegralLimitBound.main

theorem h2f_final : ∀ T : ℝ, 1 ≤ T → ∀ I0 : ℂ,
    ‖I0 - (Real.sqrt (Real.pi / T) : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2‖ ≤ 1 / T →
      |(Complex.exp (Complex.I * (T:ℂ)) * (2 * I0)).im - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T := SphereLib.Internal.CapLaw.FresnelOscillationBound.FresnelSineApproximation.main

theorem main : ∀ T : ℝ, 1 ≤ T →
    |t2Osc (fun _ => 1) T - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T := by
  intro T hT
  rw [h2f_subst T]
  exact h2f_final T hT _ (h2f_limit_bound h2f_gauss_split h2f_tail_bound h2f_finite_limit h2f_root_limit T hT)


end SphereLib.Internal.CapLaw.FresnelOscillationBound
