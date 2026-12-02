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
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.Subst
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.GaussSplit
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.TailBound
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.FiniteLimit
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.RootLimit
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.LimitBound
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.Final

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! `TotalVariance.Fresnel`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Fresnel

theorem h2f_subst : ∀ T : ℝ, t2Osc (fun _ => 1) T =
    (Complex.exp (Complex.I * (T:ℂ)) * (2 * ∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im := SphereLib.Slepian.Internal.TotalVariance.Fresnel.Subst.main

theorem h2f_gauss_split : h2fGaussSplit := SphereLib.Slepian.Internal.TotalVariance.Fresnel.GaussSplit.main

theorem h2f_tail_bound : h2fTailBound := SphereLib.Slepian.Internal.TotalVariance.Fresnel.TailBound.main

theorem h2f_finite_limit : h2fFiniteLimit := SphereLib.Slepian.Internal.TotalVariance.Fresnel.FiniteLimit.main

theorem h2f_root_limit : h2fRootLimit := SphereLib.Slepian.Internal.TotalVariance.Fresnel.RootLimit.main

theorem h2f_limit_bound : h2fGaussSplit → h2fTailBound → h2fFiniteLimit → h2fRootLimit →
    ∀ T : ℝ, 1 ≤ T →
      ‖(∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) -
        (Real.sqrt (Real.pi / T) : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2‖ ≤ 1 / T := SphereLib.Slepian.Internal.TotalVariance.Fresnel.LimitBound.main

theorem h2f_final : ∀ T : ℝ, 1 ≤ T → ∀ I0 : ℂ,
    ‖I0 - (Real.sqrt (Real.pi / T) : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2‖ ≤ 1 / T →
      |(Complex.exp (Complex.I * (T:ℂ)) * (2 * I0)).im - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T := SphereLib.Slepian.Internal.TotalVariance.Fresnel.Final.main

theorem main : ∀ T : ℝ, 1 ≤ T →
    |t2Osc (fun _ => 1) T - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T := by
  intro T hT
  rw [h2f_subst T]
  exact h2f_final T hT _ (h2f_limit_bound h2f_gauss_split h2f_tail_bound h2f_finite_limit h2f_root_limit T hT)


end SphereLib.Slepian.Internal.TotalVariance.Fresnel
