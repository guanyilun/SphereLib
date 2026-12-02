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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! Definitions used by the proof of `TotalVariance.Fresnel`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-- The half-line Gaussian split at 1 (from Mathlib's `integral_gaussian_complex_Ioi`). -/
def h2fGaussSplit : Prop :=
  ∀ b : ℂ, 0 < b.re →
    (∫ u in (0:ℝ)..1, Complex.exp (-b * (u:ℂ) ^ 2)) =
      ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) / 2 - ∫ u in Set.Ioi (1:ℝ), Complex.exp (-b * (u:ℂ) ^ 2)

/-- The Gaussian tail beyond 1 is at most `1/‖b‖` (integration by parts). -/
def h2fTailBound : Prop :=
  ∀ b : ℂ, 0 < b.re → ‖∫ u in Set.Ioi (1:ℝ), Complex.exp (-b * (u:ℂ) ^ 2)‖ ≤ 1 / ‖b‖

/-- The finite Gaussian integral is continuous as the damping `ε → 0⁺`. -/
def h2fFiniteLimit : Prop :=
  ∀ T : ℝ, Filter.Tendsto (fun ε : ℝ => ∫ u in (0:ℝ)..1, Complex.exp (-((ε:ℂ) + Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)))

/-- The principal square root `(π/(ε+iT))^{1/2} → √(π/T) e^{-iπ/4}` as `ε → 0⁺`. -/
def h2fRootLimit : Prop :=
  ∀ T : ℝ, 0 < T → Filter.Tendsto (fun ε : ℝ => ((Real.pi : ℂ) / ((ε:ℂ) + Complex.I * (T:ℂ))) ^ (1 / 2 : ℂ))
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds ((Real.sqrt (Real.pi / T) : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))))


end SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs
