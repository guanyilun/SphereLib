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

/-! Definitions used by the proof of `TotalVariance.ProjectOde`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-- The zonal polynomial `(y, φ) ↦ P_l(x y + ρ(x) ρ(y) cos φ)` is `C²` on `(-1, 1) × ℝ`. -/
def poSmooth : Prop :=
  ∀ (l : ℕ) (x : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ => (t2P l).eval (t2Dot x z.1 z.2)) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ)

/-- Differentiation under an interval integral, twice, for a function `C²` on `U × ℝ` with `U` open. -/
def poDerivUnder : Prop :=
  ∀ (G : ℝ × ℝ → ℝ) (U : Set ℝ) (a b : ℝ), IsOpen U → ContDiffOn ℝ 2 G (U ×ˢ Set.univ) → ∀ y ∈ U,
    deriv (fun y => ∫ φ in a..b, G (y, φ)) y = (∫ φ in a..b, deriv (fun y => G (y, φ)) y) ∧
    deriv (deriv (fun y => ∫ φ in a..b, G (y, φ))) y =
      ∫ φ in a..b, deriv (deriv (fun y => G (y, φ))) y

/-- Two integrations by parts against `cos (m φ)` over a period. -/
def poPhiIbp : Prop :=
  ∀ (g : ℝ → ℝ) (m : ℕ), ContDiff ℝ 2 g → (∀ φ, g (φ + 2 * Real.pi) = g φ) →
    (∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (deriv g) φ * Real.cos ((m : ℝ) * φ)) =
      -((m : ℝ) ^ 2) * ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ * Real.cos ((m : ℝ) * φ)

/-- The derivative of `ρ^m` on `(-1, 1)`. -/
def poRhoPow : Prop :=
  ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (-1 : ℝ) 1 →
    HasDerivAt (fun y => t2Rho y ^ m) (-(m : ℝ) * y * t2Rho y ^ m / (1 - y ^ 2)) y

/-- A real polynomial vanishing on `(-1, 1)` is zero. -/
def poPolyZero : Prop :=
  ∀ p : Polynomial ℝ, (∀ y ∈ Set.Ioo (-1 : ℝ) 1, p.eval y = 0) → p = 0


end SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs
