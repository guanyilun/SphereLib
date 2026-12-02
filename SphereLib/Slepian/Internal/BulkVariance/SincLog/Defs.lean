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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! Definitions used by the proof of `BulkVariance.SincLog`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs

/-- Rectangle integrals of a squared continuous kernel are monotone in the sides. -/
def slSandwich : Prop :=
  ∀ (K : ℝ → ℝ → ℝ) (a₀ a₁ a b : ℝ), 0 ≤ a₀ → a₀ ≤ a → a ≤ a₁ → a₀ ≤ b → b ≤ a₁ → Continuous (Function.uncurry K) →
    t3mass K 0 a₀ 0 a₀ ≤ t3mass K 0 a 0 b ∧ t3mass K 0 a 0 b ≤ t3mass K 0 a₁ 0 a₁

/-- The square formula applied to the sinc kernel, after the substitution `z = k r`. -/
def slSquareApply : Prop :=
  ∀ k A : ℝ, 0 < k → 0 < A → ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 / Real.pi ^ 2 ∧
    t3mass (t3sinc k) 0 A 0 A = (1 / Real.pi ^ 2) * (∫ z in (0 : ℝ)..k * A, Real.sin z ^ 2 / z) + R

/-- `∫₀^X sin² z / z dz = ½ log X + O(1)` for `X ≥ 1`. -/
def slSin2Log : Prop :=
  ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → |(∫ z in (0 : ℝ)..X, Real.sin z ^ 2 / z) - Real.log X / 2| ≤ C

/-- `log (k A) - log L` is bounded for `A` in a compact interval of `(0, ∞)`. -/
def slLogShift : Prop :=
  ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ → ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ A ∈ Set.Icc a₀ a₁,
    |Real.log (t3k L * A) - Real.log (L : ℝ)| ≤ C


end SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs
