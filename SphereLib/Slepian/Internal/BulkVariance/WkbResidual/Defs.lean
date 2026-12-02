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

/-! Definitions used by the proof of `BulkVariance.WkbResidual`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs

/-- The WKB amplitude `A = c / √q`. -/
noncomputable def wrA (c : ℝ) (q : ℝ → ℝ) (z : ℝ) : ℝ := c / Real.sqrt (q z)

/-- The WKB model `v = A cos φ`. -/
noncomputable def wrV (c : ℝ) (q φ : ℝ → ℝ) (z : ℝ) : ℝ := wrA c q z * Real.cos (φ z)

/-- The phase has derivative `k q` wherever `q` is continuous along the path from the equator. -/
def wrPhase : Prop :=
  ∀ (l m : ℕ) (t : ℝ), (∀ z ∈ Set.uIcc (Real.pi / 2) t, ContinuousAt (t3q l m) z) →
    HasDerivAt (t3phase l m) (t3k l * t3q l m t) t

/-- For `φ' = k q` near `t`, the model satisfies `v'' + k² q² v = A'' cos φ`: the order-`k` terms cancel since
`2 A' q + A q' = 0`. -/
def wrIdentity : Prop :=
  ∀ (c k : ℝ) (q φ : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → 0 < q t →
    (∀ᶠ z in nhds t, HasDerivAt φ (k * q z) z) →
      ContDiffAt ℝ 2 (wrV c q φ) t ∧
      deriv (wrV c q φ) t = deriv (wrA c q) t * Real.cos (φ t) - wrA c q t * (k * q t) * Real.sin (φ t) ∧
      deriv (deriv (wrV c q φ)) t + k ^ 2 * q t ^ 2 * wrV c q φ t = deriv (deriv (wrA c q)) t * Real.cos (φ t)

/-- The amplitude and its first two derivatives are bounded in terms of bounds on `q, q', q''`. -/
def wrAmp : Prop :=
  ∀ c B : ℝ, 0 < B → ∃ C > 0, ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → 1 / B ≤ q t → q t ≤ B →
    |deriv q t| ≤ B → |deriv (deriv q) t| ≤ B →
      |wrA c q t| ≤ C ∧ |deriv (wrA c q) t| ≤ C ∧ |deriv (deriv (wrA c q)) t| ≤ C


end SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs
