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

/-! Definitions used by the proof of `BulkVariance.WkbEnergy`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs

/-- In the bulk, the collar lies where the angular equation holds, and `m ≤ l`. -/
def weDomain : Prop :=
  ∀ (Θ δ d : ℝ) (L m l : ℕ), 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 → t3good Θ δ d → t3bulk Θ δ L m →
    (l = L ∨ l = L + 1) →
      m ≤ l ∧ t3J Θ d ⊆ {t | 0 < t ∧ t < Real.pi ∧ (m : ℝ) < t3k l * Real.sin t}

/-- The energy `E = w² + (w'/(k q))²` of a near-solution: its order-`k` terms cancel, `|E'| ≤ C (E + 1/k²)`. -/
def weEnergyDeriv : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C > 0, ∀ (k : ℝ) (q r w : ℝ → ℝ) (t : ℝ), 1 / 2 ≤ k → ContDiffAt ℝ 2 w t →
    ContDiffAt ℝ 1 q t → 1 / B ≤ q t → q t ≤ B → |deriv q t| ≤ B → |r t| ≤ B →
    |deriv (deriv w) t + (k ^ 2 * q t ^ 2 + r t) * w t| ≤ B →
      |deriv (fun s => w s ^ 2 + (deriv w s / (k * q s)) ^ 2) t| ≤
        C * (w t ^ 2 + (deriv w t / (k * q t)) ^ 2 + 1 / k ^ 2)

/-- Grönwall on both sides of `t₀`: `|E'| ≤ C (E + ε)` gives `E t ≤ (E t₀ + ε) exp (C |t - t₀|)`. -/
def weGronwall : Prop :=
  ∀ (E : ℝ → ℝ) (a b t₀ C ε : ℝ), a ≤ t₀ → t₀ ≤ b → 0 ≤ C → 0 ≤ ε → (∀ t ∈ Set.Icc a b, 0 ≤ E t) →
    (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ E t ∧ |deriv E t| ≤ C * (E t + ε)) →
      ∀ t ∈ Set.Icc a b, E t ≤ (E t₀ + ε) * Real.exp (C * |t - t₀|)

/-- The initial energy from the equator data. -/
def weInitial : Prop :=
  ∀ (B k qv w0 w1 : ℝ), 0 < B → 1 / 2 ≤ k → 1 / B ≤ qv → |w0| + |w1| / k ≤ B / k →
    w0 ^ 2 + (w1 / (k * qv)) ^ 2 ≤ (2 * B ^ 2 + 2 * B ^ 4) / k ^ 2


end SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs
