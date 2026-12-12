import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs

/-! definitions of blueprint H3KS -/

namespace SphereLib.Internal.CapLaw.WkbShellBound.Defs

/-- `cos t - cos s` is comparable to `s - t` across the cap edge, with a second-order Taylor error. -/
def ksDenominator : Prop :=
  ∀ Θ d : ℝ, 0 < Θ - d → Θ + d < Real.pi → ∃ c > 0, ∀ t ∈ Set.Icc (Θ - d) Θ, ∀ s ∈ Set.Icc Θ (Θ + d),
    c * (s - t) ≤ Real.cos t - Real.cos s ∧ |Real.cos t - Real.cos s - Real.sin t * (s - t)| ≤ (s - t) ^ 2

/-- Replacing each `u` by its model `v` in the Christoffel–Darboux numerator costs `O(1/k)`. -/
def ksWkbNumerator : Prop :=
  ∀ (B k a p q r s P Q R S : ℝ), 0 < B → 1 / 2 ≤ k → |a| ≤ 1 → |p| ≤ B → |q| ≤ B → |r| ≤ B → |s| ≤ B →
    |p - P| ≤ B / k → |q - Q| ≤ B / k → |r - R| ≤ B / k → |s - S| ≤ B / k →
      |a * (p * q - r * s) - a * (P * Q - R * S)| ≤ 12 * B ^ 2 / k

/-- The model at degree `L + 1` is the degree-`L` amplitude with the phase advanced by the gap, up to `O(1/k)`. -/
def ksAdjacent : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C > 0, ∀ (k q1 q0 φ1 φ0 γ : ℝ), 1 / 2 ≤ k → 1 / B ≤ q0 → 1 / B ≤ q1 →
    |q1 - q0| ≤ B / k → |φ1 - φ0 - γ| ≤ B / k →
      |Real.sqrt (2 / Real.pi) / Real.sqrt q1 * Real.cos φ1 -
        Real.sqrt (2 / Real.pi) / Real.sqrt q0 * Real.cos (φ0 + γ)| ≤ C / k

/-- The product-to-sum step, with a gap that may differ at the two points. -/
def ksTrig : Prop :=
  ∀ x y γ γ' : ℝ, |Real.cos (x + γ) * Real.cos y - Real.cos x * Real.cos (y + γ') -
    Real.sin γ * Real.sin (y - x)| ≤ |γ - γ'|

/-- The phase gap is Lipschitz on the collar, uniformly in the bulk. -/
def ksGapLipschitz : Prop :=
  ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 → t3good Θ δ d → ∃ C > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
    ∀ t ∈ t3J Θ d, ∀ s ∈ t3J Θ d, |t3gap L m s - t3gap L m t| ≤ C * |s - t|

/-- `√(1 - μ²) sin γ = q sin t`, with `μ = m/k`. -/
def ksSinGap : Prop :=
  ∀ (L m : ℕ) (t : ℝ), 0 < Real.sin t → (m : ℝ) / t3k L < Real.sin t →
    Real.sqrt (1 - ((m : ℝ) / t3k L) ^ 2) * Real.sin (t3gap L m t) = t3q L m t * Real.sin t

/-- The Christoffel–Darboux numerator is `(sin t/π) √(q(t)/q(s)) sin(φ(s) - φ(t))` up to `O(1/k + (s - t))`. -/
def ksNumBound : Prop :=
  ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 → t3good Θ δ d →
    (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3wkb Θ δ d B) → (∃ B > 0, t3gapBulk Θ δ d B) →
    ∃ C > 0, ∀ L m : ℕ, t3bulk Θ δ L m → ∀ t ∈ Set.Icc (Θ - d) Θ, ∀ s ∈ Set.Icc Θ (Θ + d),
      |t3a L m * (t3u (L + 1) m t * t3u L m s - t3u L m t * t3u (L + 1) m s) -
        Real.sin t / Real.pi * Real.sqrt (t3q L m t / t3q L m s) *
          Real.sin (t3phase L m s - t3phase L m t)| ≤ C * (1 / t3k L + (s - t))

/-- The two `1/(s - t)` profiles agree to `O(1)` for a Lipschitz `q`. -/
def ksModelCompare : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C > 0, ∀ (q : ℝ → ℝ) (t s : ℝ), t < s → s - t ≤ B →
    (∀ z ∈ Set.Icc t s, 1 / B ≤ q z ∧ q z ≤ B) →
    (∀ z ∈ Set.Icc t s, ∀ w ∈ Set.Icc t s, |q z - q w| ≤ B * |z - w|) →
      |Real.sqrt (q t / q s) / (s - t) - Real.sqrt (q t * q s) / ∫ z in t..s, q z| ≤ C


end SphereLib.Internal.CapLaw.WkbShellBound.Defs
