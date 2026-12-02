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

/-! Definitions used by the proof of `TotalVariance.CapSqueeze`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-- The moved height with `y = cos r`: `ρ(cos r) = sin r` on `[0, π]`. -/
def csDotCos : Prop :=
  ∀ x r φ : ℝ, 0 ≤ r → r ≤ Real.pi →
    t2Dot x (Real.cos r) φ = x * Real.cos r + t2Rho x * Real.sin r * Real.cos φ

/-- `ρ = √(1 - x²)` is Lipschitz on any closed interval inside `(-1, 1)`. -/
def csRhoLip : Prop :=
  ∀ c d : ℝ, -1 < c → d < 1 → ∃ L : ℝ, 0 ≤ L ∧
    ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |t2Rho x - t2Rho y| ≤ L * |x - y|

/-- A point at least `2r` inside the cap stays in the cap after a move by `r ≤ 1/2`. -/
def csFar : Prop :=
  ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ φ : ℝ,
    ∀ x ∈ Set.Icc (c + 2 * r) 1, c ≤ t2Dot x (Real.cos r) φ

/-- Near the edge the moved height is linear in `x - c` and `r` up to `O(r²)`. -/
def csLinear : Prop :=
  ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ K > (0 : ℝ),
    ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ, ∀ x ∈ Set.Icc c (c + 2 * r),
      |t2Dot x (Real.cos r) φ - c - ((x - c) + t2Rho c * r * Real.cos φ)| ≤ K * r ^ 2

/-- A `[0,1]`-valued function that is 1 on `[c, c+A)` and 0 on `(c+B, d]` has integral between `A` and `B`. -/
def csSqueeze : Prop :=
  ∀ (f : ℝ → ℝ) (c d A B : ℝ), IntervalIntegrable f MeasureTheory.volume c d →
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → 0 ≤ A → A ≤ B → c + B ≤ d →
    (∀ x ∈ Set.Ico c (c + A), f x = 1) → (∀ x ∈ Set.Ioc (c + B) d, f x = 0) →
    A ≤ (∫ x in c..d, f x) ∧ (∫ x in c..d, f x) ≤ B

/-- The cut of the moved height is interval integrable in `x`. -/
def csCutIntegrable : Prop :=
  ∀ c y φ a b : ℝ, IntervalIntegrable (fun x => t2Cut c (t2Dot x y φ)) MeasureTheory.volume a b


end SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs
