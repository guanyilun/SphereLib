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

/-! Definitions used by the proof of `TotalVariance.Radialize`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-- `|x y + ρ(x) ρ(y) cos φ| ≤ 1` on the square: the dot product of two unit vectors. -/
def radzDotBound : Prop :=
  ∀ x y φ : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 → |t2Dot x y φ| ≤ 1

/-- An integral up to `c` is the integral over `[-1, 1]` against the cut indicator `y < c`. -/
def radzCutRestrict : Prop :=
  ∀ (c : ℝ) (h : ℝ → ℝ), c ∈ Set.Icc (-1 : ℝ) 1 → IntervalIntegrable h MeasureTheory.volume (-1) 1 →
    (∫ y in (-1 : ℝ)..c, h y) = ∫ y in (-1 : ℝ)..1, t2Cut c y * h y

/-- A parametric interval integral of a jointly measurable function is measurable in the parameter. -/
def radzParamMeasurable : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (G : α → ℝ → ℝ) (a b : ℝ),
    Measurable (Function.uncurry G) → Measurable (fun z => ∫ t in a..b, G z t)

/-- Fubini for iterated interval integrals of a jointly measurable function bounded on the box. -/
def radzBoxSwap : Prop :=
  ∀ (F : ℝ → ℝ → ℝ) (a b c d M : ℝ), a ≤ b → c ≤ d → Measurable (Function.uncurry F) →
    (∀ x ∈ Set.Icc a b, ∀ u ∈ Set.Icc c d, |F x u| ≤ M) →
    (∫ x in a..b, ∫ u in c..d, F x u) = ∫ u in c..d, ∫ x in a..b, F x u

/-- The substitution `u = cos r` for a measurable function bounded on `[-1, 1]` (no continuity). -/
def radzCosSubst : Prop :=
  ∀ (F : ℝ → ℝ) (M : ℝ), Measurable F → (∀ u ∈ Set.Icc (-1 : ℝ) 1, |F u| ≤ M) →
    (∫ u in (-1 : ℝ)..1, F u) = ∫ r in (0 : ℝ)..Real.pi, F (Real.cos r) * Real.sin r

/-- The slice swap of blueprint `TotalVariance` (its leaf `t2_slice_swap`), as a hypothesis. -/
def radzSliceSwap : Prop :=
  ∀ (x : ℝ) (f g : ℝ → ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → Measurable f → Measurable g →
    (∃ M, ∀ u, |f u| ≤ M ∧ |g u| ≤ M) →
    (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f y * g (t2Dot x y φ)) =
      ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (t2Dot x u φ) * g u


end SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs
