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
import SphereLib.Slepian.Internal.TotalVariance.Radialize

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.RadializeStep`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.RadializeStep

theorem main : (∀ (x : ℝ) (f g : ℝ → ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → Measurable f → Measurable g →
      (∃ M, ∀ u, |f u| ≤ M ∧ |g u| ≤ M) →
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f y * g (t2Dot x y φ)) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (t2Dot x u φ) * g u) →
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (1 / (8 * Real.pi)) * (∫ x in c..1, ∫ y in (-1 : ℝ)..c,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) =
      ∫ r in (0 : ℝ)..Real.pi, t2Weight c r * p.eval (Real.cos r) ^ 2 :=
  SphereLib.Slepian.Internal.TotalVariance.Radialize.main


end SphereLib.Slepian.Internal.TotalVariance.RadializeStep
