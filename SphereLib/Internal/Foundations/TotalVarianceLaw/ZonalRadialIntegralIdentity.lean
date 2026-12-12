import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.ZonalRadialization
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs

/-! leaf T2_t2_radialize of blueprint T2 -/

namespace SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalRadialIntegralIdentity

theorem main : (∀ (x : ℝ) (f g : ℝ → ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → Measurable f → Measurable g →
      (∃ M, ∀ u, |f u| ≤ M ∧ |g u| ≤ M) →
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f y * g (t2Dot x y φ)) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (t2Dot x u φ) * g u) →
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (1 / (8 * Real.pi)) * (∫ x in c..1, ∫ y in (-1 : ℝ)..c,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) =
      ∫ r in (0 : ℝ)..Real.pi, t2Weight c r * p.eval (Real.cos r) ^ 2 :=
  SphereLib.Internal.CapLaw.ZonalRadialization.main


end SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalRadialIntegralIdentity
