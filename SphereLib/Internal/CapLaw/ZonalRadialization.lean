import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.ZonalRadialization.Defs
import SphereLib.Internal.CapLaw.ZonalRadialization.ZonalDotProductBound
import SphereLib.Internal.CapLaw.ZonalRadialization.CutoffRestrictionIdentity
import SphereLib.Internal.CapLaw.ZonalRadialization.ParameterMeasurability
import SphereLib.Internal.CapLaw.ZonalRadialization.BoxIntegralInterchange
import SphereLib.Internal.CapLaw.ZonalRadialization.CosineCoordinateSubstitution
import SphereLib.Internal.CapLaw.ZonalRadialization.SphericalSliceIntegration
import SphereLib.Internal.CapLaw.ZonalRadialization.ZonalIntegralRegrouping
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.ZonalRadialization.Defs

/-! node RADZ assembled -/

namespace SphereLib.Internal.CapLaw.ZonalRadialization

theorem radz_dot_bound : radzDotBound := SphereLib.Internal.CapLaw.ZonalRadialization.ZonalDotProductBound.main

theorem radz_cut_restrict : radzCutRestrict := SphereLib.Internal.CapLaw.ZonalRadialization.CutoffRestrictionIdentity.main

theorem radz_param_measurable : radzParamMeasurable := SphereLib.Internal.CapLaw.ZonalRadialization.ParameterMeasurability.main

theorem radz_box_swap : radzBoxSwap := SphereLib.Internal.CapLaw.ZonalRadialization.BoxIntegralInterchange.main

theorem radz_cos_subst : radzCosSubst := SphereLib.Internal.CapLaw.ZonalRadialization.CosineCoordinateSubstitution.main

theorem radz_slices : radzSliceSwap → radzDotBound → radzCutRestrict →
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (∫ x in c..1, ∫ y in (-1 : ℝ)..c, ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) =
        ∫ x in c..1, ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c (t2Dot x u φ) * p.eval u ^ 2 := SphereLib.Internal.CapLaw.ZonalRadialization.SphericalSliceIntegration.main

theorem radz_regroup : radzParamMeasurable → radzBoxSwap → radzCosSubst →
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (∫ x in c..1, ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c (t2Dot x u φ) * p.eval u ^ 2) =
        ∫ r in (0 : ℝ)..Real.pi, t2Area c r * Real.sin r * p.eval (Real.cos r) ^ 2 := SphereLib.Internal.CapLaw.ZonalRadialization.ZonalIntegralRegrouping.main

theorem main :
    (∀ (x : ℝ) (f g : ℝ → ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → Measurable f → Measurable g →
      (∃ M, ∀ u, |f u| ≤ M ∧ |g u| ≤ M) →
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f y * g (t2Dot x y φ)) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (t2Dot x u φ) * g u) →
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (1 / (8 * Real.pi)) * (∫ x in c..1, ∫ y in (-1 : ℝ)..c,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) =
      ∫ r in (0 : ℝ)..Real.pi, t2Weight c r * p.eval (Real.cos r) ^ 2 := by
  intro hswap c p hc
  rw [radz_slices hswap radz_dot_bound radz_cut_restrict c p hc,
    radz_regroup radz_param_measurable radz_box_swap radz_cos_subst c p hc,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext r
  unfold t2Weight
  ring


end SphereLib.Internal.CapLaw.ZonalRadialization
