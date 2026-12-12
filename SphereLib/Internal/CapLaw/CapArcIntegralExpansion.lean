import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.DotProductCosineIdentity
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.RadialProfileLipschitzBound
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.FarRegionQuadraticBound
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.FirstOrderCutExpansion
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.IntegralSqueezeBound
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.CutIntegralIntegrability
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.SmallRotationIntegralExpansion
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs

/-! node CAPSQ assembled -/

namespace SphereLib.Internal.CapLaw.CapArcIntegralExpansion

theorem cs_dot_cos : csDotCos := SphereLib.Internal.CapLaw.CapArcIntegralExpansion.DotProductCosineIdentity.main

theorem cs_rho_lipschitz : csRhoLip := SphereLib.Internal.CapLaw.CapArcIntegralExpansion.RadialProfileLipschitzBound.main

theorem cs_far : csDotCos → csFar := SphereLib.Internal.CapLaw.CapArcIntegralExpansion.FarRegionQuadraticBound.main

theorem cs_linearize : csRhoLip → csDotCos → csLinear := SphereLib.Internal.CapLaw.CapArcIntegralExpansion.FirstOrderCutExpansion.main

theorem cs_squeeze : csSqueeze := SphereLib.Internal.CapLaw.CapArcIntegralExpansion.IntegralSqueezeBound.main

theorem cs_cut_integrable : csCutIntegrable := SphereLib.Internal.CapLaw.CapArcIntegralExpansion.CutIntegralIntegrability.main

theorem cs_assemble : csLinear → csFar → csSqueeze → csCutIntegrable →
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 := SphereLib.Internal.CapLaw.CapArcIntegralExpansion.SmallRotationIntegralExpansion.main

theorem main :
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 :=
  cs_assemble (cs_linearize cs_rho_lipschitz cs_dot_cos) (cs_far cs_dot_cos) cs_squeeze cs_cut_integrable


end SphereLib.Internal.CapLaw.CapArcIntegralExpansion
