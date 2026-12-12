import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs

/-! leaf T2_t2_cap_squeeze of blueprint T2 -/

namespace SphereLib.Internal.Foundations.TotalVarianceLaw.SmallCapBoundaryExpansion

theorem main : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 :=
  SphereLib.Internal.CapLaw.CapArcIntegralExpansion.main


end SphereLib.Internal.Foundations.TotalVarianceLaw.SmallCapBoundaryExpansion
