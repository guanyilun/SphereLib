import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.Foundations.T2Defs
import SphereLib.Internal.CapLaw.CAPSQ
open SphereLib.Internal.Foundations.T2Defs

/-! leaf T2_t2_cap_squeeze of blueprint T2 -/

namespace SphereLib.Internal.Foundations.T2_t2_cap_squeeze

theorem main : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 :=
  SphereLib.Internal.CapLaw.CAPSQ.main


end SphereLib.Internal.Foundations.T2_t2_cap_squeeze
