import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.Foundations.T2Defs
import SphereLib.Internal.CapLaw.CAPSQDefs
import SphereLib.Internal.CapLaw.CAPSQ_cs_dot_cos
import SphereLib.Internal.CapLaw.CAPSQ_cs_rho_lipschitz
import SphereLib.Internal.CapLaw.CAPSQ_cs_far
import SphereLib.Internal.CapLaw.CAPSQ_cs_linearize
import SphereLib.Internal.CapLaw.CAPSQ_cs_squeeze
import SphereLib.Internal.CapLaw.CAPSQ_cs_cut_integrable
import SphereLib.Internal.CapLaw.CAPSQ_cs_assemble
open SphereLib.Internal.Foundations.T2Defs
open SphereLib.Internal.CapLaw.CAPSQDefs

/-! node CAPSQ assembled -/

namespace SphereLib.Internal.CapLaw.CAPSQ

theorem cs_dot_cos : csDotCos := SphereLib.Internal.CapLaw.CAPSQ_cs_dot_cos.main

theorem cs_rho_lipschitz : csRhoLip := SphereLib.Internal.CapLaw.CAPSQ_cs_rho_lipschitz.main

theorem cs_far : csDotCos → csFar := SphereLib.Internal.CapLaw.CAPSQ_cs_far.main

theorem cs_linearize : csRhoLip → csDotCos → csLinear := SphereLib.Internal.CapLaw.CAPSQ_cs_linearize.main

theorem cs_squeeze : csSqueeze := SphereLib.Internal.CapLaw.CAPSQ_cs_squeeze.main

theorem cs_cut_integrable : csCutIntegrable := SphereLib.Internal.CapLaw.CAPSQ_cs_cut_integrable.main

theorem cs_assemble : csLinear → csFar → csSqueeze → csCutIntegrable →
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 := SphereLib.Internal.CapLaw.CAPSQ_cs_assemble.main

theorem main :
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 :=
  cs_assemble (cs_linearize cs_rho_lipschitz cs_dot_cos) (cs_far cs_dot_cos) cs_squeeze cs_cut_integrable


end SphereLib.Internal.CapLaw.CAPSQ
