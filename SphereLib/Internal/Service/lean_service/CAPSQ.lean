import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T2Defs
import SphereLib.Internal.Service.lean_service.CAPSQDefs
import SphereLib.Internal.Service.lean_service.CAPSQ_cs_dot_cos
import SphereLib.Internal.Service.lean_service.CAPSQ_cs_rho_lipschitz
import SphereLib.Internal.Service.lean_service.CAPSQ_cs_far
import SphereLib.Internal.Service.lean_service.CAPSQ_cs_linearize
import SphereLib.Internal.Service.lean_service.CAPSQ_cs_squeeze
import SphereLib.Internal.Service.lean_service.CAPSQ_cs_cut_integrable
import SphereLib.Internal.Service.lean_service.CAPSQ_cs_assemble
open SphereLib.Internal.Service.lean_service.T2Defs
open SphereLib.Internal.Service.lean_service.CAPSQDefs

/-! node CAPSQ assembled -/

namespace SphereLib.Internal.Service.lean_service.CAPSQ

theorem cs_dot_cos : csDotCos := SphereLib.Internal.Service.lean_service.CAPSQ_cs_dot_cos.main

theorem cs_rho_lipschitz : csRhoLip := SphereLib.Internal.Service.lean_service.CAPSQ_cs_rho_lipschitz.main

theorem cs_far : csDotCos → csFar := SphereLib.Internal.Service.lean_service.CAPSQ_cs_far.main

theorem cs_linearize : csRhoLip → csDotCos → csLinear := SphereLib.Internal.Service.lean_service.CAPSQ_cs_linearize.main

theorem cs_squeeze : csSqueeze := SphereLib.Internal.Service.lean_service.CAPSQ_cs_squeeze.main

theorem cs_cut_integrable : csCutIntegrable := SphereLib.Internal.Service.lean_service.CAPSQ_cs_cut_integrable.main

theorem cs_assemble : csLinear → csFar → csSqueeze → csCutIntegrable →
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 := SphereLib.Internal.Service.lean_service.CAPSQ_cs_assemble.main

theorem main :
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 :=
  cs_assemble (cs_linearize cs_rho_lipschitz cs_dot_cos) (cs_far cs_dot_cos) cs_squeeze cs_cut_integrable


end SphereLib.Internal.Service.lean_service.CAPSQ
