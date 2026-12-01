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
import SphereLib.Internal.lean_service.T2Defs
import SphereLib.Internal.lean_service.CAPSQDefs
import SphereLib.Internal.lean_service.CAPSQ_cs_dot_cos
import SphereLib.Internal.lean_service.CAPSQ_cs_rho_lipschitz
import SphereLib.Internal.lean_service.CAPSQ_cs_far
import SphereLib.Internal.lean_service.CAPSQ_cs_linearize
import SphereLib.Internal.lean_service.CAPSQ_cs_squeeze
import SphereLib.Internal.lean_service.CAPSQ_cs_cut_integrable
import SphereLib.Internal.lean_service.CAPSQ_cs_assemble

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T2Defs
open SphereLib.Internal.lean_service.CAPSQDefs

/-! node CAPSQ assembled -/

namespace SphereLib.Internal.lean_service.CAPSQ

theorem cs_dot_cos : csDotCos := SphereLib.Internal.lean_service.CAPSQ_cs_dot_cos.main

theorem cs_rho_lipschitz : csRhoLip := SphereLib.Internal.lean_service.CAPSQ_cs_rho_lipschitz.main

theorem cs_far : csDotCos → csFar := SphereLib.Internal.lean_service.CAPSQ_cs_far.main

theorem cs_linearize : csRhoLip → csDotCos → csLinear := SphereLib.Internal.lean_service.CAPSQ_cs_linearize.main

theorem cs_squeeze : csSqueeze := SphereLib.Internal.lean_service.CAPSQ_cs_squeeze.main

theorem cs_cut_integrable : csCutIntegrable := SphereLib.Internal.lean_service.CAPSQ_cs_cut_integrable.main

theorem cs_assemble : csLinear → csFar → csSqueeze → csCutIntegrable →
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 := SphereLib.Internal.lean_service.CAPSQ_cs_assemble.main

theorem main :
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 :=
  cs_assemble (cs_linearize cs_rho_lipschitz cs_dot_cos) (cs_far cs_dot_cos) cs_squeeze cs_cut_integrable


end SphereLib.Internal.lean_service.CAPSQ
