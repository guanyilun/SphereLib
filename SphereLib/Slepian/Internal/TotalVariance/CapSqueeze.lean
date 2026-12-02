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
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.DotCos
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.RhoLipschitz
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Far
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Linearize
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Squeeze
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.CutIntegrable
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! `TotalVariance.CapSqueeze`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CapSqueeze

theorem cs_dot_cos : csDotCos := SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.DotCos.main

theorem cs_rho_lipschitz : csRhoLip := SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.RhoLipschitz.main

theorem cs_far : csDotCos → csFar := SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Far.main

theorem cs_linearize : csRhoLip → csDotCos → csLinear := SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Linearize.main

theorem cs_squeeze : csSqueeze := SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Squeeze.main

theorem cs_cut_integrable : csCutIntegrable := SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.CutIntegrable.main

theorem cs_assemble : csLinear → csFar → csSqueeze → csCutIntegrable →
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 := SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Assemble.main

theorem main :
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 :=
  cs_assemble (cs_linearize cs_rho_lipschitz cs_dot_cos) (cs_far cs_dot_cos) cs_squeeze cs_cut_integrable


end SphereLib.Slepian.Internal.TotalVariance.CapSqueeze
