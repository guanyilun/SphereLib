import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs

/-! leaf CAPSQ_cs_dot_cos of blueprint CAPSQ -/

namespace SphereLib.Internal.CapLaw.CapArcIntegralExpansion.DotProductCosineIdentity

theorem main : SphereLib.Internal.CapLaw.CapArcIntegralExpansion.Defs.csDotCos := by
  intro x r φ hr0 hrpi
  change SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x (Real.cos r) φ =
    x * Real.cos r + SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x * Real.sin r * Real.cos φ
  have hs2 : 1 - Real.cos r ^ 2 = Real.sin r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq r]
  have hs : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨hr0, hrpi⟩
  have hroot : SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho (Real.cos r) = Real.sin r := by
    unfold SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho
    rw [hs2, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]
  rw [SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot, hroot]


end SphereLib.Internal.CapLaw.CapArcIntegralExpansion.DotProductCosineIdentity
