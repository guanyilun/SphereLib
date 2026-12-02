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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! The proof of `TotalVariance.CapSqueeze.DotCos`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.DotCos

theorem main : SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csDotCos := by
  intro x r φ hr0 hrpi
  change SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ =
    x * Real.cos r + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * Real.sin r * Real.cos φ
  have hs2 : 1 - Real.cos r ^ 2 = Real.sin r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq r]
  have hs : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨hr0, hrpi⟩
  have hroot : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho (Real.cos r) = Real.sin r := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    rw [hs2, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]
  rw [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot, hroot]


end SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.DotCos
