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
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! The proof of `BulkVariance.KernelShell.Trig`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelShell.Trig

theorem main : ksTrig := by
  intro x y γ γ'
  have htrig :
      Real.cos (x + γ) * Real.cos y - Real.cos x * Real.cos (y + γ) -
          Real.sin γ * Real.sin (y - x) = 0 := by
    rw [Real.cos_add, Real.cos_add, Real.sin_sub]
    ring
  have hfactor :
      Real.cos (x + γ) * Real.cos y - Real.cos x * Real.cos (y + γ') -
          Real.sin γ * Real.sin (y - x) =
        Real.cos x * (Real.cos (y + γ) - Real.cos (y + γ')) := by
    linarith [htrig]
  rw [hfactor]
  calc
    |Real.cos x * (Real.cos (y + γ) - Real.cos (y + γ'))| =
        |Real.cos x| * |Real.cos (y + γ) - Real.cos (y + γ')| := abs_mul _ _
    _ ≤ 1 * |Real.cos (y + γ) - Real.cos (y + γ')| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one x) (abs_nonneg _)
    _ ≤ |γ - γ'| := by
        simpa using Real.abs_cos_sub_cos_le (y + γ) (y + γ')


end SphereLib.Slepian.Internal.BulkVariance.KernelShell.Trig
