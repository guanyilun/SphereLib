import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
import SphereLib.Internal.CapLaw.WkbShellBound.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
open SphereLib.Internal.CapLaw.WkbShellBound.Defs

/-! leaf H3KS_ks_trig of blueprint H3KS -/

namespace SphereLib.Internal.CapLaw.WkbShellBound.TrigonometricModeIdentity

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


end SphereLib.Internal.CapLaw.WkbShellBound.TrigonometricModeIdentity
