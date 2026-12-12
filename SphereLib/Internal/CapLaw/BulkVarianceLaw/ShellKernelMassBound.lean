import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.WkbShellBound
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! leaf T3_t3_kernel_shell of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.BulkVarianceLaw.ShellKernelMassBound

theorem main : t3cd → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3wkb Θ δ d B) →
    (∃ B > 0, t3gapBulk Θ δ d B) → ∃ B > 0, t3shell Θ δ d B
  := SphereLib.Internal.CapLaw.WkbShellBound.main


end SphereLib.Internal.CapLaw.BulkVarianceLaw.ShellKernelMassBound
