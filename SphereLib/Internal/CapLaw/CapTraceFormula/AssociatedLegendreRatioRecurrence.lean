import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.CapTraceFormula.Defs
open SphereLib.Internal.CapLaw.CapTraceFormula.Defs

/-! leaf T1_t1_ratio_step of blueprint T1 -/

namespace SphereLib.Internal.CapLaw.CapTraceFormula.AssociatedLegendreRatioRecurrence

theorem main : ∀ (l m : ℕ), m < l →
    SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Ratio l (m + 1) * SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Lambda l m = SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Ratio l m := by
  intro l m hml
  have hsub : l - m = (l - (m + 1)) + 1 := by omega
  have hden : l + (m + 1) = (l + m) + 1 := by omega
  unfold SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Ratio
    SphereLib.Internal.CapLaw.CapTraceFormula.Defs.t1Lambda
  rw [hsub, hden, Nat.factorial_succ, Nat.factorial_succ]
  have hcast : (↑(l - (m + 1) + 1) : ℝ) = (l : ℝ) - (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : m + 1 ≤ l)]
    push_cast
    ring
  have hcast' : (↑(l - (m + 1)) : ℝ) + 1 = (l : ℝ) - (m : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hcast
  push_cast
  rw [hcast']
  field_simp
  <;> ring


end SphereLib.Internal.CapLaw.CapTraceFormula.AssociatedLegendreRatioRecurrence
