import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound
open Matrix
open SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs

/-! leaf CAPSLAW3_cs_polar_T1 of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.PolarCapFirstMomentBound

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L 1 {p | p.1 ≤ Θ} ≤ C * (L * Real.log L) := by
  intro Θ h1 h2
  obtain ⟨C, _, hC⟩ :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.polar_bound Θ h1 h2
  exact ⟨C, hC⟩


end SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.PolarCapFirstMomentBound
