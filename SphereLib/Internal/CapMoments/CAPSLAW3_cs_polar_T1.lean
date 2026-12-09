import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.CapMoments.CAPSLAW3Defs
import SphereLib.Internal.CapMoments.CAPSLAW3_cs_union_T1
open Matrix
open SphereLib.Internal.CapMoments.CAPSLAW3Defs

/-! leaf CAPSLAW3_cs_polar_T1 of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.CapMoments.CAPSLAW3_cs_polar_T1

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      SphereLib.Internal.CapMoments.CAPSLAW3Defs.csT L 1 {p | p.1 ≤ Θ} ≤ C * (L * Real.log L) := by
  intro Θ h1 h2
  obtain ⟨C, _, hC⟩ :=
    SphereLib.Internal.CapMoments.CAPSLAW3_cs_union_T1.polar_bound Θ h1 h2
  exact ⟨C, hC⟩


end SphereLib.Internal.CapMoments.CAPSLAW3_cs_polar_T1
