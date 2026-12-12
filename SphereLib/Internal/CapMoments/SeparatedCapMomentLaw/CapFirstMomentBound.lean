import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs
import SphereLib.Internal.CapMoments.RotatedCapMomentInvariance
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound
open Matrix
open SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs

/-! leaf CAPSLAW3_cs_cap_T1 of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.CapFirstMomentBound

-- CAPSLAW3_cs_cap_T1: single-cap T1 bound  csT L 1 (csCap c Θ) ≤ C * (L * log L).
-- Route (blueprint): ROTCAP at n = 1 rotates the cap to the north polar cap
--   csT L 1 (csCap c Θ) = csT L 1 {p | p.1 ≤ Θ},
-- then the polar T1 bound.  The rotation equality is the staged ROTCAP
-- (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.main at n = 1), packaged as
-- SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.csT_cap_rotate; the polar
-- T1 bound is SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.polar_bound
-- (built on the staged CAPREGMOM limit).

theorem cap_rotate (L : ℕ) (Θ : ℝ) (c : ℝ × ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) :
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L 1
        (SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csCap c Θ) =
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L 1 {p | p.1 ≤ Θ} :=
  SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.csT_cap_rotate L Θ c hΘ hΘπ

theorem main (c : ℝ × ℝ) (Θ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L 1
          (SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csCap c Θ) ≤ C * (L * Real.log L) := by
  obtain ⟨C, _, hC⟩ :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.polar_bound Θ hΘ hΘπ
  refine ⟨C, ?_⟩
  intro L hL
  rw [cap_rotate L Θ c hΘ hΘπ]
  exact hC L hL


end SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.CapFirstMomentBound
