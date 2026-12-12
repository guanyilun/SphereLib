import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs
import SphereLib.Internal.CapMoments.RegionGramProperties
open Matrix
open SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs

/-! leaf CAPSLAW3_cs_compl of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.ComplementMomentIdentity

theorem csT_eq_regionMoment (L n : ℕ) (Ω : Set (ℝ × ℝ)) :
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n Ω
      = SphereLib.Slepian.regionMoment Ω L n := rfl

theorem gram_compl (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) :
    SphereLib.Slepian.regionGram Ωᶜ L = 1 - SphereLib.Slepian.regionGram Ω L := by
  have h : SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1 :=
    SphereLib.Internal.CapMoments.RegionGramProperties.gram_add_compl Ω L hΩ
  refine add_left_cancel (a := SphereLib.Slepian.regionGram Ω L) ?_
  rw [h]
  abel

theorem matrix_key {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (1 - A) - (1 - A) * (1 - A) = A - A * A := by
  noncomm_ring

theorem main (L n : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) :
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n Ωᶜ
      = SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n Ω := by
  rw [csT_eq_regionMoment, csT_eq_regionMoment]
  show ((SphereLib.Slepian.regionGram Ωᶜ L
        - SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.regionGram Ωᶜ L) ^ n).trace.re
      = ((SphereLib.Slepian.regionGram Ω L
        - SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.regionGram Ω L) ^ n).trace.re
  rw [gram_compl L Ω hΩ]
  rw [matrix_key]


end SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.ComplementMomentIdentity
