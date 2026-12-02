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
import SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! The proof of `TotalVariance.Radialize.BoxSwap`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Radialize.BoxSwap

-- Helper: F is integrable on the box (a, b] x (c, d] with respect to volume.
theorem radz_box_integrable (F : ℝ → ℝ → ℝ) (a b c d M : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hmeas : Measurable (Function.uncurry F))
    (hbound : ∀ x ∈ Set.Icc a b, ∀ u ∈ Set.Icc c d, |F x u| ≤ M) :
    MeasureTheory.IntegrableOn (Function.uncurry F) (Set.uIoc a b ×ˢ Set.uIoc c d) := by
  have hs : MeasureTheory.volume (Set.uIoc a b ×ˢ Set.uIoc c d) < ⊤ := by
    show (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume
      (Set.uIoc a b ×ˢ Set.uIoc c d) < ⊤
    rw [MeasureTheory.Measure.prod_prod, Real.volume_uIoc, Real.volume_uIoc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine MeasureTheory.IntegrableOn.of_bound hs hmeas.aestronglyMeasurable M ?_
  refine MeasureTheory.ae_restrict_of_forall_mem
    (MeasurableSet.prod measurableSet_uIoc measurableSet_uIoc) ?_
  intro z hz
  obtain ⟨h1, h2⟩ := Set.mem_prod.mp hz
  have h1' : z.1 ∈ Set.Icc a b := by
    have : z.1 ∈ Set.Ioc a b := by rwa [Set.uIoc_of_le hab] at h1
    exact Set.Ioc_subset_Icc_self this
  have h2' : z.2 ∈ Set.Icc c d := by
    have : z.2 ∈ Set.Ioc c d := by rwa [Set.uIoc_of_le hcd] at h2
    exact Set.Ioc_subset_Icc_self this
  have hz' : |F z.1 z.2| ≤ M := hbound z.1 h1' z.2 h2'
  show |F z.1 z.2| ≤ M
  exact hz'

theorem main : SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs.radzBoxSwap := by
  intro F a b c d M hab hcd hmeas hbound
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap
    (radz_box_integrable F a b c d M hab hcd hmeas hbound)


end SphereLib.Slepian.Internal.TotalVariance.Radialize.BoxSwap
