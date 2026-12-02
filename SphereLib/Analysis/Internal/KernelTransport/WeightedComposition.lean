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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.Proof

/-! `KernelTransport.WeightedComposition`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.KernelTransport.WeightedComposition

theorem whole : ∀ (s : Set ℝ) (φ φ' : ℝ → ℝ) (g : ℝ → ℝ),
  MeasurableSet s →
  (∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) →
  Set.InjOn φ s →
  (∀ x ∈ s, φ' x ≠ 0) →
  (MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (φ '' s)) ↔
      MeasureTheory.MemLp (fun x => Real.sqrt |φ' x| * g (φ x)) 2
        (MeasureTheory.volume.restrict s)) ∧
    ((∫ z in φ '' s, g z ^ 2) = ∫ x in s, |φ' x| * g (φ x) ^ 2) := SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.Proof.main

theorem main : ∀ (s : Set ℝ) (φ φ' : ℝ → ℝ) (g : ℝ → ℝ),
  MeasurableSet s →
  (∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) →
  Set.InjOn φ s →
  (∀ x ∈ s, φ' x ≠ 0) →
  (MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (φ '' s)) ↔
      MeasureTheory.MemLp (fun x => Real.sqrt |φ' x| * g (φ x)) 2
        (MeasureTheory.volume.restrict s)) ∧
    ((∫ z in φ '' s, g z ^ 2) = ∫ x in s, |φ' x| * g (φ x) ^ 2) := whole


end SphereLib.Analysis.Internal.KernelTransport.WeightedComposition
