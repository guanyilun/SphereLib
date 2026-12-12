import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.CapLaw.ChangeOfVariablesMemLp.ChangeOfVariablesEquivalence

/-! node P157 assembled -/

namespace SphereLib.Internal.CapLaw.ChangeOfVariablesMemLp

theorem whole : ∀ (s : Set ℝ) (φ φ' : ℝ → ℝ) (g : ℝ → ℝ),
  MeasurableSet s →
  (∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) →
  Set.InjOn φ s →
  (∀ x ∈ s, φ' x ≠ 0) →
  (MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (φ '' s)) ↔
      MeasureTheory.MemLp (fun x => Real.sqrt |φ' x| * g (φ x)) 2
        (MeasureTheory.volume.restrict s)) ∧
    ((∫ z in φ '' s, g z ^ 2) = ∫ x in s, |φ' x| * g (φ x) ^ 2) := SphereLib.Internal.CapLaw.ChangeOfVariablesMemLp.ChangeOfVariablesEquivalence.main

theorem main : ∀ (s : Set ℝ) (φ φ' : ℝ → ℝ) (g : ℝ → ℝ),
  MeasurableSet s →
  (∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) →
  Set.InjOn φ s →
  (∀ x ∈ s, φ' x ≠ 0) →
  (MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (φ '' s)) ↔
      MeasureTheory.MemLp (fun x => Real.sqrt |φ' x| * g (φ x)) 2
        (MeasureTheory.volume.restrict s)) ∧
    ((∫ z in φ '' s, g z ^ 2) = ∫ x in s, |φ' x| * g (φ x) ^ 2) := whole


end SphereLib.Internal.CapLaw.ChangeOfVariablesMemLp
