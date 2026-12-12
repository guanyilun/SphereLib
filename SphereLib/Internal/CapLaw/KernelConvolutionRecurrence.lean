import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.KernelConvolutionRecurrence.ConvolutionRecurrenceFormula

/-! node P102 assembled -/

namespace SphereLib.Internal.CapLaw.KernelConvolutionRecurrence

theorem whole : ∀ (n : ℕ), 1 ≤ n → ∀ (k : ℝ → ℝ), Continuous k → (∃ M : ℝ, ∀ x : ℝ, |k x| ≤ M) → MeasureTheory.Integrable k MeasureTheory.volume →
  (let conv : ℕ → ℝ → ℝ :=
    Nat.rec (motive := fun _ : ℕ => ℝ → ℝ) k
      (fun _ f x => ∫ y : ℝ, f y * k (x - y))
   let vertex : (Fin (n - 1) → ℝ) → Fin n → ℝ :=
      fun z i => if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0
   (∫ z : Fin (n - 1) → ℝ, ∏ i : Fin n, k (vertex z i - vertex z (finRotate n i))) = conv (n - 1) 0) := SphereLib.Internal.CapLaw.KernelConvolutionRecurrence.ConvolutionRecurrenceFormula.main

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (k : ℝ → ℝ), Continuous k → (∃ M : ℝ, ∀ x : ℝ, |k x| ≤ M) → MeasureTheory.Integrable k MeasureTheory.volume →
  (let conv : ℕ → ℝ → ℝ :=
    Nat.rec (motive := fun _ : ℕ => ℝ → ℝ) k
      (fun _ f x => ∫ y : ℝ, f y * k (x - y))
   let vertex : (Fin (n - 1) → ℝ) → Fin n → ℝ :=
      fun z i => if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0
   (∫ z : Fin (n - 1) → ℝ, ∏ i : Fin n, k (vertex z i - vertex z (finRotate n i))) = conv (n - 1) 0) := whole


end SphereLib.Internal.CapLaw.KernelConvolutionRecurrence
