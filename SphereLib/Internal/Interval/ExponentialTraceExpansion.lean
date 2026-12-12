import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion
open Matrix

/-! node ECTRACE2 assembled -/

namespace SphereLib.Internal.Interval.ExponentialTraceExpansion

theorem whole : ∀ (W : ℝ), 0 < W → ∀ (m : ℕ) (G H : ℝ → ℝ → ℂ) (p q : ℝ → ℝ) (T : Matrix (Fin m) (Fin m) ℂ) (β₁ β₂ : ℝ),
  ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) →
  ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) → Continuous p → Continuous q →
  (∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
    G x y = G (-W) y + G x (-W) - G (-W) (-W) + ∫ s in (-W)..x, ∫ t in (-W)..y, H s t) →
  (∀ y ∈ Set.Icc (-W) W, ‖G (-W) y‖ ≤ β₁) → (∀ x ∈ Set.Icc (-W) W, ‖G x (-W)‖ ≤ β₂) →
  (∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re) →
  let C : (ℝ → ℝ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun K i j =>
    ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
        ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y
  ‖(T * C (fun x y => Complex.exp (Complex.I * ((p x + q y : ℝ) : ℂ)) * G x y)).trace‖ ≤
    2 * W * (β₁ + β₂ + ‖G (-W) (-W)‖ + ∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖) := SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.main

theorem main : ∀ (W : ℝ), 0 < W → ∀ (m : ℕ) (G H : ℝ → ℝ → ℂ) (p q : ℝ → ℝ) (T : Matrix (Fin m) (Fin m) ℂ) (β₁ β₂ : ℝ),
  ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) →
  ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) → Continuous p → Continuous q →
  (∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
    G x y = G (-W) y + G x (-W) - G (-W) (-W) + ∫ s in (-W)..x, ∫ t in (-W)..y, H s t) →
  (∀ y ∈ Set.Icc (-W) W, ‖G (-W) y‖ ≤ β₁) → (∀ x ∈ Set.Icc (-W) W, ‖G x (-W)‖ ≤ β₂) →
  (∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re) →
  let C : (ℝ → ℝ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun K i j =>
    ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
        ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y
  ‖(T * C (fun x y => Complex.exp (Complex.I * ((p x + q y : ℝ) : ℂ)) * G x y)).trace‖ ≤
    2 * W * (β₁ + β₂ + ‖G (-W) (-W)‖ + ∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖) := whole


end SphereLib.Internal.Interval.ExponentialTraceExpansion
