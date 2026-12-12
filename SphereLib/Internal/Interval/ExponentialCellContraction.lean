import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.ExponentialCellContraction.ExponentialCellContractionProof
open Matrix

/-! node ECCONTR2 assembled -/

namespace SphereLib.Internal.Interval.ExponentialCellContraction

theorem whole : ∀ (W : ℝ), 0 < W → W < 1 / 2 → ∀ (m R : ℕ) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let C : (ℝ → ℝ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun K i j =>
    ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
        ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y
  let Dd : ℝ → ℂ := fun δ => ∑ u ∈ Finset.range R,
    Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * δ : ℝ))
  let Dc : ℝ → ℂ := fun δ => ∫ t in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((t * δ : ℝ) : ℂ))
  ∀ z : Fin m → ℂ,
    (star (C (fun x y => Dd (σ * (x - y))) *ᵥ z) ⬝ᵥ (C (fun x y => Dd (σ * (x - y))) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re ∧
    (star (C (fun x y => Dc (σ * (x - y))) *ᵥ z) ⬝ᵥ (C (fun x y => Dc (σ * (x - y))) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := SphereLib.Internal.Interval.ExponentialCellContraction.ExponentialCellContractionProof.main

theorem main : ∀ (W : ℝ), 0 < W → W < 1 / 2 → ∀ (m R : ℕ) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let C : (ℝ → ℝ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun K i j =>
    ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
        ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y
  let Dd : ℝ → ℂ := fun δ => ∑ u ∈ Finset.range R,
    Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * δ : ℝ))
  let Dc : ℝ → ℂ := fun δ => ∫ t in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((t * δ : ℝ) : ℂ))
  ∀ z : Fin m → ℂ,
    (star (C (fun x y => Dd (σ * (x - y))) *ᵥ z) ⬝ᵥ (C (fun x y => Dd (σ * (x - y))) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re ∧
    (star (C (fun x y => Dc (σ * (x - y))) *ᵥ z) ⬝ᵥ (C (fun x y => Dc (σ * (x - y))) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := whole


end SphereLib.Internal.Interval.ExponentialCellContraction
