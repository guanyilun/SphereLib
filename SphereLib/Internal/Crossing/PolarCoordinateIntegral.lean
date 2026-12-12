import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula
open Matrix

/-! node POLARANY assembled -/

namespace SphereLib.Internal.Crossing.PolarCoordinateIntegral

theorem whole : ∀ (θ₀ φ₀ : ℝ) (G : (Fin 3 → ℝ) → ℝ), Measurable G → (∃ B, ∀ x, |G x| ≤ B) →
  let x : Fin 3 → ℝ := SphereLib.Slepian.toSphere θ₀ φ₀
  let e₁ : Fin 3 → ℝ := ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀]
  let e₂ : Fin 3 → ℝ := ![-Real.sin φ₀, Real.cos φ₀, 0]
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ =
    ∫ d in (0 : ℝ)..Real.pi, ∫ a in (0 : ℝ)..(2 * Real.pi),
      G (Real.cos d • x + Real.sin d • (Real.cos a • e₁ + Real.sin a • e₂)) * Real.sin d := SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.main

theorem main : ∀ (θ₀ φ₀ : ℝ) (G : (Fin 3 → ℝ) → ℝ), Measurable G → (∃ B, ∀ x, |G x| ≤ B) →
  let x : Fin 3 → ℝ := SphereLib.Slepian.toSphere θ₀ φ₀
  let e₁ : Fin 3 → ℝ := ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀]
  let e₂ : Fin 3 → ℝ := ![-Real.sin φ₀, Real.cos φ₀, 0]
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ =
    ∫ d in (0 : ℝ)..Real.pi, ∫ a in (0 : ℝ)..(2 * Real.pi),
      G (Real.cos d • x + Real.sin d • (Real.cos a • e₁ + Real.sin a • e₂)) * Real.sin d := whole


end SphereLib.Internal.Crossing.PolarCoordinateIntegral
