import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
open Matrix

/-! node SPHROT assembled -/

namespace SphereLib.Internal.Crossing.SphereRotationInvariantIntegral

theorem whole : ∀ (V : Matrix (Fin 3) (Fin 3) ℝ) (G : (Fin 3 → ℝ) → ℝ), V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
  Measurable G → (∃ B, ∀ x, |G x| ≤ B) →
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ =
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.main

theorem main : ∀ (V : Matrix (Fin 3) (Fin 3) ℝ) (G : (Fin 3 → ℝ) → ℝ), V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
  Measurable G → (∃ B, ∀ x, |G x| ≤ B) →
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ =
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ := whole


end SphereLib.Internal.Crossing.SphereRotationInvariantIntegral
