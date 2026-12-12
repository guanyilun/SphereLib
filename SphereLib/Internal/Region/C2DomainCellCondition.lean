import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetCellCondition
open Matrix

/-! node C2CELLS2 assembled -/

namespace SphereLib.Internal.Region.C2DomainCellCondition

theorem whole : ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
  (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
    |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
  (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
  let sg : (Fin 3 → ℝ) → ℝ := fun x =>
    Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)
  Filter.Tendsto
    (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
        sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
  ∃ κ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition {p | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} P κ τ C := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.LevelSetCellCondition.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.LevelSetCellCondition.main <;> assumption)

theorem main : ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
  (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
    |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
  (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
  let sg : (Fin 3 → ℝ) → ℝ := fun x =>
    Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)
  Filter.Tendsto
    (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
        sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
  ∃ κ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition {p | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} P κ τ C := whole


end SphereLib.Internal.Region.C2DomainCellCondition
