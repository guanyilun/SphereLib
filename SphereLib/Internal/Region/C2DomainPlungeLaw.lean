import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainPlungeLaw.C2BoundaryPlungeLaw
open Matrix

/-! node C2LAW2 assembled -/

namespace SphereLib.Internal.Region.C2DomainPlungeLaw

theorem whole : ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l → 0 < P →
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
  let Ω : Set (ℝ × ℝ) := {p | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by first | exact SphereLib.Internal.Region.C2DomainPlungeLaw.C2BoundaryPlungeLaw.main | (apply SphereLib.Internal.Region.C2DomainPlungeLaw.C2BoundaryPlungeLaw.main <;> assumption)

theorem main : ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l → 0 < P →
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
  let Ω : Set (ℝ × ℝ) := {p | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := whole


end SphereLib.Internal.Region.C2DomainPlungeLaw
