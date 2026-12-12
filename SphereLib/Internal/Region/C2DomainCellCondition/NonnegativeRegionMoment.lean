import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs

/-! leaf C2CELLS2_whole_c2_pnonneg of blueprint C2CELLS2_whole -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeRegionMoment

theorem integral2_nonneg (g : ℝ → ℝ → ℝ)
    (hg : ∀ θ φ : ℝ, θ ∈ Set.Icc (0 : ℝ) Real.pi → φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → 0 ≤ g θ φ) :
    0 ≤ ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ :=
  intervalIntegral.integral_nonneg (Real.pi_pos.le) (fun θ hθ =>
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun φ hφ => hg θ φ hθ hφ))

theorem integrand_nonneg (f : (Fin 3 → ℝ) → ℝ) (sg : (Fin 3 → ℝ) → ℝ)
    (hsg : ∀ x : Fin 3 → ℝ, 0 ≤ sg x) (ε : ℝ) (hε : 0 < ε) :
    ∀ θ φ : ℝ, θ ∈ Set.Icc (0 : ℝ) Real.pi → φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      0 ≤ deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
        sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ := by
  intro θ φ hθ _hφ
  have hder : 0 ≤ deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) :=
    Monotone.deriv_nonneg Real.smoothTransition.monotone
  have hdiv : 0 ≤ deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε :=
    div_nonneg hder (le_of_lt hε)
  have hsgr : 0 ≤ sg (SphereLib.Slepian.toSphere θ φ) := hsg _
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  exact mul_nonneg (mul_nonneg hdiv hsgr) hsin

theorem main : ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    (let sg : (Fin 3 → ℝ) → ℝ := fun x =>
      Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)
     Filter.Tendsto
       (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
         deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
           sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
       (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
     0 ≤ P) := by
  intro f A B l P _h1 _h2 _h3 _h4 sg hTendsto
  have hsg : ∀ x : Fin 3 → ℝ, 0 ≤ sg x := fun x => Real.sqrt_nonneg _
  have hae : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
          sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) :=
    eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall (fun ε hε => integral2_nonneg _
        (integrand_nonneg f sg hsg ε (Set.mem_Ioi.mp hε))))
  exact ge_of_tendsto hTendsto hae


end SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeRegionMoment
