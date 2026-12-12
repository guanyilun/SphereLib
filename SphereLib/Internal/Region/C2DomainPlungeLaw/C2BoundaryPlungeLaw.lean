import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Region.C2DomainCellCondition
import SphereLib.Internal.Region.C2DomainCellCondition.RegionMeasurability
import SphereLib.Internal.Region.RegionShellPlungeLaw
open Matrix

/-! leaf C2LAW2_whole of blueprint C2LAW2 -/

namespace SphereLib.Internal.Region.C2DomainPlungeLaw.C2BoundaryPlungeLaw

-- C2LAW2_whole: assembly (tier 3, C^2 domains) of the region plunge law.
--   SphereLib.Internal.Region.C2DomainCrossingBound.main                  : crossingBound Ω P
--   SphereLib.Internal.Region.C2DomainCellCondition.main                  : ∃ κ τ C, 0 < τ ∧ cellCondition Ω P κ τ C
--   SphereLib.Internal.Region.C2DomainCellCondition.RegionMeasurability.main    : MeasurableSet Ω (Ω is closed)
--   SphereLib.Internal.Region.RegionShellPlungeLaw.main                 : the four ingredients give the limit
-- 0 < P is a hypothesis of the statement.

theorem omega_meas (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    MeasurableSet {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} :=
  SphereLib.Internal.Region.C2DomainCellCondition.RegionMeasurability.main f hf.continuous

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
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by
  intro f A B l P hf hl hPpos hAB htrans sg hT Ω hH ε hε hεhalf
  have hcross : SphereLib.Slepian.crossingBound Ω P :=
    SphereLib.Internal.Region.C2DomainCrossingBound.main f A B l P hf hl hAB htrans hT
  have hcells : ∃ κ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition Ω P κ τ C :=
    SphereLib.Internal.Region.C2DomainCellCondition.main f A B l P hf hl hAB htrans hT
  obtain ⟨κ, τ, C, hτ, hcc⟩ := hcells
  have hmeas : MeasurableSet Ω := omega_meas f hf
  exact SphereLib.Internal.Region.RegionShellPlungeLaw.main Ω P κ τ C hmeas hPpos hτ hcross hcc hH ε hε hεhalf


end SphereLib.Internal.Region.C2DomainPlungeLaw.C2BoundaryPlungeLaw
