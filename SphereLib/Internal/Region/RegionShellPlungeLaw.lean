import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Region.RegionShellPlungeLaw.RegionMomentEigenvalueIdentity
import SphereLib.Internal.Region.RegionShellPlungeLaw.MomentToCountLawTransfer
import SphereLib.Internal.Region.AdaptiveMomentCountLaw
import SphereLib.Internal.CapMoments.CapMomentAsymptotic
import SphereLib.Internal.Region.RegionMomentShellTransfer
open Matrix

/-! node SHELLLAW3 assembled -/

namespace SphereLib.Internal.Region.RegionShellPlungeLaw

theorem sl_spec :
    ∀ (Ω : Set (ℝ × ℝ)) (L n : ℕ) (hH : (SphereLib.Slepian.regionGram Ω L).IsHermitian),
    SphereLib.Slepian.regionMoment Ω L n = ∑ i, ((hH.eigenvalues i) * (1 - hH.eigenvalues i)) ^ n := by first | exact SphereLib.Internal.Region.RegionShellPlungeLaw.RegionMomentEigenvalueIdentity.main | (apply SphereLib.Internal.Region.RegionShellPlungeLaw.RegionMomentEigenvalueIdentity.main <;> assumption)

theorem sl_assemble :
    (∀ (N : ℕ → ℕ) (lam : (L : ℕ) → Fin (N L) → ℝ) (C : ℝ),
      (∀ L i, 0 ≤ lam L i ∧ lam L i ≤ 1) →
      (∀ j : ℕ, Filter.Tendsto
        (fun L : ℕ => (∑ i, (lam L i * (1 - lam L i)) ^ (j + 1)) / (L * Real.log L)) Filter.atTop
        (nhds (C * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j))) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        Filter.Tendsto
          (fun L : ℕ => ((Finset.univ.filter (fun i => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ) / (L * Real.log L))
          Filter.atTop (nhds (2 * C * Real.log ((1 - ε) / ε)))) →
    (∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ n : ℕ, 1 ≤ n →
      Filter.Tendsto
        (fun L : ℕ => SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L n / (L * Real.log L))
        Filter.atTop (nhds (2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n))) →
    (∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω → 0 < P → 0 < τ →
      SphereLib.Slepian.crossingBound Ω P → SphereLib.Slepian.cellCondition Ω P κ τ C → ∀ n : ℕ, 1 ≤ n →
      Filter.Tendsto
        (fun L : ℕ => (SphereLib.Slepian.regionMoment Ω L n -
            P / (2 * Real.pi) * SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L n) / (L * Real.log L))
        Filter.atTop (nhds 0)) →
    (∀ (Ω : Set (ℝ × ℝ)) (L n : ℕ) (hH : (SphereLib.Slepian.regionGram Ω L).IsHermitian),
        SphereLib.Slepian.regionMoment Ω L n = ∑ i, ((hH.eigenvalues i) * (1 - hH.eigenvalues i)) ^ n) →
    ∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω → 0 < P → 0 < τ →
      SphereLib.Slepian.crossingBound Ω P → SphereLib.Slepian.cellCondition Ω P κ τ C →
      ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Filter.Tendsto
        (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
          (L * Real.log L))
        Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by first | exact SphereLib.Internal.Region.RegionShellPlungeLaw.MomentToCountLawTransfer.main | (apply SphereLib.Internal.Region.RegionShellPlungeLaw.MomentToCountLawTransfer.main <;> assumption)

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω → 0 < P → 0 < τ →
      SphereLib.Slepian.crossingBound Ω P → SphereLib.Slepian.cellCondition Ω P κ τ C →
      ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Filter.Tendsto
        (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
          (L * Real.log L))
        Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) :=
  sl_assemble SphereLib.Internal.Region.AdaptiveMomentCountLaw.main SphereLib.Internal.CapMoments.CapMomentAsymptotic.main
    SphereLib.Internal.Region.RegionMomentShellTransfer.main sl_spec


end SphereLib.Internal.Region.RegionShellPlungeLaw
