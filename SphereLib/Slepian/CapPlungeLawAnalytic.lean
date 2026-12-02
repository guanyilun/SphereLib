import Mathlib
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.Internal.SpectrumInUnit
import SphereLib.Slepian.Internal.TotalVariance
import SphereLib.Slepian.Internal.BulkVariance

/-!
# The fixed-cap plunge law, conditional only on its analytic inputs

`SpectrumInUnit` (H0) is proved (`SphereLib.Slepian.Internal.SpectrumInUnit.main`, by the formalization system, 2026-11-30),
so the plunge law of `CapPlungeLaw` needs only `BulkCountLaw` (H1), `TotalVarianceLaw` (H2) and `BulkVarianceLaw`
(H3).  H2 and H3 are proved too (`SphereLib.Slepian.Internal.TotalVariance.main` and `.T3.main`, by the formalization
service, 2026-12-01), so `capPlunge_law_of_bulkCount` leaves only H1.
-/

namespace SphereLib.Slepian

theorem spectrumInUnit (Θ : ℝ) : SpectrumInUnit Θ := SphereLib.Slepian.Internal.SpectrumInUnit.main Θ

/-- H2: the total variance law, for `0 < Θ ≤ π/2`. -/
theorem totalVarianceLaw (Θ : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) : TotalVarianceLaw Θ :=
  SphereLib.Slepian.Internal.TotalVariance.main Θ hΘ hΘ'

/-- H3: the bulk variance law, for `0 < Θ ≤ π/2`. -/
theorem bulkVarianceLaw (Θ : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) : BulkVarianceLaw Θ :=
  SphereLib.Slepian.Internal.BulkVariance.main Θ hΘ hΘ'

theorem capPlunge_law_of_analytic (Θ ε : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (h1 : BulkCountLaw Θ ε) (h2 : TotalVarianceLaw Θ) (h3 : BulkVarianceLaw Θ) :
    Filter.Tendsto (fun L : ℕ => (plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) :=
  CapPlungeLaw.capPlunge_law_of_hypotheses Θ ε hΘ hΘ' hε hε' (spectrumInUnit Θ) h1 h2 h3

theorem capPlunge_law_of_bulkCount (Θ ε : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (h1 : BulkCountLaw Θ ε) :
    Filter.Tendsto (fun L : ℕ => (plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) :=
  capPlunge_law_of_analytic Θ ε hΘ hΘ' hε hε' h1 (totalVarianceLaw Θ hΘ hΘ') (bulkVarianceLaw Θ hΘ hΘ')

/-- The bulk moment laws: for every `k`, `Σ λ^(k+1) (1-λ) / log L → 1/(2π²(k+1))` over the eigenvalues of block `m`,
uniformly over the bulk orders.  The Landau–Widom model predicts them; `k = 0` is `BulkVarianceLaw`. -/
def BulkMomentLaw (Θ : ℝ) : Prop :=
  ∀ k : ℕ, ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
    |(∑ i, (capBlock_isHermitian Θ L m).eigenvalues i ^ (k + 1) *
        (1 - (capBlock_isHermitian Θ L m).eigenvalues i)) / Real.log L - 1 / (2 * Real.pi ^ 2) / (k + 1)| ≤ η

theorem bulkCountLaw_of_moments (Θ ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) (hM : BulkMomentLaw Θ) :
    BulkCountLaw Θ ε := by
  intro δ hδ η hη
  have key := SphereLib.Analysis.count_of_moments
    (fun L m => L + 1 - m) (fun L m i => (capBlock_isHermitian Θ L m).eigenvalues i)
    (fun L m => (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L) (fun L => Real.log L) (1 / (2 * Real.pi ^ 2))
    (spectrumInUnit Θ)
    (by
      filter_upwards [Filter.eventually_gt_atTop 1] with L hL
      exact Real.log_pos (by exact_mod_cast hL))
    (fun k η' hη' => hM k δ hδ η' hη')
    ε hε hε' η hη
  filter_upwards [key] with L hL m hm
  have h := hL m hm
  have e : 2 * (1 / (2 * Real.pi ^ 2)) * Real.log ((1 - ε) / ε) = Real.log ((1 - ε) / ε) / Real.pi ^ 2 := by
    field_simp
  rw [e] at h
  exact h


/-- The plunge law from the moment laws alone (moments to count: `SphereLib.Analysis.count_of_moments`). -/
theorem capPlunge_law_of_moments (Θ ε : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (hM : BulkMomentLaw Θ) :
    Filter.Tendsto (fun L : ℕ => (plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) :=
  capPlunge_law_of_bulkCount Θ ε hΘ hΘ' hε hε' (bulkCountLaw_of_moments Θ ε hε hε' hM)

end SphereLib.Slepian
