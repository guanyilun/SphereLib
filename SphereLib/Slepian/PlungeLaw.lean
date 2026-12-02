import Mathlib
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Slepian.Internal.CapComparison
import SphereLib.Slepian.Internal.SincModelMoments
import SphereLib.Slepian.Internal.BulkMomentLaw
import SphereLib.Slepian.Internal.BulkCountLaw
import SphereLib.Slepian.Internal.AllCaps
import SphereLib.Slepian.Internal.SpectralBlockLaw

/-!
# The plunge law for spherical caps

For band limit `L` and a polar cap of angular radius `Θ`, the number of eigenvalues of the concentration operator in
the plunge region `(ε, 1 - ε)` grows like `(2/π²) sin Θ log((1-ε)/ε) L log L`, for every cap `0 < Θ < π`.

The proof has four parts: the spectrum lies in `[0, 1]` (H0), the total and per-block variance laws (H2, H3), and the
per-block count law (H1).  H1 comes from the moments `tr((D - D²)ⁿ)` of each bulk block: they are compared with the
sinc kernel near the cap's edge (`CapComparison`) and the sinc model's moments are computed
(`ModelLaw`); the moment laws then give the count law.  Caps larger than a
hemisphere follow by reflection.  The same moment laws give every spectral function `σ g(σ)` of
`σ = λ(1-λ)` per bulk block (`spectral_block_law`).

The proofs are in `SphereLib.Slepian.Internal` and `SphereLib.Analysis.Internal`, machine-found from blueprints
(2026-11-30 to 2026-12-01) and each re-checked independently; `PROVENANCE.md` maps each module to its origin.
-/

namespace SphereLib.Slepian

/-- The comparison of the bulk blocks with the sinc model, for caps up to a hemisphere. -/
theorem capComparison (Θ : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) : CapComparison Θ :=
  SphereLib.Slepian.Internal.CapComparison.main Θ hΘ hΘ'

/-- The moments of the sinc model. -/
theorem modelLaw : ModelLaw := SphereLib.Slepian.Internal.SincModelMoments.main

/-- The moment laws of the bulk blocks, for caps up to a hemisphere. -/
theorem bulkSymMomentLaw (Θ : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) : BulkSymMomentLaw Θ :=
  SphereLib.Slepian.Internal.BulkMomentLaw.main Θ (capComparison Θ hΘ hΘ') modelLaw

/-- The per-block count law (H1), for caps up to a hemisphere. -/
theorem bulkCountLaw (Θ ε : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    BulkCountLaw Θ ε :=
  SphereLib.Slepian.Internal.BulkCountLaw.main Θ ε hε hε' (bulkSymMomentLaw Θ hΘ hΘ')

/-- The plunge law for caps up to a hemisphere. -/
theorem capPlunge_law_hemisphere (Θ ε : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Filter.Tendsto (fun L : ℕ => (plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) :=
  capPlunge_law_of_bulkCount Θ ε hΘ hΘ' hε hε' (bulkCountLaw Θ ε hΘ hΘ' hε hε')

/-- **The plunge law.**  For every cap `0 < Θ < π` and threshold `0 < ε < 1/2`, the number of eigenvalues of the
band-limited cap concentration operator in `(ε, 1 - ε)`, divided by `L log L`, tends to
`(2/π²) sin Θ log((1-ε)/ε)`. -/
theorem capPlunge_law (Θ ε : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Filter.Tendsto (fun L : ℕ => (plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) :=
  SphereLib.Slepian.Internal.AllCaps.main ε hε hε'
    (fun Θ' h1 h2 => capPlunge_law_hemisphere Θ' ε h1 h2 hε hε') Θ hΘ hΘπ

/-- Every spectral function `σ g(σ)` of `σ = λ(1-λ)`, per bulk block: the sum over the block, divided by `log L`,
tends to `(1/(2π²)) ∫₀¹ g(t(1-t)) dt`, uniformly over the bulk orders. -/
theorem spectral_block_law (Θ : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc 0 (1 / 4))) :
    ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
      |(∑ i, ((capBlock_isHermitian Θ L m).eigenvalues i * (1 - (capBlock_isHermitian Θ L m).eigenvalues i)) *
            g ((capBlock_isHermitian Θ L m).eigenvalues i *
              (1 - (capBlock_isHermitian Θ L m).eigenvalues i))) / Real.log L -
        1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, g (t * (1 - t))| ≤ η :=
  SphereLib.Slepian.Internal.SpectralBlockLaw.main Θ (bulkSymMomentLaw Θ hΘ hΘ') g hg


end SphereLib.Slepian
