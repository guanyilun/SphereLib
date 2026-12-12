import Mathlib
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.Spectral.CapSpectralFunctionLaw
import SphereLib.Internal.Spectral.CapCumulantAsymptotic

/-!
# Spectral functions of a cap

For the cap `θ ≤ Θ`, write `σ = λ(1-λ)` for each eigenvalue `λ` of each order-`m` block, counting the orders `±m`
twice.  Every continuous function of `σ`, weighted by `σ`, summed over all blocks and divided by `L log L`, tends to
`(sin Θ/π²) ∫₀¹ g(t(1-t)) dt`.  The count, the variance and the Rényi entropies are special cases.  A second
consequence concerns the number of points of the determinantal process in the cap: its fourth cumulant,
`Σ σ(1 - 6σ)`, is `o(L log L)`, so the count is Gaussian at the scale of its variance.  Both results cover caps up to
the hemisphere.
-/

namespace SphereLib.Slepian

/-- **Spectral functions of a cap** `0 < Θ ≤ π/2`: `Σ σ g(σ) / (L log L) → (sin Θ/π²) ∫₀¹ g(t(1-t)) dt` for every `g`
continuous on `[0, 1/4]`, with `σ = λ(1-λ)` over all eigenvalues of all order blocks. -/
theorem capSpectral_law :
    ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
  ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 4)) →
    let σ : ℕ → ℕ → (ℕ → ℝ) := fun L m i =>
      if h : i < L + 1 - m then
        (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩ *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩)
      else 0
    let blockSum : ℕ → ℕ → ℝ := fun L m => ∑ i ∈ Finset.range (L + 1 - m), σ L m i * g (σ L m i)
    Filter.Tendsto (fun L : ℕ => (blockSum L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockSum L m) / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2 * ∫ t in (0 : ℝ)..1, g (t * (1 - t)))) :=
  SphereLib.Internal.Spectral.CapSpectralFunctionLaw.main

/-- **The fourth cumulant of the cap count is small**: `Σ σ(1 - 6σ) / (L log L) → 0` for `0 < Θ ≤ π/2`. -/
theorem capCount_cumulant4 :
    ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
  let σ : ℕ → ℕ → (ℕ → ℝ) := fun L m i =>
    if h : i < L + 1 - m then
      (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩ *
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩)
    else 0
  let κ₄ : ℕ → ℕ → ℝ := fun L m => ∑ i ∈ Finset.range (L + 1 - m), (σ L m i - 6 * σ L m i ^ 2)
  Filter.Tendsto (fun L : ℕ => (κ₄ L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, κ₄ L m) / (L * Real.log L)) Filter.atTop (nhds 0) :=
  SphereLib.Internal.Spectral.CapCumulantAsymptotic.main

end SphereLib.Slepian
