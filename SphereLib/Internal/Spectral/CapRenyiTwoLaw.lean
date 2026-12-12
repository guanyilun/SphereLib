import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.Spectral.CapRenyiTwoLaw.CapRenyiTwoConclusion

/-! node RENYI2 assembled -/

namespace SphereLib.Internal.Spectral.CapRenyiTwoLaw

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    let blockRenyi : ℕ → ℕ → ℝ := fun L m =>
      ∑ i, -Real.log ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i ^ 2 +
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) ^ 2)
    Filter.Tendsto (fun L : ℕ => (blockRenyi L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockRenyi L m) / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / 4)) := by first | exact SphereLib.Internal.Spectral.CapRenyiTwoLaw.CapRenyiTwoConclusion.main | (apply SphereLib.Internal.Spectral.CapRenyiTwoLaw.CapRenyiTwoConclusion.main <;> assumption)

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    let blockRenyi : ℕ → ℕ → ℝ := fun L m =>
      ∑ i, -Real.log ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i ^ 2 +
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) ^ 2)
    Filter.Tendsto (fun L : ℕ => (blockRenyi L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockRenyi L m) / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / 4)) := whole


end SphereLib.Internal.Spectral.CapRenyiTwoLaw
