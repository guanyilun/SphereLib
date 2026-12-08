import Mathlib
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.Service.lean_service.RENYI2

/-!
# The Rényi-2 entropy of a cap

A polar cap's concentration operator splits by azimuthal order `m` into blocks with eigenvalues `λ` in `[0, 1]`.
Each eigenvalue contributes the Rényi-2 entropy `-log(λ² + (1-λ)²)` of the two-outcome distribution `(λ, 1-λ)`: zero
for a well-concentrated or a well-excluded mode, `log 2` at `λ = 1/2`.  Summed over all orders (order `m ≥ 1` twice,
for `±m`), the total grows like `L log L` with the coefficient `sin Θ / 4`, proportional to the boundary length
`2π sin Θ`, as for the entanglement entropy of free fermions.  Only modes in the plunge region contribute at leading
order.  The proof covers caps up to the hemisphere.
-/

namespace SphereLib.Slepian

/-- **The Rényi-2 entropy law for a cap** `0 < Θ ≤ π/2`: the summed entropy `-log(λ² + (1-λ)²)` over the cap
blocks' eigenvalues, divided by `L log L`, tends to `sin Θ / 4`. -/
theorem capRenyi2_law :
    ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    let blockRenyi : ℕ → ℕ → ℝ := fun L m =>
      ∑ i, -Real.log ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i ^ 2 +
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) ^ 2)
    Filter.Tendsto (fun L : ℕ => (blockRenyi L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockRenyi L m) / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / 4)) :=
  SphereLib.Internal.Service.lean_service.RENYI2.main

end SphereLib.Slepian
