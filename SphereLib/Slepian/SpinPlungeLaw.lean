import Mathlib
import SphereLib.Slepian.SpinBlocks
import SphereLib.Slepian.Internal.SpinBlocks.PlungeLaw

/-!
# The plunge law for spin-weighted fields on a cap

For every spin `s`, the spin-`s` concentration operator on the polar cap `θ ≤ Θ` (`SphereLib.Slepian.SpinBlocks`) has
`N / (L log L) → (2/π²) sin Θ log((1-ε)/ε)` eigenvalues in the plunge region `(ε, 1-ε)`: the same law as for scalar
fields.  The proof compares neighbouring spins block by block.  The blocks of spin `k` and `k - 1` are concentration
problems on one polynomial space with weights whose ratio is monotone, so min–max makes their spectra interlace and
their plunge counts differ by at most 2 in each block.  Summed over the `2L + 1` blocks this is `O(L)`, below the
`L log L` scale, and the scalar law (spin 0) carries over.
-/

namespace SphereLib.Slepian

/-- **The plunge law for spin-`s` fields on every cap** `0 < Θ < π`. -/
theorem spinPlunge_law : ∀ (s : ℕ) (Θ ε : ℝ), 0 < Θ → Θ < Real.pi → 0 < ε → ε < 1 / 2 →
  Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.spinPlungeCount s Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
    (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) :=
  SphereLib.Slepian.Internal.SpinBlocks.PlungeLaw.main

end SphereLib.Slepian
