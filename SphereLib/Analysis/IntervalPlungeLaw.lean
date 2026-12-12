import Mathlib
import SphereLib.Internal.Interval.SeparatedSpectrumCountLaw

/-!
# The plunge law for a union of intervals

The discrete time–frequency concentration problem: the matrix `A` of the sinc kernel `sin(2πWd)/(πd)` (`2W` on the
diagonal) restricted to the integers of `p` disjoint intervals `[aᵢN, bᵢN)` at fixed relative positions.  Its
eigenvalues lie in `[0, 1]`, and the number of them in the plunge region `(ε, 1-ε)` is
`(2p/π²) log((1-ε)/ε) log N + o(log N)`: each of the `2p` edges contributes half of one Landau–Widom logarithm, and
the edges do not interact at leading order.  The proof splits the edges apart (a Hilbert–Schmidt bound on the coupling),
compares each edge with the half-line model, computes the model's moments of `A - A²`, and counts by the method of
moments; the eigenvalues are the roots of the characteristic polynomial with multiplicity.
-/

namespace SphereLib.Analysis

/-- **The plunge law for `p` disjoint intervals** (Theorem A): the count of eigenvalues in `(ε, 1-ε)`, divided by
`log N`, tends to `(2p/π²) log((1-ε)/ε)`. -/
theorem intervalPlunge_law :
  ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
    (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → Filter.Tendsto (fun N : ℕ =>
    let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
    let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
    let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
    (((A.charpoly.roots.filter (fun x => ε < x ∧ x < 1 - ε)).card : ℝ) / Real.log N))
      Filter.atTop (nhds (2 * p / Real.pi ^ 2 * Real.log ((1 - ε) / ε))) :=
  SphereLib.Internal.Interval.SeparatedSpectrumCountLaw.main

end SphereLib.Analysis
