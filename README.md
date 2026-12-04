# SphereLib

Lean 4 results about functions on the sphere, built on Mathlib: Legendre polynomials, Wigner 3j symbols and small-d
functions, and the concentration (Slepian) operator on a spherical cap.  Started 2026-11-30.

The main theorem is the **plunge law for spherical caps** (`SphereLib.Slepian.capPlunge_law`): for band limit `L`, a
polar cap of radius `0 < Θ < π` and `0 < ε < 1/2`, the number of eigenvalues of the concentration operator in
`(ε, 1-ε)` satisfies `N / (L log L) → (2/π²) sin Θ log((1-ε)/ε)`.  `SphereLib.Slepian.sphere_plunge_law` states the same law for the
concentration operator itself: the Gram matrix `capGram` of all spherical harmonics of degree at most `L` over the cap.

Every theorem here is checked by Lean; `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

## Contents

| module | what it proves |
|---|---|
| `Legendre.Basic`, `Recurrence` | facts about Mathlib's shifted Legendre polynomials; the three-term recurrence |
| `Legendre.Orthogonality`, `Norm` | `∫₀¹ xᵏ P̃ₙ = 0` for `k < n`; `∫₀¹ P̃ₙ² = 1/(2n+1)` |
| `Wigner.ThreeJ` | the 3j symbol for integer angular momenta, by Racah's formula |
| `Wigner.Swap`, `Cyclic`, `Flip` | column swap and cyclic permutation; flipping all `m` |
| `Wigner.SpecialValues` | `(j j 0; m -m 0) = (-1)^(j-m)/√(2j+1)` |
| `Wigner.SmallD` | the small-d functions `d^l_{m'm}(β)` (Varshalovich convention, `d^1_{10} = -sin β/√2`) |
| `Wigner.SmallDSymmetry`, `SmallDValues` | index swap and negation, angle negation, the supplementary angle; values at `β = 0, π` |
| `Wigner.SmallDGenerating` | `d^l_{m'm}` as a coefficient of `(c X + s)^(l+m) (-s X + c)^(l-m)` |
| `Wigner.SmallDOrthogonality` | orthonormal rows; the three-term recursion in `l`; `∫₀^π d^l d^{l'} sin β = 2δ/(2l+1)` |
| `Wigner.SmallDLegendre` | `d^l_00(β) = P_l(cos β)`; `d^l_m0` as a normalized associated Legendre function |
| `Analysis.MomentsToCount` | the method of moments on `[0,1]`: weighted moments to a count on `(ε, 1-ε)`, uniformly |
| `Spectral.ThresholdShift` | eigenvalue counts under a Hilbert–Schmidt perturbation |
| `Slepian.CapBlocks` | the band-limited cap concentration operator, block by azimuthal order |
| `Slepian.Threshold`, `VarianceCount` | the plunge threshold; plunge count bounded by `tr(A - A²)` |
| `Slepian.CapPlungeHypotheses`, `CapPlungeLaw` | the fixed-cap plunge law `N/(L log L) → (2/π²) sin Θ log((1-ε)/ε)`, from four named analytic inputs |
| `Slepian.CapPlungeLawAnalytic` | three of the inputs proved: eigenvalues in `[0,1]`, the total variance law, the bulk variance law; the plunge law from the bulk count law alone, and from the bulk moment laws |
| `Analysis.KernelForms` | cyclic moments, Hilbert–Schmidt norms and form bounds of integral kernels |
| `Slepian.CapKernel`, `BulkCountInputs` | the block kernel; the sinc model, its moments, and the two analytic inputs `CapComparison`, `ModelLaw` |
| `Slepian.PlungeLaw` | **the plunge law for every cap** (`capPlunge_law`), its ingredients, and every spectral function `σ g(σ)` of `σ = λ(1-λ)` per bulk block (`spectral_block_law`) |
| `Slepian.SphereOperator` | the spherical harmonics, the cap concentration operator `capGram`, and `sphere_plunge_law` |
| `Slepian.GeneralVariance` | towards general regions: the addition theorem for the harmonics (`addition_theorem`); `∫ K_L(t)² (1 - t) dt = (L+1)/(8π²)` (`kernel_moment`); the variance `tr(G - G²)` of the concentration operator of any measurable region as a crossing integral of the squared kernel (`variance_eq_crossing`); the cap variance law over the full harmonic basis, `tr(G - G²)/(L log L) → sin Θ/π²` (`cap_variance_law`); and the variance law `tr(G - G²)/(L log L) → c sin Θ/π²` for any region whose crossing functional is within `M ∫ g(t)(1-t) dt` of `c` times a cap's (`general_variance_law`).  That comparison is a hypothesis here, not proved for any class of regions |
| `Slepian.Zones`, `SpinBlocks` | definitions for zones (bands between two caps) and for spin-weighted fields on a cap |
| `Slepian.ZonePlungeLaw` | **the plunge law for every zone** `0 < Θ₁ < θ < Θ₂ < π` (`zonePlunge_law`): `N / (L log L) → (2/π²)(sin Θ₁ + sin Θ₂) log((1-ε)/ε)`, the two boundary circles adding |
| `Slepian.SpinPlungeLaw` | **the plunge law for spin-`s` fields on every cap** `0 < Θ < π` (`spinPlunge_law`): `N / (L log L) → (2/π²) sin Θ log((1-ε)/ε)` for every `s`, the scalar law; neighbouring spins interlace block by block, so their counts differ by `O(L)` |
| `Slepian.RegionShells`, `RegionCells` | definitions for general regions: region Gram matrices and their moments, degree multipliers and dyadic shell weights, the crossing bound `crossingBound Ω P` and the cell condition `cellCondition`, the two geometric hypotheses of the general plunge law |
| `Slepian.CrossingBounds` | the crossing bound with the perimeter as `P`: for every cap `0 < Θ < π` with `P = 2π sin Θ` (`cap_crossingBound`), and for every simple spherical polygon with `P` the sum of its edge lengths (`polygon_crossingBound`) |
| `Slepian.SeparatedCaps` | for finitely many caps at pairwise distance at least `δ`, `0 < δ < π`, every moment `tr((G - G²)ⁿ)` of the union is the sum of the caps' moments up to `o(L log L)` (`separatedCaps_moment_add`) |
| `Analysis.IntervalPlungeLaw` | **the plunge law for `p` disjoint intervals** (`intervalPlunge_law`): the discrete sinc kernel restricted to the integers of `p` intervals of length proportional to `N` has `(2p/π²) log((1-ε)/ε) log N + o(log N)` eigenvalues in `(ε, 1-ε)`, half a Landau–Widom logarithm per edge |
| `Slepian.Internal`, `Analysis.Internal`, `Wigner.Internal` | machine-found proofs behind the public statements, organized by topic; `PROVENANCE.md` maps each module to its origin |

## Build

```sh
lake exe cache get   # Mathlib's prebuilt files
lake build
```

Lean `v4.36.0-rc2`, Mathlib `v4.36.0-rc2` (see `lean-toolchain`, `lakefile.toml`).

## How it is written

Statements are written by hand.  Many proofs were found by language-model agents and accepted only after Lean
checked them and the whole library still built.

## License

Copyright 2026 Yilun Guan.  Licensed under the Apache License 2.0, the license of Mathlib (see `LICENSE`).
