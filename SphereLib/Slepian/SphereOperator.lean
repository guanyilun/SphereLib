import Mathlib
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.Internal.SphereOperator.Proof

/-!
# The concentration operator on the sphere

The plunge law in `SphereLib.Slepian.PlungeLaw` is stated for `plungeCount`, which counts eigenvalues of the order-`m`
blocks `capBlock`.  This file states it for the concentration operator itself: the Gram matrix of all `(L+1)²`
spherical harmonics of degree at most `L` over the polar cap `θ ≤ Θ`, with the area element `sin θ dθ dφ`.

The harmonics are `Y_{lm}(θ, φ) = P̄_l^{|m|}(cos θ) e^{imφ} / √(2π)`, indexed by `l ≤ L` and `m = -l, …, l`, with
`P̄_l^m = assocLegendreN l m` normalized on `[-1, 1]`.  They are orthonormal on the sphere (`capGram_pi`), and the
eigenvalue count of the cap Gram matrix in `(ε, 1 - ε)` is `plungeCount` (`capGram_count`), so the plunge law holds
for it (`sphere_plunge_law`).
-/

namespace SphereLib.Slepian

/-- Index set of the spherical harmonics of degree at most `L`: pairs `(l, k)` with `k < 2l + 1`, `m = k - l`. -/
abbrev HarmonicIndex (L : ℕ) := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)

/-- The spherical harmonic `Y_{lm}(θ, φ) = P̄_l^{|m|}(cos θ) e^{imφ} / √(2π)`, `m = k - l`. -/
noncomputable def sphericalHarmonic {L : ℕ} (a : HarmonicIndex L) (θ φ : ℝ) : ℂ :=
  let l : ℕ := a.1
  let m : ℤ := (a.2 : ℤ) - (l : ℤ)
  (assocLegendreN l m.natAbs (Real.cos θ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) /
    (Real.sqrt (2 * Real.pi) : ℂ)

/-- The concentration operator of the polar cap `θ ≤ Θ` on the harmonics of degree at most `L`, as their Gram matrix
`∫_0^Θ ∫_0^{2π} Y_a conj(Y_b) sin θ dφ dθ`. -/
noncomputable def capGram (Θ : ℝ) (L : ℕ) : Matrix (HarmonicIndex L) (HarmonicIndex L) ℂ :=
  fun a b => ∫ θ in (0 : ℝ)..Θ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    sphericalHarmonic a θ φ * star (sphericalHarmonic b θ φ) * (Real.sin θ : ℂ)

/-- The harmonics are orthonormal on the whole sphere. -/
theorem capGram_pi (L : ℕ) : capGram Real.pi L = 1 :=
  (SphereLib.Slepian.Internal.SphereOperator.Proof.main 0 0 L).1

/-- The cap concentration operator is Hermitian. -/
theorem capGram_isHermitian (Θ : ℝ) (L : ℕ) : (capGram Θ L).IsHermitian :=
  (SphereLib.Slepian.Internal.SphereOperator.Proof.main Θ 0 L).2.choose

/-- Its number of eigenvalues in `(ε, 1 - ε)` is `plungeCount`. -/
theorem capGram_count (Θ ε : ℝ) (L : ℕ) :
    (Finset.univ.filter (fun i => ε < (capGram_isHermitian Θ L).eigenvalues i ∧
      (capGram_isHermitian Θ L).eigenvalues i < 1 - ε)).card = plungeCount Θ L ε :=
  (SphereLib.Slepian.Internal.SphereOperator.Proof.main Θ ε L).2.choose_spec

/-- **The plunge law for the concentration operator on the sphere.**  For every cap `0 < Θ < π` and threshold
`0 < ε < 1/2`, the number of eigenvalues of the cap concentration operator on harmonics of degree at most `L` that
lie in `(ε, 1 - ε)`, divided by `L log L`, tends to `(2/π²) sin Θ log((1-ε)/ε)`. -/
theorem sphere_plunge_law (Θ ε : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Filter.Tendsto (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (capGram_isHermitian Θ L).eigenvalues i ∧
      (capGram_isHermitian Θ L).eigenvalues i < 1 - ε)).card : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) := by
  simp_rw [capGram_count]
  exact capPlunge_law Θ ε hΘ hΘπ hε hε'

end SphereLib.Slepian
