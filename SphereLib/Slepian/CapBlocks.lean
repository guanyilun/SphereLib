import Mathlib

/-!
# The band-limited concentration operator on a spherical cap, by azimuthal blocks

For band limit `L` and a polar cap of angular radius `Θ`, the concentration operator restricted to spherical
harmonics of degree `≤ L` splits by azimuthal order `m`: in the basis `Y_lm`, `l = m..L`, its block is the Gram matrix

  `D_{L,m}[i,j] = ∫_{cos Θ}^{1} P̄_{m+i}^m(x) P̄_{m+j}^m(x) dx`,

where `P̄_l^m` is the associated Legendre function normalized by `∫_{-1}^{1} (P̄_l^m)² = 1` (so that
`Y_lm(θ, φ) = P̄_l^m(cos θ) e^{imφ} / √(2π)`).  The blocks for `m` and `-m` coincide.  The plunge count is the
number of eigenvalues in `(ε, 1-ε)`, summed over `m = -L..L`.

These definitions were checked numerically against an independent recurrence implementation (the project's
`bin/slepian/cap_plunge.py`): the normalized functions agree up to the Condon–Shortley sign (which cancels in the
Gram matrix), and all block eigenvalues for `L = 12`, `Θ = 40°` agree to `1e-14`.

That this block sum is the plunge count of the operator on `L²(S²)` (the decomposition by `e^{imφ}`) is a separate
statement, not proved here.
-/

namespace SphereLib.Slepian

open Polynomial

/-- The Legendre polynomial `P_l` on `[-1, 1]`, from Mathlib's shifted one: `P_l(x) = P̃_l((1 - x)/2)`. -/
noncomputable def legendrePoly (l : ℕ) : ℝ[X] :=
  ((shiftedLegendre l).map (Int.castRingHom ℝ)).comp (C (1 / 2 : ℝ) * (1 - X))

/-- The associated Legendre function `P̄_l^m`, normalized so that `∫_{-1}^{1} (P̄_l^m)² = 1` (no Condon–Shortley
sign): `√((2l+1)/2 · (l-m)!/(l+m)!) · (1 - x²)^{m/2} · (d/dx)^m P_l(x)`. -/
noncomputable def assocLegendreN (l m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((2 * l + 1) / 2 * ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ)) *
    (1 - x ^ 2) ^ ((m : ℝ) / 2) * (derivative^[m] (legendrePoly l)).eval x

/-- The block of azimuthal order `m` of the cap concentration operator with band limit `L` (indices `l = m + i`). -/
noncomputable def capBlock (Θ : ℝ) (L m : ℕ) : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ :=
  fun i j => ((∫ x in Real.cos Θ..1, assocLegendreN (m + i) m x * assocLegendreN (m + j) m x : ℝ) : ℂ)

theorem capBlock_isHermitian (Θ : ℝ) (L m : ℕ) : (capBlock Θ L m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, capBlock, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  exact mul_comm _ _

/-- Eigenvalues of the block of order `m` in the plunge region `(ε, 1 - ε)`. -/
noncomputable def blockPlunge (Θ : ℝ) (L m : ℕ) (ε : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => ε < (capBlock_isHermitian Θ L m).eigenvalues i ∧
    (capBlock_isHermitian Θ L m).eigenvalues i < 1 - ε)).card

/-- The block's variance `Re tr (D - D²)`. -/
noncomputable def blockVariance (Θ : ℝ) (L m : ℕ) : ℝ :=
  (Matrix.trace (capBlock Θ L m - capBlock Θ L m * capBlock Θ L m)).re

/-- The plunge count of the cap concentration operator with band limit `L`: blocks `m = -L..L`. -/
noncomputable def plungeCount (Θ : ℝ) (L : ℕ) (ε : ℝ) : ℕ :=
  blockPlunge Θ L 0 ε + 2 * ∑ m ∈ Finset.Icc 1 L, blockPlunge Θ L m ε

/-- The total variance `Re tr (D - D²)` of the cap concentration operator with band limit `L`. -/
noncomputable def totalVariance (Θ : ℝ) (L : ℕ) : ℝ :=
  blockVariance Θ L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockVariance Θ L m

end SphereLib.Slepian
