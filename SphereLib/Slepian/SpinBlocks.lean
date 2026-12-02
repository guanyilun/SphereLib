import Mathlib
import SphereLib.Wigner.SmallD

/-!
# Spin-weighted cap concentration, block by block

A spin-`s` field band-limited to degree `L` is a combination of the spin-weighted harmonics
`ₛY_lm(θ, φ) ∝ d^l_{m,-s}(θ) e^{imφ}` with `max(|m|, s) ≤ l ≤ L`.  Concentration on the polar cap `θ ≤ Θ` commutes
with rotations about the pole, so it splits by the order `m`; block `m` is the Gram matrix on `[0, Θ]` (measure
`sin θ dθ`) of the functions `√((2l+1)/2) d^l_{m,-s}`, which are orthonormal on `[0, π]`.  Unlike spin 0, the blocks for
`m` and `-m` differ when `s ≠ 0`, so the plunge count sums over every `m` from `-L` to `L`.
-/

namespace SphereLib.Slepian

/-- The normalized `θ`-part of the spin-`s` harmonic of degree `l` and order `m`: `√((2l+1)/2) d^l_{m,-s}(θ)`. -/
noncomputable def spinFun (s : ℕ) (m : ℤ) (l : ℕ) (θ : ℝ) : ℝ :=
  Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m (-(s : ℤ)) θ

/-- The lowest degree in the block: `max(|m|, s)`. -/
def spinStart (s : ℕ) (m : ℤ) : ℕ := max m.natAbs s

/-- Block `m` of the spin-`s` concentration operator on the cap of radius `Θ` with band limit `L`
(indices `l = spinStart s m + i`). -/
noncomputable def spinBlock (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) :
    Matrix (Fin (L + 1 - spinStart s m)) (Fin (L + 1 - spinStart s m)) ℂ :=
  fun i j => ((∫ θ in (0 : ℝ)..Θ,
    spinFun s m (spinStart s m + i) θ * spinFun s m (spinStart s m + j) θ * Real.sin θ : ℝ) : ℂ)

theorem spinBlock_isHermitian (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) : (spinBlock s Θ L m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, spinBlock, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  ring

/-- Eigenvalues of spin block `m` in the plunge region `(ε, 1 - ε)`. -/
noncomputable def spinBlockPlunge (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (ε : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => ε < (spinBlock_isHermitian s Θ L m).eigenvalues i ∧
    (spinBlock_isHermitian s Θ L m).eigenvalues i < 1 - ε)).card

/-- The plunge count of the spin-`s` cap concentration operator: blocks `m = -L..L`. -/
noncomputable def spinPlungeCount (s : ℕ) (Θ : ℝ) (L : ℕ) (ε : ℝ) : ℕ :=
  ∑ m ∈ Finset.Icc (-(L : ℤ)) L, spinBlockPlunge s Θ L m ε

end SphereLib.Slepian
