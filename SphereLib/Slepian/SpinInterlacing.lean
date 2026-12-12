import Mathlib
import SphereLib.Slepian.SpinBlocks
import SphereLib.Spectral.ThresholdShift
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity
import SphereLib.Internal.Spin.AdjacentSpinSpectraDisjoint
import SphereLib.Internal.Spin.SpinBlockInterlacingBound

/-!
# Spin blocks of neighbouring spin weights interlace

For spin weight `s`, cap angle `Θ`, band limit `L` and order `m`, `spinBlock s Θ L m` is the cap concentration block
of spin-weighted harmonics.  Three results compare spin `s` with spin `s - 1`.

* The tridiagonal matrix `J` below is the spin-weighted analogue of the prolate operator of spin zero.  Its
  eigenvectors do not vanish at the cap boundary: the expansion in spin functions is nonzero at `θ = Θ`
  (`spinCommuting_boundary_ne_zero`).
* The blocks of spins `s` and `s - 1` never share an eigenvalue (`spinBlocks_no_common_eigenvalue`).
* Eigenvalue counts above any threshold therefore differ by at most one for every cap angle, as soon as they do for
  one angle (`spinBlocks_interlace_of_one_angle`): the eigenvalues move continuously with `Θ` and cannot cross.  The
  base case, a single angle where the counts differ by at most one, is a hypothesis here.
-/

namespace SphereLib.Slepian

/-- Eigenvectors of the tridiagonal matrix `J` have a nonzero boundary value. -/
theorem spinCommuting_boundary_ne_zero :
    ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (χ : ℂ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ),
  0 < Θ → Θ < Real.pi → v ≠ 0 →
  let b := Real.cos Θ
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  let J : Matrix (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) ℂ :=
    fun i j =>
      let n := SphereLib.Slepian.spinStart s m + i.val
      let k := SphereLib.Slepian.spinStart s m + j.val
      ((if k = n then diag n else if k = n + 1 then off n else if n = k + 1 then off k else 0 : ℝ) : ℂ)
  J.mulVec v = χ • v →
  (∑ i, v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) Θ : ℂ)) ≠ 0 :=
  SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity.main

/-- The blocks of spin weights `s` and `s - 1` (same `Θ`, `L`, `m`) have no common eigenvalue. -/
theorem spinBlocks_no_common_eigenvalue :
    ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (μ : ℂ)
  (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
  (w : Fin (L + 1 - SphereLib.Slepian.spinStart (s - 1) m) → ℂ),
  1 ≤ s → 0 < Θ → Θ < Real.pi → v ≠ 0 → w ≠ 0 →
  (SphereLib.Slepian.spinBlock s Θ L m).mulVec v = μ • v →
  (SphereLib.Slepian.spinBlock (s - 1) Θ L m).mulVec w = μ • w → False :=
  SphereLib.Internal.Spin.AdjacentSpinSpectraDisjoint.main

/-- If the eigenvalue counts above every threshold of spins `s` and `s - 1` differ by at most one at one cap angle,
they do so at every cap angle. -/
theorem spinBlocks_interlace_of_one_angle :
    ∀ (s L : ℕ) (m : ℤ), 1 ≤ s →
  let N : ℕ → ℝ → ℝ → ℤ := fun k Θ x =>
    ((Finset.univ.filter (fun i => x < (SphereLib.Slepian.spinBlock_isHermitian k Θ L m).eigenvalues i)).card : ℤ)
  (∃ Θ₀ : ℝ, 0 < Θ₀ ∧ Θ₀ < Real.pi ∧ ∀ x : ℝ, |N s Θ₀ x - N (s - 1) Θ₀ x| ≤ 1) →
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ x : ℝ, |N s Θ x - N (s - 1) Θ x| ≤ 1 :=
  SphereLib.Internal.Spin.SpinBlockInterlacingBound.main

end SphereLib.Slepian
