import Mathlib
import SphereLib.Wigner.Internal.Unitarity.Proof
import SphereLib.Wigner.Internal.Recursion.Proof
import SphereLib.Wigner.Internal.IntegralOrthogonality

/-!
# Orthogonality and recursion of the Wigner small-d functions

* `smallD_orthonormal`: for fixed `l` and `β`, the rows of the matrix `d^l(β)` are orthonormal (the matrix is
  orthogonal), so `∑_m d^l_{m'm}(β) d^l_{m''m}(β) = δ_{m'm''}`.
* `smallD_recursion`: the three-term recursion in `l` at fixed `m', m`.
* `smallD_integral_orthogonal`: `∫₀^π d^l_{m'm} d^{l'}_{m'm} sin β dβ = 2/(2l+1) δ_{ll'}`.

The proofs were found by the riemann project's formalization service (2026-12-01) and checked by Lean; they are kept
as found in `SphereLib.Wigner.Internal`.
-/

namespace SphereLib.Wigner

/-- The rows of `d^l(β)` are orthonormal. -/
theorem smallD_orthonormal : ∀ (l : ℕ) (m' m'' : ℤ) (β : ℝ), |m'| ≤ l → |m''| ≤ l → ∑ m ∈ Finset.Icc (-(l : ℤ)) l, smallD l m' m β * smallD l m'' m β = if m' = m'' then 1 else 0 :=
  Internal.Unitarity.Proof.main

/-- The three-term recursion in `l`. -/
theorem smallD_recursion : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), 1 ≤ l → |m'| ≤ l → |m| ≤ l → smallDAlpha (l + 1) m' m * smallD (l + 1) m' m β = (2 * l + 1) * (Real.cos β - m' * m / (l * (l + 1))) * smallD l m' m β - smallDAlpha l m' m * smallD (l - 1) m' m β :=
  Internal.Recursion.Proof.main

/-- Orthogonality in `l` of `d^l_{m'm}` against the weight `sin β` on `[0, π]`. -/
theorem smallD_integral_orthogonal : ∀ (l l' : ℕ) (m' m : ℤ), |m'| ≤ (l : ℤ) → |m| ≤ (l : ℤ) → |m'| ≤ (l' : ℤ) → |m| ≤ (l' : ℤ) →
  (∫ β in (0 : ℝ)..Real.pi, smallD l m' m β * smallD l' m' m β * Real.sin β) =
    if l = l' then 2 / (2 * (l : ℝ) + 1) else 0 :=
  Internal.IntegralOrthogonality.main

end SphereLib.Wigner
