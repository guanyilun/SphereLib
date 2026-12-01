import Mathlib
import SphereLib.Wigner.ThreeJ

/-!
# Wigner small-d functions (integer angular momenta)

`d^l_{m'm}(β) = ⟨l m'| exp(-iβ J_y) |l m⟩`, in the convention of Varshalovich, Moskalev and Khersonskii (1988, ch. 4),
which is also that of the `symbolic_lens` lensing code: `d^1_{10}(β) = -sin β / √2`.  Wigner's explicit sum,

  d^l_{m'm}(β) = √((l+m')! (l-m')! (l+m)! (l-m)!) Σ_s (-1)^(m'-m+s) cos(β/2)^(2l+m-m'-2s) sin(β/2)^(m'-m+2s)
                   / [(l+m-s)! s! (m'-m+s)! (l-m'-s)!],

with the conventions of `ThreeJ.lean`: a factorial of a negative integer is `0` in the prefactor and its reciprocal
is `0` in the sum, so the function vanishes unless `|m'|, |m| ≤ l`, and the sum may run over `0 ≤ s ≤ 2l` (where a
term survives, both exponents are nonnegative).  The definition and the identities stated about it are checked
numerically against sympy's `Rotation.d` in the riemann project's note `note/spherelib_wigner.org`.
-/

namespace SphereLib.Wigner

/-- The Wigner small-d function `d^l_{m'm}(β)` by Wigner's explicit sum. -/
noncomputable def smallD (l : ℕ) (m' m : ℤ) (β : ℝ) : ℝ :=
  Real.sqrt ((facZ (l + m') * facZ (l - m') * facZ (l + m) * facZ (l - m) : ℚ) : ℝ) *
    ∑ s ∈ Finset.range (2 * l + 1),
      (-1 : ℝ) ^ (m' - m + s).natAbs *
        ((invFacZ (l + m - s) * invFacZ s * invFacZ (m' - m + s) * invFacZ (l - m' - s) : ℚ) : ℝ) *
        Real.cos (β / 2) ^ (2 * (l : ℤ) + m - m' - 2 * s).toNat * Real.sin (β / 2) ^ (m' - m + 2 * s).toNat

/-- The coefficient `α_l = √((l² - m'²)(l² - m²)) / l` of the three-term recursion in `l`. -/
noncomputable def smallDAlpha (l : ℕ) (m' m : ℤ) : ℝ :=
  Real.sqrt (((l : ℝ) ^ 2 - (m' : ℝ) ^ 2) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) / l

end SphereLib.Wigner
