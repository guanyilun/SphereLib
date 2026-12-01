import Mathlib

/-!
# Wigner 3j symbols (integer angular momenta)

Racah's formula, for integer `j₁ j₂ j₃` (spherical harmonics need no half-integers) and integer `m`:

  (j₁ j₂ j₃; m₁ m₂ m₃) = δ(m₁+m₂+m₃, 0) (-1)^(j₁-j₂-m₃) √(Δ(j₁ j₂ j₃) M) S,

with the triangle coefficient `Δ = (j₁+j₂-j₃)! (j₁-j₂+j₃)! (-j₁+j₂+j₃)! / (j₁+j₂+j₃+1)!`, the product
`M = (j₁+m₁)! (j₁-m₁)! (j₂+m₂)! (j₂-m₂)! (j₃+m₃)! (j₃-m₃)!`, and the alternating Racah sum

  S = Σ_k (-1)^k / [k! (j₃-j₂+k+m₁)! (j₃-j₁+k-m₂)! (j₁+j₂-j₃-k)! (j₁-k-m₁)! (j₂-k+m₂)!].

A factorial of a negative integer is taken as `0` in `Δ` and `M`, and its reciprocal as `0` in `S`; so the symbol
vanishes outside the triangle and `|mᵢ| ≤ jᵢ` without separate conditions, and the sum may run over
`0 ≤ k ≤ j₁ + j₂ + j₃`.  The rational parts are computable (`#eval`), which is how the definition is checked
against an independent implementation (sympy's `wigner_3j`).
-/

namespace SphereLib.Wigner

/-- `z!` for `z ≥ 0`, and `0` for `z < 0`. -/
def facZ (z : ℤ) : ℚ := if z < 0 then 0 else (z.toNat.factorial : ℚ)

/-- `1 / z!` for `z ≥ 0`, and `0` for `z < 0`. -/
def invFacZ (z : ℤ) : ℚ := if z < 0 then 0 else 1 / (z.toNat.factorial : ℚ)

/-- The triangle coefficient `Δ(a b c)`; zero when the triangle condition fails. -/
def triangleCoeff (a b c : ℤ) : ℚ :=
  facZ (a + b - c) * facZ (a - b + c) * facZ (-a + b + c) / facZ (a + b + c + 1)

/-- The product of the six factorials `(jᵢ ± mᵢ)!`; zero when some `|mᵢ| > jᵢ`. -/
def mFactor (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ) : ℚ :=
  facZ (j₁ + m₁) * facZ (j₁ - m₁) * facZ (j₂ + m₂) * facZ (j₂ - m₂) * facZ (j₃ + m₃) * facZ (j₃ - m₃)

/-- The alternating Racah sum `S`. -/
def racahSum (j₁ j₂ j₃ : ℕ) (m₁ m₂ : ℤ) : ℚ :=
  ∑ k ∈ Finset.range (j₁ + j₂ + j₃ + 1),
    (-1 : ℚ) ^ k * (invFacZ k * invFacZ ((j₃ : ℤ) - j₂ + k + m₁) * invFacZ ((j₃ : ℤ) - j₁ + k - m₂) *
      invFacZ ((j₁ : ℤ) + j₂ - j₃ - k) * invFacZ ((j₁ : ℤ) - k - m₁) * invFacZ ((j₂ : ℤ) - k + m₂))

/-- The Wigner 3j symbol `(j₁ j₂ j₃; m₁ m₂ m₃)`. -/
noncomputable def threeJ (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ) : ℝ :=
  if m₁ + m₂ + m₃ = 0 then
    (-1 : ℝ) ^ ((j₁ : ℤ) - j₂ - m₃).natAbs *
      Real.sqrt ((triangleCoeff j₁ j₂ j₃ * mFactor j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) : ℝ) * (racahSum j₁ j₂ j₃ m₁ m₂ : ℝ)
  else 0

/-- The signed square `sign · (3j)²` as a rational, computable: used only to check the definition against an
independent implementation. -/
def threeJSignedSq (j₁ j₂ j₃ : ℕ) (m₁ m₂ m₃ : ℤ) : ℚ :=
  if m₁ + m₂ + m₃ = 0 then
    (-1 : ℚ) ^ ((j₁ : ℤ) - j₂ - m₃).natAbs * triangleCoeff j₁ j₂ j₃ * mFactor j₁ j₂ j₃ m₁ m₂ m₃ *
      racahSum j₁ j₂ j₃ m₁ m₂ * |racahSum j₁ j₂ j₃ m₁ m₂|
  else 0

end SphereLib.Wigner
