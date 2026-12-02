import Mathlib

/-!
# Kernels on intervals: cyclic moments, Hilbert–Schmidt norms and form bounds

Operators with square-integrable kernels, handled through their kernels only (Mathlib has no Schatten classes).  For a
kernel `X` on `s × t`:

* `cycMoment n s t X` is `tr((X*X)^n)` written as a cyclic `2n`-fold integral;
* `hsNormSq s t X` is the squared Hilbert–Schmidt norm `∫∫ X²`, and `IsHS s t X` says `X ∈ L²(s × t)`;
* `FormBound s t X c` says `|∫∫ f X g| ≤ c ‖f‖ ‖g‖` for all square-integrable `f` on `s` and `g` on `t`: the operator
  norm, without operators.
-/

namespace SphereLib.Analysis

open MeasureTheory

/-- `tr((X*X)^n)` for the kernel `X` on `s × t`: `∫ ∏ᵢ X(xᵢ, yᵢ) X(xᵢ, yᵢ₊₁)` over `sⁿ × tⁿ`, indices mod `n`. -/
noncomputable def cycMoment (n : ℕ) (s t : Set ℝ) (X : ℝ → ℝ → ℝ) : ℝ :=
  ∫ w in (Set.pi Set.univ (fun _ : Fin n => s)) ×ˢ (Set.pi Set.univ (fun _ : Fin n => t)),
    ∏ i : Fin n, X (w.1 i) (w.2 i) * X (w.1 i) (w.2 (finRotate n i))

/-- The squared Hilbert–Schmidt norm of the kernel `X` on `s × t`. -/
noncomputable def hsNormSq (s t : Set ℝ) (X : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in s ×ˢ t, X p.1 p.2 ^ 2

/-- `X` is a Hilbert–Schmidt kernel on `s × t`: square integrable there. -/
def IsHS (s t : Set ℝ) (X : ℝ → ℝ → ℝ) : Prop :=
  MemLp (fun p : ℝ × ℝ => X p.1 p.2) 2 (volume.restrict (s ×ˢ t))

/-- The bilinear form of `X` is bounded by `c`: `|∫∫ f X g| ≤ c ‖f‖₂ ‖g‖₂`. -/
def FormBound (s t : Set ℝ) (X : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, MemLp f 2 (volume.restrict s) → MemLp g 2 (volume.restrict t) →
    |∫ p in s ×ˢ t, f p.1 * X p.1 p.2 * g p.2| ≤
      c * Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ y in t, g y ^ 2)

end SphereLib.Analysis
