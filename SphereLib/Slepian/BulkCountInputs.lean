import Mathlib
import SphereLib.Slepian.CapPlungeHypotheses

/-!
# The bulk count law, reduced to two analytic inputs (Stage B)

The bulk count law H1 follows from the moments of `D - D²` over a block (`BulkSymMomentLaw`): the count of eigenvalues
in `(ε, 1-ε)` depends only on `λ(1-λ)`.  Those moments are, in turn, the traces `tr((X*X)^n)` of the block's crossing
operator, and they reduce to two inputs, stated here as propositions so that the assembly can be checked now and the
inputs proved separately:

* `CapComparison Θ`: the block moments differ from the moments of the one-cut model by `o(log L)`, uniformly over the
  bulk (the Christoffel–Darboux kernel against its collar model, in Hilbert–Schmidt norm);
* `ModelLaw`: the moments of the model kernel `sin(u+v)/(π(u+v))` on `(0,R₁)×(0,R₂)` grow like
  `B(n,n) log R / (2π²)` (no sphere, no `L`).

The plan and the numerical checks are in the riemann project's `analysis/slepian/plunge.org`.
-/

namespace SphereLib.Slepian

/-- The model kernel `sin(u+v)/(π(u+v))`, with its limit `1/π` at `u + v = 0`. -/
noncomputable def sincKernel (u v : ℝ) : ℝ :=
  if u + v = 0 then 1 / Real.pi else Real.sin (u + v) / (Real.pi * (u + v))

/-- `tr((Y*Y)^n)` for the operator `Y` from `L²(0,R₂)` to `L²(0,R₁)` with kernel `sincKernel`, written as a cyclic
`2n`-fold integral. -/
noncomputable def modelMoment (n : ℕ) (R₁ R₂ : ℝ) : ℝ :=
  ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) R₁)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) R₂)),
    ∏ i : Fin n, sincKernel (w.1 i) (w.2 i) * sincKernel (w.1 i) (w.2 (finRotate n i))

/-- `Σ (λ(1-λ))^n` over the eigenvalues of block `m`: `tr((D - D²)^n)`. -/
noncomputable def symMoment (Θ : ℝ) (L m n : ℕ) : ℝ :=
  ∑ i, ((capBlock_isHermitian Θ L m).eigenvalues i * (1 - (capBlock_isHermitian Θ L m).eigenvalues i)) ^ n

/-- The limiting coefficient `B(n,n)/(2π²) = (1/(2π²)) ∫₀¹ (t(1-t))^(n-1) dt`. -/
noncomputable def symMomentConstant (n : ℕ) : ℝ :=
  1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ (n - 1)

/-- The bulk moment laws for `D - D²`, uniformly over the bulk orders. -/
def BulkSymMomentLaw (Θ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
    |symMoment Θ L m n / Real.log L - symMomentConstant n| ≤ η

/-- The model input: `modelMoment n R₁ R₂ / log R → symMomentConstant n`, uniformly when `R₁, R₂` stay within a fixed
factor of `R`. -/
def ModelLaw : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : ℝ, 1 ≤ A → ∀ η > 0, ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ R₁ R₂ : ℝ,
    R / A ≤ R₁ → R₁ ≤ A * R → R / A ≤ R₂ → R₂ ≤ A * R →
      |modelMoment n R₁ R₂ / Real.log R - symMomentConstant n| ≤ η

/-- The comparison input: the block moments are the model's, with sizes comparable to `L`, up to `o(log L)`. -/
def CapComparison (Θ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ δ > 0, ∃ A : ℝ, 1 ≤ A ∧ ∃ R₁ R₂ : ℕ → ℕ → ℝ,
    (∀ L m : ℕ, (L : ℝ) / A ≤ R₁ L m ∧ R₁ L m ≤ A * L ∧ (L : ℝ) / A ≤ R₂ L m ∧ R₂ L m ≤ A * L) ∧
    ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
      |symMoment Θ L m n - modelMoment n (R₁ L m) (R₂ L m)| ≤ η * Real.log L

end SphereLib.Slepian
