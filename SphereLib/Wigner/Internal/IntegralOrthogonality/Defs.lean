import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating

/-! Internal: machine-found (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner

/-! Definitions used by the proof of `IntegralOrthogonality`. -/

namespace SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-- The ODE of `d^l_{m'm}` on `(0, π)`: `(sin β d')' / sin β - (m² + m'² - 2 m m' cos β) / sin² β · d = -l(l+1) d`. -/
def woODE : Prop :=
  ∀ (l : ℕ) (m' m : ℤ), ∀ β ∈ Set.Ioo (0 : ℝ) Real.pi,
    deriv (fun b => Real.sin b * deriv (fun c => smallD l m' m c) b) β / Real.sin β -
        ((m : ℝ) ^ 2 + (m' : ℝ) ^ 2 - 2 * m * m' * Real.cos β) / Real.sin β ^ 2 * smallD l m' m β =
      -((l : ℝ) * (l + 1)) * smallD l m' m β

/-- `β ↦ d^l_{m'm}(β)` is `C²`. -/
def woSmooth : Prop := ∀ (l : ℕ) (m' m : ℤ), ContDiff ℝ 2 (fun β => smallD l m' m β)

/-- Sturm–Liouville orthogonality with weight `sin` on `[0, π]`. -/
def woSturm : Prop :=
  ∀ (f g V : ℝ → ℝ) (lf lg : ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g → lf ≠ lg →
    (∀ β ∈ Set.Ioo (0 : ℝ) Real.pi, deriv (fun b => Real.sin b * deriv f b) β = (V β - lf * Real.sin β) * f β) →
    (∀ β ∈ Set.Ioo (0 : ℝ) Real.pi, deriv (fun b => Real.sin b * deriv g b) β = (V β - lg * Real.sin β) * g β) →
    (∫ β in (0 : ℝ)..Real.pi, f β * g β * Real.sin β) = 0

/-- At the lowest degree `l₀ = max(|m'|, |m|)` Wigner's sum has one term. -/
def woBaseForm : Prop :=
  ∀ (m' m : ℤ), ∃ p q : ℕ, p + q = 2 * (max |m'| |m|).toNat ∧ ∀ β : ℝ,
    smallD (max |m'| |m|).toNat m' m β ^ 2 =
      ((2 * (max |m'| |m|).toNat).factorial : ℝ) / ((p.factorial : ℝ) * (q.factorial : ℝ)) *
        Real.cos (β / 2) ^ (2 * p) * Real.sin (β / 2) ^ (2 * q)

/-- A Beta integral in half-angle form. -/
def woBeta : Prop :=
  ∀ p q : ℕ, (∫ β in (0 : ℝ)..Real.pi, Real.cos (β / 2) ^ (2 * p) * Real.sin (β / 2) ^ (2 * q) * Real.sin β) =
    2 * (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ)

/-- The three-term recursion (the queue entry ``Recursion``, word for word). -/
def woRecursion : Prop :=
  ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), 1 ≤ l → |m'| ≤ l → |m| ≤ l →
    smallDAlpha (l + 1) m' m * smallD (l + 1) m' m β =
      (2 * l + 1) * (Real.cos β - m' * m / (l * (l + 1))) * smallD l m' m β - smallDAlpha l m' m * smallD (l - 1) m' m β

/-- Different degrees are orthogonal. -/
def woOrthDiff : Prop :=
  ∀ (l l' : ℕ) (m' m : ℤ), l ≠ l' →
    (∫ β in (0 : ℝ)..Real.pi, smallD l m' m β * smallD l' m' m β * Real.sin β) = 0

/-- `(2l+1) N_l` is constant in `l ≥ l₀`, where `N_l = ∫ (d^l)² sin`. -/
def woNormStep : Prop :=
  ∀ (l : ℕ) (m' m : ℤ), max |m'| |m| ≤ (l : ℤ) →
    (2 * (l : ℝ) + 3) * (∫ β in (0 : ℝ)..Real.pi, smallD (l + 1) m' m β ^ 2 * Real.sin β) =
      (2 * (l : ℝ) + 1) * ∫ β in (0 : ℝ)..Real.pi, smallD l m' m β ^ 2 * Real.sin β


end SphereLib.Wigner.Internal.IntegralOrthogonality.Defs
