import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.SeparatedSpectrumMomentLaw.SeparatedSpectrumMomentConvergence

/-! node GAPMOM assembled -/

namespace SphereLib.Internal.Interval.SeparatedSpectrumMomentLaw

theorem whole : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ n : ℕ, 1 ≤ n → ∀ η > 0, ∀ᶠ N : ℕ in Filter.atTop,
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  |((A - A * A) ^ n).trace / Real.log N - 2 * p * SphereLib.Slepian.symMomentConstant n| ≤ η := SphereLib.Internal.Interval.SeparatedSpectrumMomentLaw.SeparatedSpectrumMomentConvergence.main

theorem main : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ n : ℕ, 1 ≤ n → ∀ η > 0, ∀ᶠ N : ℕ in Filter.atTop,
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  |((A - A * A) ^ n).trace / Real.log N - 2 * p * SphereLib.Slepian.symMomentConstant n| ≤ η := whole


end SphereLib.Internal.Interval.SeparatedSpectrumMomentLaw
