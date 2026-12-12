import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.SeparatedSpectrumMomentSplit.SeparatedSpectrumMomentDecomposition

/-! node GAPSPLIT assembled -/

namespace SphereLib.Internal.Interval.SeparatedSpectrumMomentSplit

theorem whole : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ n : ℕ, 1 ≤ n → ∀ η > 0, ∀ᶠ N : ℕ in Filter.atTop,
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  let h : ℕ := ⌊c * N⌋₊ - 1
  let H : Matrix (Fin h) (Fin h) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  |((A - A * A) ^ n).trace - 2 * p * ((H * H.transpose) ^ n).trace| ≤ η * Real.log N := SphereLib.Internal.Interval.SeparatedSpectrumMomentSplit.SeparatedSpectrumMomentDecomposition.main

theorem main : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ n : ℕ, 1 ≤ n → ∀ η > 0, ∀ᶠ N : ℕ in Filter.atTop,
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  let h : ℕ := ⌊c * N⌋₊ - 1
  let H : Matrix (Fin h) (Fin h) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  |((A - A * A) ^ n).trace - 2 * p * ((H * H.transpose) ^ n).trace| ≤ η * Real.log N := whole


end SphereLib.Internal.Interval.SeparatedSpectrumMomentSplit
