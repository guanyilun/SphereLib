import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.SeparatedSpectrumCountLaw.SeparatedSpectrumCountConclusion

/-! node GAPLAW assembled -/

namespace SphereLib.Internal.Interval.SeparatedSpectrumCountLaw

theorem whole : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → Filter.Tendsto (fun N : ℕ =>
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  (((A.charpoly.roots.filter (fun x => ε < x ∧ x < 1 - ε)).card : ℝ) / Real.log N))
    Filter.atTop (nhds (2 * p / Real.pi ^ 2 * Real.log ((1 - ε) / ε))) := SphereLib.Internal.Interval.SeparatedSpectrumCountLaw.SeparatedSpectrumCountConclusion.main

theorem main : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → Filter.Tendsto (fun N : ℕ =>
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  (((A.charpoly.roots.filter (fun x => ε < x ∧ x < 1 - ε)).card : ℝ) / Real.log N))
    Filter.atTop (nhds (2 * p / Real.pi ^ 2 * Real.log ((1 - ε) / ε))) := whole


end SphereLib.Internal.Interval.SeparatedSpectrumCountLaw
