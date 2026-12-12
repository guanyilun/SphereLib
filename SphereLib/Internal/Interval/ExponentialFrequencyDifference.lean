import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.ExponentialFrequencyDifference.FrequencyDifferenceKernelFormula

/-! node ECFD2 assembled -/

namespace SphereLib.Internal.Interval.ExponentialFrequencyDifference

theorem whole : ∀ (W : ℝ) (n M N : ℕ), 1 ≤ n → 0 ≤ W →
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let H : Matrix (Fin M) (Fin N) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  let D : ℕ → ℝ → ℂ := fun R δ => ∑ u ∈ Finset.range R,
    Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * δ : ℝ))
  ((((H * H.transpose) ^ n).trace : ℝ) : ℂ) =
    ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
      ∏ i : Fin n, D M (w.1 i - w.2 ((finRotate n).symm i)) * D N (w.1 i - w.2 i) := SphereLib.Internal.Interval.ExponentialFrequencyDifference.FrequencyDifferenceKernelFormula.main

theorem main : ∀ (W : ℝ) (n M N : ℕ), 1 ≤ n → 0 ≤ W →
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let H : Matrix (Fin M) (Fin N) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  let D : ℕ → ℝ → ℂ := fun R δ => ∑ u ∈ Finset.range R,
    Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * δ : ℝ))
  ((((H * H.transpose) ^ n).trace : ℝ) : ℂ) =
    ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
      ∏ i : Fin n, D M (w.1 i - w.2 ((finRotate n).symm i)) * D N (w.1 i - w.2 i) := whole


end SphereLib.Internal.Interval.ExponentialFrequencyDifference
