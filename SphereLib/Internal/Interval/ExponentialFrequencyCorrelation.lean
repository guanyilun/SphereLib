import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.ExponentialFrequencyCorrelation.FrequencyCorrelationKernelIdentity

/-! node ECFC assembled -/

namespace SphereLib.Internal.Interval.ExponentialFrequencyCorrelation

theorem whole : ∀ (W : ℝ) (n M N : ℕ), 0 < W → 1 ≤ n →
  let D : ℕ → ℝ → ℂ := fun R δ => ∫ t in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((t * δ : ℝ) : ℂ))
  ((SphereLib.Slepian.modelMoment n (2 * Real.pi * W * M) (2 * Real.pi * W * N) : ℝ) : ℂ) =
    ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
      ∏ i : Fin n, D M (w.1 i - w.2 ((finRotate n).symm i)) * D N (w.1 i - w.2 i) := SphereLib.Internal.Interval.ExponentialFrequencyCorrelation.FrequencyCorrelationKernelIdentity.main

theorem main : ∀ (W : ℝ) (n M N : ℕ), 0 < W → 1 ≤ n →
  let D : ℕ → ℝ → ℂ := fun R δ => ∫ t in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((t * δ : ℝ) : ℂ))
  ((SphereLib.Slepian.modelMoment n (2 * Real.pi * W * M) (2 * Real.pi * W * N) : ℝ) : ℂ) =
    ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
      ∏ i : Fin n, D M (w.1 i - w.2 ((finRotate n).symm i)) * D N (w.1 i - w.2 i) := whole


end SphereLib.Internal.Interval.ExponentialFrequencyCorrelation
