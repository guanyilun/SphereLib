import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Internal.Spin.SpinEigenfunctionRecurrence.SpinEigenfunctionRecurrenceFormula

/-! node IEXP3 assembled -/

namespace SphereLib.Internal.Spin.SpinEigenfunctionRecurrence

theorem whole : ∀ (s L : ℕ) (m : ℤ) (b : ℝ) (n : ℕ) (θ : ℝ), SphereLib.Slepian.spinStart s m ≤ n → n ≤ L → 0 < θ → θ < Real.pi →
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  (-((n : ℝ) * (n + 1)) * (b - Real.cos θ) * SphereLib.Slepian.spinFun s m n θ +
      Real.sin θ * deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ -
      (L : ℝ) * (L + 2) * Real.cos θ * SphereLib.Slepian.spinFun s m n θ =
    (if n = 0 then 0 else off (n - 1) * SphereLib.Slepian.spinFun s m (n - 1) θ) + diag n * SphereLib.Slepian.spinFun s m n θ +
      off n * SphereLib.Slepian.spinFun s m (n + 1) θ) := SphereLib.Internal.Spin.SpinEigenfunctionRecurrence.SpinEigenfunctionRecurrenceFormula.main

theorem main : ∀ (s L : ℕ) (m : ℤ) (b : ℝ) (n : ℕ) (θ : ℝ), SphereLib.Slepian.spinStart s m ≤ n → n ≤ L → 0 < θ → θ < Real.pi →
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  (-((n : ℝ) * (n + 1)) * (b - Real.cos θ) * SphereLib.Slepian.spinFun s m n θ +
      Real.sin θ * deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ -
      (L : ℝ) * (L + 2) * Real.cos θ * SphereLib.Slepian.spinFun s m n θ =
    (if n = 0 then 0 else off (n - 1) * SphereLib.Slepian.spinFun s m (n - 1) θ) + diag n * SphereLib.Slepian.spinFun s m n θ +
      off n * SphereLib.Slepian.spinFun s m (n + 1) θ) := whole


end SphereLib.Internal.Spin.SpinEigenfunctionRecurrence
