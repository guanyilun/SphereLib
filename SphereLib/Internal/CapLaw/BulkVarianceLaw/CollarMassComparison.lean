import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.KernelCollarMassComparison
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! leaf T3_t3_collar_error of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.BulkVarianceLaw.CollarMassComparison

theorem main : t3Kcont → ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3core Θ δ d B) → (∃ B > 0, t3shell Θ δ d B) →
    ∃ B > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
      |t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d) -
        t3mass (t3model (t3k L) (t3q L m)) (Θ - d) Θ Θ (Θ + d)| ≤ B
  := SphereLib.Internal.CapLaw.KernelCollarMassComparison.main


end SphereLib.Internal.CapLaw.BulkVarianceLaw.CollarMassComparison
