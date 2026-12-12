import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.KernelCollarMassComparison.Defs
import SphereLib.Internal.CapLaw.KernelCollarMassComparison.ModelKernelBounds
import SphereLib.Internal.CapLaw.KernelCollarMassComparison.CollarIntegralMajorants
import SphereLib.Internal.CapLaw.KernelCollarMassComparison.PointwiseKernelComparison
import SphereLib.Internal.CapLaw.KernelCollarMassComparison.CollarMassComparison
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.KernelCollarMassComparison.Defs

/-! node H3CE assembled -/

namespace SphereLib.Internal.CapLaw.KernelCollarMassComparison

theorem ce_model_bounds : ceModelBounds := SphereLib.Internal.CapLaw.KernelCollarMassComparison.ModelKernelBounds.main

theorem ce_dominating : ceDominating := SphereLib.Internal.CapLaw.KernelCollarMassComparison.CollarIntegralMajorants.main

theorem ce_pointwise : cePointwise := SphereLib.Internal.CapLaw.KernelCollarMassComparison.PointwiseKernelComparison.main

theorem ce_assemble : ceModelBounds → ceDominating → cePointwise →
    t3Kcont → ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3core Θ δ d B) → (∃ B > 0, t3shell Θ δ d B) →
    ∃ B > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
      |t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d) -
        t3mass (t3model (t3k L) (t3q L m)) (Θ - d) Θ Θ (Θ + d)| ≤ B := SphereLib.Internal.CapLaw.KernelCollarMassComparison.CollarMassComparison.main

theorem main :
    t3Kcont → ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3core Θ δ d B) → (∃ B > 0, t3shell Θ δ d B) →
    ∃ B > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
      |t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d) -
        t3mass (t3model (t3k L) (t3q L m)) (Θ - d) Θ Θ (Θ + d)| ≤ B :=
  ce_assemble ce_model_bounds ce_dominating ce_pointwise


end SphereLib.Internal.CapLaw.KernelCollarMassComparison
