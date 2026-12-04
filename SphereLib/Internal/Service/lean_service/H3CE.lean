import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3CEDefs
import SphereLib.Internal.Service.lean_service.H3CE_ce_model_bounds
import SphereLib.Internal.Service.lean_service.H3CE_ce_dominating
import SphereLib.Internal.Service.lean_service.H3CE_ce_pointwise
import SphereLib.Internal.Service.lean_service.H3CE_ce_assemble
open SphereLib.Internal.Service.lean_service.T3Defs
open SphereLib.Internal.Service.lean_service.H3CEDefs

/-! node H3CE assembled -/

namespace SphereLib.Internal.Service.lean_service.H3CE

theorem ce_model_bounds : ceModelBounds := SphereLib.Internal.Service.lean_service.H3CE_ce_model_bounds.main

theorem ce_dominating : ceDominating := SphereLib.Internal.Service.lean_service.H3CE_ce_dominating.main

theorem ce_pointwise : cePointwise := SphereLib.Internal.Service.lean_service.H3CE_ce_pointwise.main

theorem ce_assemble : ceModelBounds → ceDominating → cePointwise →
    t3Kcont → ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3core Θ δ d B) → (∃ B > 0, t3shell Θ δ d B) →
    ∃ B > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
      |t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d) -
        t3mass (t3model (t3k L) (t3q L m)) (Θ - d) Θ Θ (Θ + d)| ≤ B := SphereLib.Internal.Service.lean_service.H3CE_ce_assemble.main

theorem main :
    t3Kcont → ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3core Θ δ d B) → (∃ B > 0, t3shell Θ δ d B) →
    ∃ B > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
      |t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d) -
        t3mass (t3model (t3k L) (t3q L m)) (Θ - d) Θ Θ (Θ + d)| ≤ B :=
  ce_assemble ce_model_bounds ce_dominating ce_pointwise


end SphereLib.Internal.Service.lean_service.H3CE
