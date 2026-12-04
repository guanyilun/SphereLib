import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3ESDefs
import SphereLib.Internal.Service.lean_service.H3ES_es_model
import SphereLib.Internal.Service.lean_service.H3ES_es_even
import SphereLib.Internal.Service.lean_service.H3ES_es_odd
import SphereLib.Internal.Service.lean_service.H3ES_es_assemble
open SphereLib.Internal.Service.lean_service.T3Defs
open SphereLib.Internal.Service.lean_service.H3ESDefs

/-! node H3ES assembled -/

namespace SphereLib.Internal.Service.lean_service.H3ES

theorem es_model : esModel := SphereLib.Internal.Service.lean_service.H3ES_es_model.main

theorem es_even : esEven := SphereLib.Internal.Service.lean_service.H3ES_es_even.main

theorem es_odd : esOdd := SphereLib.Internal.Service.lean_service.H3ES_es_odd.main

theorem es_assemble : esModel → esEven → esOdd →
    t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B := SphereLib.Internal.Service.lean_service.H3ES_es_assemble.main

theorem main :
    t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B :=
  es_assemble es_model es_even es_odd


end SphereLib.Internal.Service.lean_service.H3ES
