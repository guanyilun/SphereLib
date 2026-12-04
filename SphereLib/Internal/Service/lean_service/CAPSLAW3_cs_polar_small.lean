import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.CAPSLAW3Defs
import SphereLib.Internal.Service.lean_service.CAPSLAW3_cs_union_T1
open Matrix
open SphereLib.Internal.Service.lean_service.CAPSLAW3Defs

/-! leaf CAPSLAW3_cs_polar_small of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.Service.lean_service.CAPSLAW3_cs_polar_small

theorem main (Θ : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      SphereLib.Internal.Service.lean_service.CAPSLAW3Defs.csT L 1 {p | p.1 ≤ Θ} ≤ C * (L * Real.log L) := by
  have hπ : Θ < Real.pi :=
    lt_of_le_of_lt hΘ' (div_lt_self Real.pi_pos (by norm_num : (1:ℝ) < 2))
  exact Exists.imp (fun C hC => hC.2)
    (SphereLib.Internal.Service.lean_service.CAPSLAW3_cs_union_T1.polar_bound Θ hΘ hπ)


end SphereLib.Internal.Service.lean_service.CAPSLAW3_cs_polar_small
