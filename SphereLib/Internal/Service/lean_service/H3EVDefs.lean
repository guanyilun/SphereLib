import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
open SphereLib.Internal.Service.lean_service.T3Defs

/-! definitions of blueprint H3EV -/

namespace SphereLib.Internal.Service.lean_service.H3EVDefs

/-- `P_l^{(m)}(0)` in closed form, for `l - m` even. -/
def evValue : Prop :=
  ∀ l m : ℕ, m ≤ l → Even (l - m) →
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval 0 =
      (-1 : ℝ) ^ ((l - m) / 2) * ((l + m).factorial : ℝ) /
        (2 ^ l * (((l - m) / 2).factorial : ℝ) * (((l + m) / 2).factorial : ℝ))


end SphereLib.Internal.Service.lean_service.H3EVDefs
