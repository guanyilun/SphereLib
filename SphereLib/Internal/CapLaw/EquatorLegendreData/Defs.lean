import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! definitions of blueprint H3EV -/

namespace SphereLib.Internal.CapLaw.EquatorLegendreData.Defs

/-- `P_l^{(m)}(0)` in closed form, for `l - m` even. -/
def evValue : Prop :=
  ∀ l m : ℕ, m ≤ l → Even (l - m) →
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval 0 =
      (-1 : ℝ) ^ ((l - m) / 2) * ((l + m).factorial : ℝ) /
        (2 ^ l * (((l - m) / 2).factorial : ℝ) * (((l + m) / 2).factorial : ℝ))


end SphereLib.Internal.CapLaw.EquatorLegendreData.Defs
