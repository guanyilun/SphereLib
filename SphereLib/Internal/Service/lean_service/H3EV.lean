import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T3Defs
import SphereLib.Internal.Service.lean_service.H3EVDefs
import SphereLib.Internal.Service.lean_service.H3EV_ev_t_derivative
import SphereLib.Internal.Service.lean_service.H3EV_ev_parity
import SphereLib.Internal.Service.lean_service.H3EV_ev_value
import SphereLib.Internal.Service.lean_service.H3EV_ev_normalize
import SphereLib.Internal.Service.lean_service.H3EV_ev_derivative_relation
import SphereLib.Internal.Service.lean_service.H3EV_ev_assemble
open SphereLib.Internal.Service.lean_service.T3Defs
open SphereLib.Internal.Service.lean_service.H3EVDefs

/-! node H3EV assembled -/

namespace SphereLib.Internal.Service.lean_service.H3EV

theorem ev_t_derivative : ∀ l m : ℕ, m ≤ l →
    t3u l m (Real.pi / 2) = SphereLib.Slepian.assocLegendreN l m 0 ∧
      deriv (t3u l m) (Real.pi / 2) = -deriv (SphereLib.Slepian.assocLegendreN l m) 0 := SphereLib.Internal.Service.lean_service.H3EV_ev_t_derivative.main

theorem ev_parity : ∀ (l m : ℕ) (x : ℝ), m ≤ l →
    SphereLib.Slepian.assocLegendreN l m (-x) = (-1 : ℝ) ^ (l - m) * SphereLib.Slepian.assocLegendreN l m x := SphereLib.Internal.Service.lean_service.H3EV_ev_parity.main

theorem ev_value : evValue := SphereLib.Internal.Service.lean_service.H3EV_ev_value.main

theorem ev_normalize : evValue → ∀ l m : ℕ, m ≤ l → Even (l - m) →
    SphereLib.Slepian.assocLegendreN l m 0 =
      (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt (t3k l * t3binom ((l + m) / 2) * t3binom ((l - m) / 2)) := SphereLib.Internal.Service.lean_service.H3EV_ev_normalize.main

theorem ev_derivative_relation : evValue → ∀ l m : ℕ, m ≤ l → ¬ Even (l - m) →
    deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
      Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
        SphereLib.Slepian.assocLegendreN (l - 1) m 0 := SphereLib.Internal.Service.lean_service.H3EV_ev_derivative_relation.main

theorem ev_assemble :
    (∀ l m : ℕ, m ≤ l →
      t3u l m (Real.pi / 2) = SphereLib.Slepian.assocLegendreN l m 0 ∧
        deriv (t3u l m) (Real.pi / 2) = -deriv (SphereLib.Slepian.assocLegendreN l m) 0) →
    (∀ (l m : ℕ) (x : ℝ), m ≤ l →
      SphereLib.Slepian.assocLegendreN l m (-x) = (-1 : ℝ) ^ (l - m) * SphereLib.Slepian.assocLegendreN l m x) →
    (∀ l m : ℕ, m ≤ l → Even (l - m) →
      SphereLib.Slepian.assocLegendreN l m 0 =
        (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt (t3k l * t3binom ((l + m) / 2) * t3binom ((l - m) / 2))) →
    (∀ l m : ℕ, m ≤ l → ¬ Even (l - m) →
      deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
        Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
          SphereLib.Slepian.assocLegendreN (l - 1) m 0) →
    t3eqData := SphereLib.Internal.Service.lean_service.H3EV_ev_assemble.main

theorem main : t3eqData :=
  ev_assemble ev_t_derivative ev_parity (ev_normalize ev_value) (ev_derivative_relation ev_value)


end SphereLib.Internal.Service.lean_service.H3EV
