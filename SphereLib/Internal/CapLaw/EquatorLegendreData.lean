import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.EquatorLegendreData.Defs
import SphereLib.Internal.CapLaw.EquatorLegendreData.EquatorialDerivativeTransfer
import SphereLib.Internal.CapLaw.EquatorLegendreData.LegendreParityIdentity
import SphereLib.Internal.CapLaw.EquatorLegendreData.LegendreEquatorValueFormula
import SphereLib.Internal.CapLaw.EquatorLegendreData.EvenDegreeValueFormula
import SphereLib.Internal.CapLaw.EquatorLegendreData.OddDegreeDerivativeFormula
import SphereLib.Internal.CapLaw.EquatorLegendreData.EquatorialDataConclusion
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.EquatorLegendreData.Defs

/-! node H3EV assembled -/

namespace SphereLib.Internal.CapLaw.EquatorLegendreData

theorem ev_t_derivative : ∀ l m : ℕ, m ≤ l →
    t3u l m (Real.pi / 2) = SphereLib.Slepian.assocLegendreN l m 0 ∧
      deriv (t3u l m) (Real.pi / 2) = -deriv (SphereLib.Slepian.assocLegendreN l m) 0 := SphereLib.Internal.CapLaw.EquatorLegendreData.EquatorialDerivativeTransfer.main

theorem ev_parity : ∀ (l m : ℕ) (x : ℝ), m ≤ l →
    SphereLib.Slepian.assocLegendreN l m (-x) = (-1 : ℝ) ^ (l - m) * SphereLib.Slepian.assocLegendreN l m x := SphereLib.Internal.CapLaw.EquatorLegendreData.LegendreParityIdentity.main

theorem ev_value : evValue := SphereLib.Internal.CapLaw.EquatorLegendreData.LegendreEquatorValueFormula.main

theorem ev_normalize : evValue → ∀ l m : ℕ, m ≤ l → Even (l - m) →
    SphereLib.Slepian.assocLegendreN l m 0 =
      (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt (t3k l * t3binom ((l + m) / 2) * t3binom ((l - m) / 2)) := SphereLib.Internal.CapLaw.EquatorLegendreData.EvenDegreeValueFormula.main

theorem ev_derivative_relation : evValue → ∀ l m : ℕ, m ≤ l → ¬ Even (l - m) →
    deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
      Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
        SphereLib.Slepian.assocLegendreN (l - 1) m 0 := SphereLib.Internal.CapLaw.EquatorLegendreData.OddDegreeDerivativeFormula.main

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
    t3eqData := SphereLib.Internal.CapLaw.EquatorLegendreData.EquatorialDataConclusion.main

theorem main : t3eqData :=
  ev_assemble ev_t_derivative ev_parity (ev_normalize ev_value) (ev_derivative_relation ev_value)


end SphereLib.Internal.CapLaw.EquatorLegendreData
