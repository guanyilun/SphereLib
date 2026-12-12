import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.EquatorInitialEstimate.Defs
import SphereLib.Internal.CapLaw.EquatorInitialEstimate.EquatorialPhaseModel
import SphereLib.Internal.CapLaw.EquatorInitialEstimate.EvenDegreeEquatorEstimate
import SphereLib.Internal.CapLaw.EquatorInitialEstimate.OddDegreeEquatorEstimate
import SphereLib.Internal.CapLaw.EquatorInitialEstimate.EquatorInitialConclusion
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.EquatorInitialEstimate.Defs

/-! node H3ES assembled -/

namespace SphereLib.Internal.CapLaw.EquatorInitialEstimate

theorem es_model : esModel := SphereLib.Internal.CapLaw.EquatorInitialEstimate.EquatorialPhaseModel.main

theorem es_even : esEven := SphereLib.Internal.CapLaw.EquatorInitialEstimate.EvenDegreeEquatorEstimate.main

theorem es_odd : esOdd := SphereLib.Internal.CapLaw.EquatorInitialEstimate.OddDegreeEquatorEstimate.main

theorem es_assemble : esModel → esEven → esOdd →
    t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B := SphereLib.Internal.CapLaw.EquatorInitialEstimate.EquatorInitialConclusion.main

theorem main :
    t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B :=
  es_assemble es_model es_even es_odd


end SphereLib.Internal.CapLaw.EquatorInitialEstimate
