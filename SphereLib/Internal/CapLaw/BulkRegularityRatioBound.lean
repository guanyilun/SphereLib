import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioFormula
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioDerivativeBounds
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioBounds
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioSmoothness
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.BulkRegularityConclusion
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs

/-! node H3CR assembled -/

namespace SphereLib.Internal.CapLaw.BulkRegularityRatioBound

theorem cr_ratio : crRatio := SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioFormula.main

theorem cr_derivs : crDerivs := SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioDerivativeBounds.main

theorem cr_bounds : crBounds := SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioBounds.main

theorem cr_smooth : crSmooth := SphereLib.Internal.CapLaw.BulkRegularityRatioBound.RegularityRatioSmoothness.main

theorem cr_assemble : crRatio → crDerivs → crBounds → crSmooth →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B := SphereLib.Internal.CapLaw.BulkRegularityRatioBound.BulkRegularityConclusion.main

theorem main :
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B :=
  cr_assemble cr_ratio cr_derivs cr_bounds cr_smooth


end SphereLib.Internal.CapLaw.BulkRegularityRatioBound
