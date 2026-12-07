import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Service.lean_service.CAPREGMOM_whole
open Matrix

/-! node CAPREGMOM assembled -/

namespace SphereLib.Internal.Service.lean_service.CAPREGMOM

theorem whole : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ n : ℕ, 1 ≤ n →
  Filter.Tendsto
    (fun L : ℕ => SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L n / (L * Real.log L))
    Filter.atTop (nhds (2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n)) := SphereLib.Internal.Service.lean_service.CAPREGMOM_whole.main

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ n : ℕ, 1 ≤ n →
  Filter.Tendsto
    (fun L : ℕ => SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L n / (L * Real.log L))
    Filter.atTop (nhds (2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n)) := whole


end SphereLib.Internal.Service.lean_service.CAPREGMOM
