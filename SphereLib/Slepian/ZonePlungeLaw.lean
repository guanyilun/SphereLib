import Mathlib
import SphereLib.Slepian.Zones
import SphereLib.Slepian.Internal.Zones.PlungeLaw

/-!
# The plunge law for zones

A zone is the band `Θ₁ < θ < Θ₂` between two polar caps (`SphereLib.Slepian.Zones`).  Its concentration operator splits
by azimuthal order into blocks, each the difference of two cap blocks.  The plunge law holds with the two boundary
circles adding: `N / (L log L) → (2/π²)(sin Θ₁ + sin Θ₂) log((1-ε)/ε)`.  The proof bounds the zone's spectral moments by
the two caps' moments plus a coupling term, sums over orders, and converts moments to a count.
-/

namespace SphereLib.Slepian

/-- **The plunge law for every zone** `0 < Θ₁ < θ < Θ₂ < π`. -/
theorem zonePlunge_law : ∀ Θ₁ Θ₂ ε : ℝ, 0 < Θ₁ → Θ₁ < Θ₂ → Θ₂ < Real.pi → 0 < ε → ε < 1 / 2 →
  Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.zonePlungeCount Θ₁ Θ₂ L ε : ℝ) / (L * Real.log L))
    Filter.atTop
    (nhds (2 / Real.pi ^ 2 * (Real.sin Θ₁ + Real.sin Θ₂) * Real.log ((1 - ε) / ε))) :=
  SphereLib.Slepian.Internal.Zones.PlungeLaw.main

end SphereLib.Slepian
