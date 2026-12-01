import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Internal.lean_service.T3Defs
import SphereLib.Internal.lean_service.H3WEDefs
import SphereLib.Internal.lean_service.H3WE_we_domain
import SphereLib.Internal.lean_service.H3WE_we_energy_deriv
import SphereLib.Internal.lean_service.H3WE_we_gronwall
import SphereLib.Internal.lean_service.H3WE_we_initial
import SphereLib.Internal.lean_service.H3WE_we_assemble

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3WEDefs

/-! node H3WE assembled -/

namespace SphereLib.Internal.lean_service.H3WE

theorem we_domain : weDomain := SphereLib.Internal.lean_service.H3WE_we_domain.main

theorem we_energy_deriv : weEnergyDeriv := SphereLib.Internal.lean_service.H3WE_we_energy_deriv.main

theorem we_gronwall : weGronwall := SphereLib.Internal.lean_service.H3WE_we_gronwall.main

theorem we_initial : weInitial := SphereLib.Internal.lean_service.H3WE_we_initial.main

theorem we_assemble : weDomain → weEnergyDeriv → weGronwall → weInitial →
    t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B := SphereLib.Internal.lean_service.H3WE_we_assemble.main

theorem main :
    t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B :=
  we_assemble we_domain we_energy_deriv we_gronwall we_initial


end SphereLib.Internal.lean_service.H3WE
