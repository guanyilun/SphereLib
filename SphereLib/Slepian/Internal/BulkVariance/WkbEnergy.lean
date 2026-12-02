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
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs
import SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Domain
import SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.EnergyDeriv
import SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Gronwall
import SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Initial
import SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs

/-! `BulkVariance.WkbEnergy`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbEnergy

theorem we_domain : weDomain := SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Domain.main

theorem we_energy_deriv : weEnergyDeriv := SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.EnergyDeriv.main

theorem we_gronwall : weGronwall := SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Gronwall.main

theorem we_initial : weInitial := SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Initial.main

theorem we_assemble : weDomain → weEnergyDeriv → weGronwall → weInitial →
    t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Assemble.main

theorem main :
    t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B :=
  we_assemble we_domain we_energy_deriv we_gronwall we_initial


end SphereLib.Slepian.Internal.BulkVariance.WkbEnergy
