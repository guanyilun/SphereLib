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
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks
import SphereLib.Slepian.ZonePlungeLaw
import SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw
import SphereLib.Slepian.Internal.SpinBlocks.Interlacing

/-! Machine-found proof (Lean service goal SPINLAW2_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.SpinBlocks.PlungeLaw.Proof

theorem main (s : ℕ) (Θ ε : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    Filter.Tendsto
      (fun L : ℕ => (SphereLib.Slepian.spinPlungeCount s Θ L ε : ℝ) / (L * Real.log L))
      Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) := by
  exact SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw.main s Θ ε hΘ hΘπ hε hεhalf
    (fun k hk1 hks L m =>
      SphereLib.Slepian.Internal.SpinBlocks.Interlacing.main k Θ ε L m hk1 hΘ hΘπ hε hεhalf)

end SphereLib.Slepian.Internal.SpinBlocks.PlungeLaw.Proof
