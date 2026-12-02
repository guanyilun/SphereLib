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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.Internal.SymmetricMomentsToCount

/-! The proof of `BulkCountLaw`. -/

namespace SphereLib.Slepian.Internal.BulkCountLaw.Proof

theorem main (Θ ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hM : SphereLib.Slepian.BulkSymMomentLaw Θ) :
    SphereLib.Slepian.BulkCountLaw Θ ε := by
  intro δ hδ η hη
  have h := SphereLib.Analysis.Internal.SymmetricMomentsToCount.main
    (fun L m => L + 1 - m)
    (fun L m i => (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)
    (fun L m => (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L)
    (fun L => Real.log (L : ℝ))
    (1 / (2 * Real.pi ^ 2))
    (by
      intro L m i
      exact SphereLib.Slepian.spectrumInUnit Θ L m i)
    (by
      filter_upwards [Filter.eventually_gt_atTop 1] with L hL
      exact Real.log_pos (by exact_mod_cast hL))
    (by
      intro j η' hη'
      have hmoment := hM (j + 1) (by omega) δ hδ η' hη'
      filter_upwards [hmoment] with L hL m hm
      simpa [SphereLib.Slepian.symMoment,
        SphereLib.Slepian.symMomentConstant] using hL m hm)
    ε hε hε' η hη
  filter_upwards [h] with L hL m hm
  have h' := hL m hm
  have e : 2 * (1 / (2 * Real.pi ^ 2)) * Real.log ((1 - ε) / ε) =
      Real.log ((1 - ε) / ε) / Real.pi ^ 2 := by
    field_simp
  rw [e] at h'
  simpa [SphereLib.Slepian.blockPlunge] using h'


end SphereLib.Slepian.Internal.BulkCountLaw.Proof
