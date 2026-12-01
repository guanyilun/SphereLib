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
import SphereLib.Internal.lean_service.T1Defs

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T1Defs

/-! leaf T1_t1_trace_sum of blueprint T1 -/

namespace SphereLib.Internal.lean_service.T1_t1_trace_sum

theorem main (Θ : ℝ) (L m : ℕ) :
    (Matrix.trace (SphereLib.Slepian.capBlock Θ L m)).re =
      ∑ l ∈ Finset.Ico m (L + 1), ∫ x in Real.cos Θ..1,
        SphereLib.Slepian.assocLegendreN l m x ^ 2 := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, SphereLib.Slepian.capBlock,
    Complex.re_sum, Complex.ofReal_re, pow_two]
  change (∑ i : Fin (L + 1 - m),
      (fun j : ℕ => ∫ x in Real.cos Θ..1,
        SphereLib.Slepian.assocLegendreN (m + j) m x *
          SphereLib.Slepian.assocLegendreN (m + j) m x) i.val) = _
  rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => ∫ x in Real.cos Θ..1,
        SphereLib.Slepian.assocLegendreN (m + j) m x *
          SphereLib.Slepian.assocLegendreN (m + j) m x)
      (L + 1 - m), Finset.sum_Ico_eq_sum_range]


end SphereLib.Internal.lean_service.T1_t1_trace_sum
