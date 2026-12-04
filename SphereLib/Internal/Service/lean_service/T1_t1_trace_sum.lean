import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T1Defs
open SphereLib.Internal.Service.lean_service.T1Defs

/-! leaf T1_t1_trace_sum of blueprint T1 -/

namespace SphereLib.Internal.Service.lean_service.T1_t1_trace_sum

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


end SphereLib.Internal.Service.lean_service.T1_t1_trace_sum
