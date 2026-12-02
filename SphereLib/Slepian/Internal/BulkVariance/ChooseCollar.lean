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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.ChooseCollar`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.ChooseCollar

theorem main (Θ δ : ℝ) (hΘ : 0 < Θ) (hΘpi : Θ ≤ Real.pi / 2)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ d : ℝ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hΘlt : Θ < Real.pi := lt_of_le_of_lt hΘpi (by linarith)
  have hs : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hΘlt
  let d : ℝ := min (δ * Real.sin Θ / 4) (min (Θ / 2) (Real.pi / 4))
  have hdpos : 0 < d := by
    dsimp [d]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hd1 : d ≤ δ * Real.sin Θ / 4 := by
    dsimp [d]
    exact min_le_left _ _
  have hd2 : d ≤ Θ / 2 := by
    dsimp [d]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ Real.pi / 4 := by
    dsimp [d]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hs0 : 0 ≤ Real.sin Θ := hs.le
  have hδ0 : 0 ≤ δ := hδ.le
  have hdbound : d ≤ δ / 2 * Real.sin Θ := by
    nlinarith [hd1, mul_nonneg hδ0 hs0]
  have htarget : (1 - δ / 2) * Real.sin Θ ≤ 1 - d := by
    nlinarith [hdbound, hs0, Real.sin_le_one Θ]
  refine ⟨d, ?_⟩
  refine ⟨hdpos, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · intro t ht
    have hlow : Θ - d ≤ t := ht.1
    have hupp : t ≤ Real.pi / 2 + d := ht.2
    by_cases hmid : t ≤ Real.pi / 2
    · by_cases hθt : Θ ≤ t
      · have hΘmem : Θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          constructor <;> linarith
        have htmem : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          constructor <;> linarith
        have hmono := Real.monotoneOn_sin hΘmem htmem hθt
        have hcoef : 0 ≤ δ / 2 * Real.sin Θ := mul_nonneg (by positivity) hs0
        nlinarith
      · have hdist : |t - Θ| ≤ d := by
          rw [abs_of_nonpos (by linarith : t - Θ ≤ 0)]
          linarith
        have hlip := Real.abs_sin_sub_sin_le t Θ
        have hsinloss : Real.sin Θ - Real.sin t ≤ d := by
          calc
            Real.sin Θ - Real.sin t ≤ |Real.sin Θ - Real.sin t| := le_abs_self _
            _ = |Real.sin t - Real.sin Θ| := by rw [show Real.sin Θ - Real.sin t = -(Real.sin t - Real.sin Θ) by ring, abs_neg]
            _ ≤ |t - Θ| := by simpa using hlip
            _ ≤ d := hdist
        nlinarith [hdbound]
    · have hdist : |t - Real.pi / 2| ≤ d := by
        rw [abs_of_nonneg (by linarith : 0 ≤ t - Real.pi / 2)]
        linarith
      have hlip := Real.abs_sin_sub_sin_le t (Real.pi / 2)
      have hsinloss : 1 - Real.sin t ≤ d := by
        calc
          1 - Real.sin t ≤ |1 - Real.sin t| := le_abs_self _
          _ = |Real.sin t - Real.sin (Real.pi / 2)| := by rw [Real.sin_pi_div_two, show 1 - Real.sin t = -(Real.sin t - 1) by ring, abs_neg]
          _ ≤ |t - Real.pi / 2| := by simpa using hlip
          _ ≤ d := hdist
      exact le_trans htarget (by linarith)


end SphereLib.Slepian.Internal.BulkVariance.ChooseCollar
