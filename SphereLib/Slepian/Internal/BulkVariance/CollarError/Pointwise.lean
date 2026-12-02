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
import SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs

/-! The proof of `BulkVariance.CollarError.Pointwise`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CollarError.Pointwise

theorem main : SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePointwise := by
  intro B hB k K M t s hk hts hK hM hMdecay hKminus
  have hkpos : 0 < k := by linarith
  have hBsq : 0 ≤ B ^ 2 := sq_nonneg B
  by_cases hnear : s - t < 1 / k
  · have hprofile : SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s = k ^ 2 := by
      unfold SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi
      exact if_pos hnear
    change |K ^ 2 - M ^ 2| ≤ 3 * B ^ 2 * (1 + SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
    rw [hprofile]
    have hKsq : K ^ 2 ≤ (B * k) ^ 2 := by
      have hBknonneg : 0 ≤ B * k := le_trans (abs_nonneg K) hK
      calc
        K ^ 2 = |K| ^ 2 := by simp
        _ ≤ (B * k) ^ 2 := (sq_le_sq₀ (abs_nonneg K) hBknonneg).2 hK
    have hMsq : M ^ 2 ≤ (B * k) ^ 2 := by
      have hBknonneg : 0 ≤ B * k := le_trans (abs_nonneg M) hM
      calc
        M ^ 2 = |M| ^ 2 := by simp
        _ ≤ (B * k) ^ 2 := (sq_le_sq₀ (abs_nonneg M) hBknonneg).2 hM
    have habs : |K ^ 2 - M ^ 2| ≤ K ^ 2 + M ^ 2 := by
      calc
        |K ^ 2 - M ^ 2| = |K ^ 2 + (-M ^ 2)| := by congr 1 <;> ring
        _ ≤ |K ^ 2| + |-M ^ 2| := abs_add_le _ _
        _ = K ^ 2 + M ^ 2 := by simp
    have hsum : K ^ 2 + M ^ 2 ≤ 2 * (B * k) ^ 2 := by linarith
    calc
      |K ^ 2 - M ^ 2| ≤ K ^ 2 + M ^ 2 := habs
      _ ≤ 2 * (B * k) ^ 2 := hsum
      _ = B ^ 2 * (2 * k ^ 2) := by ring
      _ ≤ B ^ 2 * (3 * (1 + k ^ 2)) := by
        apply mul_le_mul_of_nonneg_left
        · nlinarith [sq_nonneg k]
        · exact hBsq
      _ = 3 * B ^ 2 * (1 + k ^ 2) := by ring
  · have hfar : 1 / k ≤ s - t := le_of_not_gt hnear
    have hprofile : SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s = 1 / (s - t) := by
      unfold SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi
      exact if_neg hnear
    change |K ^ 2 - M ^ 2| ≤ 3 * B ^ 2 * (1 + SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
    rw [hprofile]
    have hgap : 0 < s - t := by
      have : 0 < 1 / k := one_div_pos.mpr hkpos
      linarith
    have hKminus : |K - M| ≤ B := hKminus hfar
    have hMfar : |M| ≤ B / (s - t) := hMdecay (by linarith)
    have hsum : |K + M| ≤ B + 2 * (B / (s - t)) := by
      calc
        |K + M| = |(K - M) + 2 * M| := by congr 1 <;> ring
        _ ≤ |K - M| + |2 * M| := abs_add_le _ _
        _ = |K - M| + 2 * |M| := by rw [abs_mul]; norm_num
        _ ≤ B + 2 * (B / (s - t)) := by nlinarith
    have hprod : |K ^ 2 - M ^ 2| ≤ B * (B + 2 * (B / (s - t))) := by
      calc
        |K ^ 2 - M ^ 2| = |K - M| * |K + M| := by
          rw [show K ^ 2 - M ^ 2 = (K - M) * (K + M) by ring, abs_mul]
        _ ≤ B * (B + 2 * (B / (s - t))) :=
          mul_le_mul hKminus hsum (abs_nonneg (K + M)) (le_of_lt hB)
    have hinv : 0 ≤ 1 / (s - t) := by positivity
    have hbase : 1 + 2 * (1 / (s - t)) ≤ 3 * (1 + 1 / (s - t)) := by
      nlinarith
    calc
      |K ^ 2 - M ^ 2| ≤ B * (B + 2 * (B / (s - t))) := hprod
      _ = B ^ 2 * (1 + 2 * (1 / (s - t))) := by ring
      _ ≤ B ^ 2 * (3 * (1 + 1 / (s - t))) :=
        mul_le_mul_of_nonneg_left hbase hBsq
      _ = 3 * B ^ 2 * (1 + 1 / (s - t)) := by ring


end SphereLib.Slepian.Internal.BulkVariance.CollarError.Pointwise
