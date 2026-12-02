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
import SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Wigner

/-! The proof of `BulkVariance.ThreeTerm.Assoc`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.Assoc

theorem main :
    ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi →
      SphereLib.Wigner.smallD l m 0 β = (-1 : ℝ) ^ m *
        Real.sqrt (2 / (2 * l + 1)) *
          SphereLib.Slepian.assocLegendreN l m (Real.cos β) := by
  intro l m β hml hβ hβpi
  let F : ℝ := (l - m).factorial
  let G : ℝ := (l + m).factorial
  have hmR : (m : ℤ) ≤ (l : ℤ) := by exact_mod_cast hml
  have hmabs : |(m : ℤ)| ≤ (l : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg m)]
    exact hmR
  have h0abs : |(0 : ℤ)| ≤ (l : ℤ) := by simp
  have hcastAdd : ((l + m : ℕ) : ℤ) = (l : ℤ) + (m : ℤ) := by push_cast; ring
  have htoAdd : ((l : ℤ) + (m : ℤ)).toNat = l + m := by
    rw [← hcastAdd]
    simp only [Int.toNat_natCast]
  have hcastSub : ((l - m : ℕ) : ℤ) = (l : ℤ) - (m : ℤ) := by
    rw [Nat.cast_sub hml] <;> push_cast <;> ring
  have htoSub : ((l : ℤ) - (m : ℤ)).toNat = l - m := by
    rw [← hcastSub]
    simp only [Int.toNat_natCast]
  have hposD : 0 < 2 * (l : ℝ) + 1 := by positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hnorm : Real.sqrt (2 / (2 * (l : ℝ) + 1)) *
      Real.sqrt ((2 * (l : ℝ) + 1) / 2 * F / G) = Real.sqrt (F / G) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / (2 * (l : ℝ) + 1))]
    have harg : (2 / (2 * (l : ℝ) + 1)) *
        ((2 * (l : ℝ) + 1) / 2 * F / G) = F / G := by
      dsimp [F, G]
      field_simp [ne_of_gt hposD, ne_of_gt (show (0 : ℝ) < (l + m).factorial by positivity)]
      <;> ring
    rw [harg]
  rw [SphereLib.Wigner.smallD_eq_coeff l (m : ℤ) 0 β hmabs h0abs]
  rw [htoAdd, htoSub]
  simp only [Int.toNat_natCast, Int.add_zero, Int.sub_zero]
  rw [SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity.main l m β hml hβ hβpi]
  simp only [SphereLib.Slepian.assocLegendreN]
  dsimp [F, G] at hnorm
  rw [← hnorm]
  ring


end SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.Assoc
