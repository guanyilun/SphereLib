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
import SphereLib.Slepian.Internal.SpectrumInUnit.Defs
import SphereLib.Slepian.Internal.SpectrumInUnit.ShiftedPolyOrthog

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.SpectrumInUnit.Defs

/-! The proof of `SpectrumInUnit.WeightBoundary`. -/

namespace SphereLib.Slepian.Internal.SpectrumInUnit.WeightBoundary

theorem iterate_derivative_eval_eq_zero_of_factor
    (p : Polynomial ℝ) (b : ℝ) (m j : ℕ) (hj : j < m)
    (hdiv : (Polynomial.X - Polynomial.C b) ^ m ∣ p) :
    (Polynomial.derivative^[j] p).eval b = 0 := by
  have hm : m - j ≠ 0 := Nat.sub_ne_zero_of_lt hj
  exact Polynomial.dvd_iff_isRoot.mp
    ((dvd_pow_self _ hm).trans
      (Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j hdiv))

theorem h0_weight_factor_divides
    (m : ℕ) (q : Polynomial ℝ) (b : ℝ) (r : Polynomial ℝ)
    (hfactor : (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
      (Polynomial.X - Polynomial.C b) * r) :
    (Polynomial.X - Polynomial.C b) ^ m ∣
      SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Weight m * q := by
  unfold SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Weight
  have hkey : (1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ m * q =
      (Polynomial.X - Polynomial.C b) ^ m * (r ^ m * q) := by
    rw [hfactor, mul_pow]
    ring
  rw [hkey]
  exact dvd_mul_right _ _

theorem main : ∀ (m j : ℕ) (hj : j < m) (q : Polynomial ℝ),
    (Polynomial.derivative^[j]
      (SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Weight m * q)).eval (-1) = 0 ∧
      (Polynomial.derivative^[j]
        (SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Weight m * q)).eval 1 = 0 := by
  intro m j hj q
  have hminus : (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
      (Polynomial.X - Polynomial.C (-1 : ℝ)) * (1 - Polynomial.X) := by
    rw [Polynomial.C_neg, Polynomial.C_1]
    ring
  have hplus : (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
      (Polynomial.X - Polynomial.C (1 : ℝ)) *
        ((-1 : Polynomial ℝ) * (Polynomial.X + 1)) := by
    rw [Polynomial.C_1]
    ring
  have hminusdiv : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ m ∣
      SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Weight m * q :=
    h0_weight_factor_divides m q (-1) (1 - Polynomial.X) hminus
  have hplusdiv : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ m ∣
      SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Weight m * q :=
    h0_weight_factor_divides m q 1
      ((-1 : Polynomial ℝ) * (Polynomial.X + 1)) hplus
  exact ⟨iterate_derivative_eval_eq_zero_of_factor
      (SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Weight m * q) (-1) m j hj hminusdiv,
    iterate_derivative_eval_eq_zero_of_factor
      (SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Weight m * q) 1 m j hj hplusdiv⟩


end SphereLib.Slepian.Internal.SpectrumInUnit.WeightBoundary
