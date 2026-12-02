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
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `OpticalIdentity`. -/

namespace SphereLib.Slepian.Internal.OpticalIdentity.Proof

theorem main : ∀ (k Θ : ℝ) (q : ℝ → ℝ), 0 < k → Continuous q → (∀ w, 0 ≤ q w) → ∀ t s : ℝ,
  Real.sqrt (k * q t) * Real.sqrt (k * q s) *
      SphereLib.Slepian.sincKernel (k * ∫ w in t..Θ, q w) (k * ∫ w in Θ..s, q w) =
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s := by
  intro k Θ q hk hq hq0 t s
  have hadd : (∫ w in t..Θ, q w) + (∫ w in Θ..s, q w) = ∫ w in t..s, q w := by
    exact intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable t Θ) (hq.intervalIntegrable Θ s)
  have hsqrt : Real.sqrt (k * q t) * Real.sqrt (k * q s) =
      k * Real.sqrt (q t * q s) := by
    rw [Real.sqrt_mul hk.le, Real.sqrt_mul hk.le]
    calc
      (Real.sqrt k * Real.sqrt (q t)) * (Real.sqrt k * Real.sqrt (q s)) =
          Real.sqrt k ^ 2 * (Real.sqrt (q t) * Real.sqrt (q s)) := by ring
      _ = k * Real.sqrt (q t * q s) := by
        rw [Real.sq_sqrt hk.le, ← Real.sqrt_mul (hq0 t)]
  have hsinc (u v : ℝ) :
      SphereLib.Slepian.sincKernel u v = Real.sinc (u + v) / Real.pi := by
    by_cases h : u + v = 0
    · simp [SphereLib.Slepian.sincKernel, h, Real.sinc_zero]
    · rw [SphereLib.Slepian.sincKernel, ite_eq_right h, Real.sinc_of_ne_zero h]
      field_simp [h, Real.pi_ne_zero]
  have harg :
      k * (∫ w in t..Θ, q w) + k * (∫ w in Θ..s, q w) =
        k * (∫ w in t..s, q w) := by
    rw [← hadd]
    ring
  rw [hsqrt, hsinc, harg]
  simp only [SphereLib.Slepian.Internal.BulkVariance.Defs.t3model]
  ring


end SphereLib.Slepian.Internal.OpticalIdentity.Proof
