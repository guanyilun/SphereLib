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
import SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof

/-! The proof of `CarlemanMoments.FourierInversion`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.FourierInversion.Proof

theorem main : ∀ (n : ℕ), 2 ≤ n →
    MeasureTheory.Integrable (fun ξ : ℝ => (1 / Real.cosh (Real.pi * ξ)) ^ n) MeasureTheory.volume ∧
      (∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ n) ≤ 2 / Real.pi := by
  intro n hn
  let f : ℝ → ℝ := fun ξ => 1 / Real.cosh (Real.pi * ξ)
  have hfpos (ξ : ℝ) : 0 < f ξ := by
    dsimp [f]
    positivity
  have hfle (ξ : ℝ) : f ξ ≤ 1 := by
    dsimp [f]
    have h := one_div_le_one_div_of_le (by norm_num : 0 < (1 : ℝ))
      (Real.one_le_cosh (Real.pi * ξ))
    simpa using h
  have hpowle (ξ : ℝ) : f ξ ^ n ≤ f ξ ^ 2 := by
    have hsmall : f ξ ^ (n - 2) ≤ 1 :=
      pow_le_one₀ (le_of_lt (hfpos ξ)) (hfle ξ)
    calc
      f ξ ^ n = f ξ ^ 2 * f ξ ^ (n - 2) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ f ξ ^ 2 * 1 := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (f ξ))
      _ = f ξ ^ 2 := by ring
  have hbase : MeasureTheory.Integrable (fun ξ : ℝ => f ξ ^ 2) MeasureTheory.volume := by
    have h := (MeasureTheory.integrable_comp_mul_left_iff
      (g := fun t : ℝ => (1 / Real.cosh t) ^ 2) (R := Real.pi) Real.pi_ne_zero).mpr
      SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof.sech_sq_integrable
    simpa [f, mul_comm] using h
  have hInt : MeasureTheory.Integrable (fun ξ : ℝ => f ξ ^ n) MeasureTheory.volume := by
    apply hbase.mono'
    · fun_prop
    · exact MeasureTheory.ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_of_lt (hfpos ξ)) n)]
        exact hpowle ξ
  constructor
  · simpa [f] using hInt
  · change (∫ ξ : ℝ, f ξ ^ n) ≤ 2 / Real.pi
    calc
      (∫ ξ : ℝ, f ξ ^ n) ≤ ∫ ξ : ℝ, f ξ ^ 2 :=
        MeasureTheory.integral_mono_ae hInt hbase (MeasureTheory.ae_of_all _ hpowle)
      _ = 2 / Real.pi := by
        simpa [f] using SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof.sech_pi_sq_integral


end SphereLib.Analysis.Internal.CarlemanMoments.FourierInversion.Proof
