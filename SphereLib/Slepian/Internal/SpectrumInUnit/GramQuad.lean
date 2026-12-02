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
import SphereLib.Slepian.Internal.SpectrumInUnit.WeightBoundary
import SphereLib.Slepian.Internal.SpectrumInUnit.Ibp
import SphereLib.Slepian.Internal.SpectrumInUnit.TransferCoeff

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.SpectrumInUnit.Defs

/-! The proof of `SpectrumInUnit.GramQuad`. -/

namespace SphereLib.Slepian.Internal.SpectrumInUnit.GramQuad

theorem h0Gram_complex_identity {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (a b : ℝ) (c : ι → ℂ) :
    dotProduct (star c) (Matrix.mulVec (SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Gram f a b) c) =
      ∫ x in a..b, (‖∑ i, c i * (f i x : ℂ)‖ ^ 2 : ℂ) := by
  classical
  have hcont (i j : ι) : Continuous (fun x : ℝ =>
      star (c i) * ((f i x * f j x : ℝ) : ℂ) * c j) := by
    fun_prop
  have hint (i j : ι) : IntervalIntegrable
      (fun x : ℝ => star (c i) * ((f i x * f j x : ℝ) : ℂ) * c j)
      MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (hcont i j) a b
  have hscont (i : ι) : Continuous (fun x : ℝ =>
      ∑ j, star (c i) * ((f i x * f j x : ℝ) : ℂ) * c j) := by
    fun_prop
  have hsint (i : ι) : IntervalIntegrable
      (fun x : ℝ => ∑ j, star (c i) * ((f i x * f j x : ℝ) : ℂ) * c j)
      MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (hscont i) a b
  have hsum :
      (∑ i, ∑ j, star (c i) *
        (((∫ x in a..b, f i x * f j x) : ℝ) : ℂ) * c j) =
      ∫ x in a..b, ∑ i, ∑ j,
        star (c i) * ((f i x * f j x : ℝ) : ℂ) * c j := by
    symm
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (fun i hi => hsint i)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (fun j hj => hint i j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_ofReal]
  calc
    dotProduct (star c) (Matrix.mulVec
        (SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Gram f a b) c) =
        ∑ i, ∑ j, star (c i) *
          (((∫ x in a..b, f i x * f j x) : ℝ) : ℂ) * c j := by
      simp [dotProduct, Matrix.mulVec,
        SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Gram, Finset.mul_sum,
        mul_assoc]
    _ = ∫ x in a..b, ∑ i, ∑ j,
        star (c i) * ((f i x * f j x : ℝ) : ℂ) * c j := hsum
    _ = ∫ x in a..b, (‖∑ i, c i * (f i x : ℂ)‖ ^ 2 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      change (∑ i, ∑ j, star (c i) * ((f i x * f j x : ℝ) : ℂ) * c j) =
        (‖∑ i, c i * (f i x : ℂ)‖ ^ 2 : ℂ)
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]
      simp [Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
        mul_assoc, mul_left_comm, mul_comm]

theorem main {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (a b : ℝ) (c : ι → ℂ) :
    RCLike.re (dotProduct (star c)
      (Matrix.mulVec (SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Gram f a b) c)) =
      ∫ x in a..b, ‖∑ i, c i * (f i x : ℂ)‖ ^ 2 := by
  have h := h0Gram_complex_identity f hf a b c
  have hr := congrArg RCLike.re h
  have hpow :
      (∫ x in a..b, (‖∑ i, c i * (f i x : ℂ)‖ : ℂ) ^ 2) =
        ∫ x in a..b, ((‖∑ i, c i * (f i x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact (Complex.ofReal_pow _ _).symm
  rw [hpow, intervalIntegral.integral_ofReal] at hr
  simpa using hr


end SphereLib.Slepian.Internal.SpectrumInUnit.GramQuad
