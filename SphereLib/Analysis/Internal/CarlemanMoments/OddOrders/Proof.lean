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
import SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionPowers.Proof

/-! The proof of `CarlemanMoments.OddOrders`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.OddOrders.Proof

noncomputable def p103Conv : ℕ → ℝ → ℝ :=
  Nat.rec (motive := fun _ : ℕ => ℝ → ℝ)
    (fun x => 1 / (2 * Real.pi * Real.cosh (x / 2)))
    (fun _ f x => ∫ y : ℝ, f y * (1 / (2 * Real.pi * Real.cosh ((x - y) / 2))))

noncomputable def p103KernelC : ℝ → ℂ :=
  fun x => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)

noncomputable def p103ConvC : ℕ → ℝ → ℂ :=
  Nat.rec p103KernelC (fun _ f =>
    MeasureTheory.convolution f p103KernelC (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume)

theorem p103Conv_cast (j : ℕ) : ∀ x : ℝ, (p103Conv j x : ℂ) = p103ConvC j x := by
  induction j with
  | zero =>
      intro x
      simp [p103Conv, p103ConvC, p103KernelC]
  | succ j ih =>
      intro x
      simp only [p103Conv, p103ConvC, Nat.add_one]
      rw [MeasureTheory.convolution_def]
      let q : ℝ → ℝ := fun y => p103Conv j y *
        (1 / (2 * Real.pi * Real.cosh ((x - y) / 2)))
      let I : ℝ := ∫ y : ℝ, q y
      change (I : ℂ) = ∫ y : ℝ,
        (ContinuousLinearMap.mul ℂ ℂ) (p103ConvC j y) (p103KernelC (x - y))
      calc
        (I : ℂ) = ∫ y : ℝ, (q y : ℂ) := by
          simpa [I, q] using
            (integral_ofReal (𝕜 := ℂ) (μ := MeasureTheory.volume) (f := q)).symm
        _ = ∫ y : ℝ,
            (ContinuousLinearMap.mul ℂ ℂ) (p103ConvC j y)
              (p103KernelC (x - y)) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with y
          change ((p103Conv j y *
            (1 / (2 * Real.pi * Real.cosh ((x - y) / 2)) : ℝ) : ℝ) : ℂ) =
            p103ConvC j y * p103KernelC (x - y)
          rw [Complex.ofReal_mul, ih y]
          rfl

theorem p103_scaled_integral (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∫ ξ : ℝ, (1 / Real.cosh (Real.pi * (a * ξ))) ^ n) =
      (1 / a) * (∫ t : ℝ, (1 / Real.cosh (Real.pi * t)) ^ n) := by
  let g : ℝ → ℝ := fun t => (1 / Real.cosh (Real.pi * t)) ^ n
  change (∫ ξ : ℝ, g (a * ξ)) = (1 / a) * (∫ t : ℝ, g t)
  calc
    (∫ ξ : ℝ, g (a * ξ)) = |a⁻¹| • ∫ t : ℝ, g t :=
      MeasureTheory.Measure.integral_comp_mul_left g a
    _ = (1 / a) * (∫ t : ℝ, g t) := by
      simp [smul_eq_mul, abs_of_pos (inv_pos.mpr ha), div_eq_mul_inv]

theorem p103_fourier_integral_at_zero (m : ℕ) :
    (p103Conv m 0) =
      1 / (2 * Real.pi) * (∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (m + 1)) := by
  have hp := SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionPowers.Proof.main m
  let f : ℝ → ℂ := p103ConvC m
  have hFourier : ∀ ξ : ℝ,
      FourierTransform.fourier f ξ =
        (((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) ^ (m + 1)) := by
    intro ξ
    exact hp.2.2.2 ξ
  have hFint : MeasureTheory.Integrable (fun ξ : ℝ => FourierTransform.fourier f ξ)
      MeasureTheory.volume := by
    apply (hp.2.2.1).congr
    filter_upwards with ξ
    first | exact hFourier ξ | exact (hFourier ξ).symm
  have hinv := hp.1.fourierInv_fourier_eq hFint hp.2.1
  have hzero : f 0 = ∫ ξ : ℝ, FourierTransform.fourier f ξ := by
    calc
      f 0 = FourierTransform.fourierInv (FourierTransform.fourier f) 0 := hinv.symm
      _ = ∫ ξ : ℝ, FourierTransform.fourier f ξ := by
        rw [Real.fourierInv_eq]
        simp
  let g : ℝ → ℝ := fun ξ => (1 / Real.cosh (2 * Real.pi ^ 2 * ξ)) ^ (m + 1)
  have hscaled : f 0 = ∫ ξ : ℝ, (g ξ : ℂ) := by
    calc
      f 0 = ∫ ξ : ℝ, FourierTransform.fourier f ξ := hzero
      _ = ∫ ξ : ℝ,
          (((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) ^ (m + 1)) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with ξ
        first | exact hFourier ξ | exact (hFourier ξ).symm
      _ = ∫ ξ : ℝ, (g ξ : ℂ) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with ξ
        dsimp [g]
        rw [Complex.ofReal_pow]
  let gs : ℝ → ℝ := fun ξ => (1 / Real.cosh (Real.pi * ξ)) ^ (m + 1)
  have hscale := p103_scaled_integral (m + 1) (2 * Real.pi) (by positivity)
  have hscale' : (∫ ξ : ℝ, g ξ) =
      (1 / (2 * Real.pi)) * (∫ t : ℝ, gs t) := by
    calc
      (∫ ξ : ℝ, g ξ) =
          ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ((2 * Real.pi) * ξ))) ^ (m + 1) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with ξ
        dsimp [g]
        change (1 / Real.cosh (2 * Real.pi ^ 2 * ξ)) ^ (m + 1) =
          (1 / Real.cosh (Real.pi * ((2 * Real.pi) * ξ))) ^ (m + 1)
        rw [show 2 * Real.pi ^ 2 * ξ = Real.pi * ((2 * Real.pi) * ξ) by ring]
      _ = (1 / (2 * Real.pi)) * (∫ t : ℝ, gs t) := by
        simpa [gs] using hscale
  let I : ℝ := ∫ ξ : ℝ, g ξ
  have hIntCast : (∫ ξ : ℝ, (g ξ : ℂ)) = (I : ℂ) := by
    simpa [I] using
      (integral_ofReal (𝕜 := ℂ) (μ := MeasureTheory.volume) (f := g))
  have hfinal : f 0 = (I : ℂ) := by
    calc
      f 0 = ∫ ξ : ℝ, (g ξ : ℂ) := hscaled
      _ = (I : ℂ) := hIntCast
  have hfinal' : f 0 =
      ((1 / (2 * Real.pi) * (∫ t : ℝ, gs t) : ℝ) : ℂ) := by
    calc
      f 0 = (I : ℂ) := hfinal
      _ = ((1 / (2 * Real.pi) * (∫ t : ℝ, gs t) : ℝ) : ℂ) := by
        exact congrArg Complex.ofReal (by simpa [I] using hscale')
  have hcast : (p103Conv m 0 : ℂ) =
      ((1 / (2 * Real.pi) *
        (∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (m + 1)) : ℝ) : ℂ) := by
    calc
      (p103Conv m 0 : ℂ) = f 0 := p103Conv_cast m 0
      _ = ((1 / (2 * Real.pi) * (∫ t : ℝ, gs t) : ℝ) : ℂ) := hfinal'
      _ = ((1 / (2 * Real.pi) *
          (∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (m + 1)) : ℝ) : ℂ) := by
        rfl
  exact Complex.ofReal_injective hcast

theorem main : ∀ (n : ℕ), 1 ≤ n → Odd n →
  (let conv : ℕ → ℝ → ℝ :=
    Nat.rec (motive := fun _ : ℕ => ℝ → ℝ)
      (fun x => 1 / (2 * Real.pi * Real.cosh (x / 2)))
      (fun _ f x => ∫ y : ℝ, f y * (1 / (2 * Real.pi * Real.cosh ((x - y) / 2))))
   conv (n - 1) 0 =
     1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ n) := by
  intro n hn hodd
  change p103Conv (n - 1) 0 =
    1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ n
  have h := p103_fourier_integral_at_zero (n - 1)
  have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [hsub] at h
  exact h


end SphereLib.Analysis.Internal.CarlemanMoments.OddOrders.Proof
