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
import SphereLib.Analysis.Internal.CarlemanMoments.FourierInversion.Proof
import SphereLib.Analysis.Internal.CarlemanMoments.SechIntegrable.Proof

/-! The proof of `CarlemanMoments.ConvolutionPowers`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionPowers.Proof

theorem p101_kernel_continuous_at_zero :
    ContinuousAt (fun x : ℝ => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)) 0 := by
  have hlin : ContinuousAt (fun x : ℝ => x / 2) 0 := by fun_prop
  have hden : ContinuousAt (fun x : ℝ => 2 * Real.pi * Real.cosh (x / 2)) 0 := by
    exact continuousAt_const.mul (Real.continuous_cosh.continuousAt.comp hlin)
  have hreal :
      ContinuousAt (fun x : ℝ => (1 : ℝ) / (2 * Real.pi * Real.cosh (x / 2))) 0 := by
    exact continuousAt_const.div hden (by positivity)
  change ContinuousAt
    (fun x : ℝ => Complex.ofReal ((1 : ℝ) / (2 * Real.pi * Real.cosh (x / 2)))) 0
  exact Complex.continuous_ofReal.continuousAt.comp hreal

theorem p101_kernel_integrable :
    MeasureTheory.Integrable
      (fun x : ℝ => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ))
      MeasureTheory.volume := by
  have hmajor :
      MeasureTheory.Integrable
        (fun x : ℝ => (1 / (2 * Real.pi)) * (1 / Real.cosh (x / 4)) ^ 2) := by
    exact SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof.sech_scaled_integrable.const_mul
      (1 / (2 * Real.pi))
  have hcont :
      Continuous
        (fun x : ℝ => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)) := by
    have hden :
        Continuous (fun x : ℝ => 2 * Real.pi * Real.cosh (x / 2)) := by
      exact continuous_const.mul
        (Real.continuous_cosh.comp (continuous_id.div_const 2))
    have hreal :
        Continuous (fun x : ℝ => (1 : ℝ) / (2 * Real.pi * Real.cosh (x / 2))) := by
      exact continuous_const.div hden (fun x => by positivity)
    exact Complex.continuous_ofReal.comp hreal
  apply MeasureTheory.Integrable.mono' hmajor hcont.aestronglyMeasurable
  filter_upwards with x
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ))]
  have hs := SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof.sech_half_bound (x / 2)
  have harg : (x / 2) / 2 = x / 4 := by ring
  rw [harg] at hs
  have hpi : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hs hpi
  have hsplit :
      (1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) =
        (1 / (2 * Real.pi)) * (1 / Real.cosh (x / 2)) := by
    field_simp [ne_of_gt (by positivity : 0 < 2 * Real.pi),
      ne_of_gt (Real.cosh_pos (x / 2))]
  rw [hsplit]
  exact hmul

theorem p101_kernel_bdd :
    BddAbove (Set.range fun x : ℝ =>
      ‖((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)‖) := by
  refine ⟨1 / (2 * Real.pi), ?_⟩
  rintro _ ⟨x, rfl⟩
  change ‖((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)‖ ≤ 1 / (2 * Real.pi)
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ))]
  have hc : 1 ≤ Real.cosh (x / 2) := Real.one_le_cosh _
  have hden : 0 < 2 * Real.pi := by positivity
  have hcosh : 0 < Real.cosh (x / 2) := Real.cosh_pos _
  apply (div_le_iff₀ (mul_pos hden hcosh)).2
  have hx : (1 / (2 * Real.pi)) * (2 * Real.pi * Real.cosh (x / 2)) =
      Real.cosh (x / 2) := by
    field_simp [ne_of_gt hden]
  rw [hx]
  exact hc

theorem p101_regularity : ∀ (n : ℕ),
  let k : ℝ → ℂ := fun x => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)
  let convPow : ℕ → ℝ → ℂ :=
    Nat.rec k (fun _ f =>
      MeasureTheory.convolution f k (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume)
  MeasureTheory.Integrable (convPow n) MeasureTheory.volume ∧
  ContinuousAt (convPow n) 0 := by
  intro n
  let k : ℝ → ℂ := fun x => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)
  let convPow : ℕ → ℝ → ℂ :=
    Nat.rec k (fun _ f =>
      MeasureTheory.convolution f k (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume)
  have hint : ∀ j : ℕ, MeasureTheory.Integrable (convPow j) MeasureTheory.volume := by
    intro j
    induction j with
    | zero =>
      change MeasureTheory.Integrable k MeasureTheory.volume
      exact p101_kernel_integrable
    | succ j ih =>
      change MeasureTheory.Integrable
        (MeasureTheory.convolution (convPow j) k
          (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume) MeasureTheory.volume
      exact MeasureTheory.Integrable.integrable_convolution
        (ContinuousLinearMap.mul ℂ ℂ) ih p101_kernel_integrable
  have hcont : ∀ j : ℕ, ContinuousAt (convPow j) 0 := by
    intro j
    induction j with
    | zero =>
      change ContinuousAt k 0
      exact p101_kernel_continuous_at_zero
    | succ j ih =>
      have hcontk : Continuous k := by
        have hden : Continuous (fun x : ℝ => 2 * Real.pi * Real.cosh (x / 2)) := by
          exact continuous_const.mul
            (Real.continuous_cosh.comp (continuous_id.div_const 2))
        have hreal : Continuous (fun x : ℝ => (1 : ℝ) / (2 * Real.pi * Real.cosh (x / 2))) := by
          exact continuous_const.div hden (fun x => by positivity)
        exact Complex.continuous_ofReal.comp hreal
      have hconv : Continuous
          (MeasureTheory.convolution (convPow j) k
            (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume) := by
        exact p101_kernel_bdd.continuous_convolution_right_of_integrable
          (ContinuousLinearMap.mul ℂ ℂ) (hint j) hcontk
      simpa [convPow] using hconv.continuousAt
  exact ⟨hint n, hcont n⟩

theorem p101_fourier_of_base (hbase : ∀ ξ : ℝ,
      FourierTransform.fourier
        (fun x : ℝ => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)) ξ =
          ((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ)) :
    ∀ (n : ℕ) (ξ : ℝ),
      let k : ℝ → ℂ := fun x => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)
      let convPow : ℕ → ℝ → ℂ :=
        Nat.rec k (fun _ f =>
          MeasureTheory.convolution f k (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume)
      FourierTransform.fourier (convPow n) ξ =
        (((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) ^ (n + 1)) := by
  intro n ξ
  let k : ℝ → ℂ := fun x => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)
  let convPow : ℕ → ℝ → ℂ :=
    Nat.rec k (fun _ f =>
      MeasureTheory.convolution f k (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume)
  induction n with
  | zero =>
    simpa [convPow] using hbase ξ
  | succ n ih =>
    have hmult := Real.fourier_mul_convolution_eq
      (p101_regularity n).1 p101_kernel_integrable ξ
    calc
      FourierTransform.fourier (convPow (n + 1)) ξ =
          FourierTransform.fourier (convPow n) ξ * FourierTransform.fourier k ξ := by
            simpa [convPow, k] using hmult
      _ = (((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) ^ (n + 1)) *
          ((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) := by
            rw [ih, hbase ξ]
      _ = (((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) ^ ((n + 1) + 1)) := by
            simp only [pow_succ, mul_assoc]

theorem p101_scaled_power_integrable (n : ℕ) (hn : 2 ≤ n) :
    MeasureTheory.Integrable
      (fun ξ : ℝ => (((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) ^ n))
      MeasureTheory.volume := by
  have hbase : MeasureTheory.Integrable
      (fun ξ : ℝ => (1 / Real.cosh (Real.pi * ξ)) ^ n)
      MeasureTheory.volume := (SphereLib.Analysis.Internal.CarlemanMoments.FourierInversion.Proof.main n hn).1
  have hscaled : MeasureTheory.Integrable
      (fun ξ : ℝ => (1 / Real.cosh (Real.pi * ((2 * Real.pi) * ξ))) ^ n)
      MeasureTheory.volume :=
    hbase.comp_mul_left' (R := 2 * Real.pi) (by positivity : 2 * Real.pi ≠ 0)
  have hscaledC : MeasureTheory.Integrable
      (fun ξ : ℝ => (((1 / Real.cosh (Real.pi * ((2 * Real.pi) * ξ)) : ℝ) : ℂ) ^ n)) := by
    convert (MeasureTheory.Integrable.ofReal (𝕜 := ℂ) hscaled) using 1
    ext ξ
    rw [← Complex.ofReal_pow]
    rfl
  convert hscaledC using 1
  ext ξ
  have harg : Real.pi * (2 * Real.pi * ξ) = 2 * Real.pi ^ 2 * ξ := by ring
  rw [harg]

theorem p101_rhs_integrable (n : ℕ) :
    MeasureTheory.Integrable
      (fun ξ : ℝ => (((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) ^ (n + 1)))
      MeasureTheory.volume := by
  by_cases hn : n = 0
  · subst n
    have hscaled : MeasureTheory.Integrable
        (fun ξ : ℝ => (1 / Real.cosh ((4 * Real.pi ^ 2) * ξ / 4)) ^ 2)
        MeasureTheory.volume := by
      exact SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof.sech_scaled_integrable.comp_mul_left'
        (by positivity : 4 * Real.pi ^ 2 ≠ 0)
    have hscaled' : MeasureTheory.Integrable
        (fun ξ : ℝ => (1 / Real.cosh (Real.pi ^ 2 * ξ)) ^ 2)
        MeasureTheory.volume := by
      convert hscaled using 1
      ext ξ
      have harg : (4 * Real.pi ^ 2 * ξ) / 4 = Real.pi ^ 2 * ξ := by field_simp
      simp [harg]
    have hmajor : MeasureTheory.Integrable
        (fun ξ : ℝ => 1 / Real.cosh (2 * Real.pi ^ 2 * ξ)) := by
      have harg : Continuous (fun ξ : ℝ => 2 * Real.pi ^ 2 * ξ) := by fun_prop
      have hden : Continuous (fun ξ : ℝ => Real.cosh (2 * Real.pi ^ 2 * ξ)) :=
        Real.continuous_cosh.comp harg
      have hcont : Continuous (fun ξ : ℝ => 1 / Real.cosh (2 * Real.pi ^ 2 * ξ)) := by
        exact continuous_const.div hden
          (fun ξ => (Real.cosh_pos (2 * Real.pi ^ 2 * ξ)).ne')
      apply MeasureTheory.Integrable.mono' hscaled' hcont.aestronglyMeasurable
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.cosh (2 * Real.pi ^ 2 * ξ))]
      have hs := SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionFirstMoment.Proof.sech_half_bound
        (2 * Real.pi ^ 2 * ξ)
      have ht : (2 * Real.pi ^ 2 * ξ) / 2 = Real.pi ^ 2 * ξ := by field_simp
      rw [ht] at hs
      exact hs
    simpa using (MeasureTheory.Integrable.ofReal (𝕜 := ℂ) hmajor)
  · have hn2 : 2 ≤ n + 1 := by omega
    exact p101_scaled_power_integrable (n + 1) hn2

theorem main : ∀ (n : ℕ),
  let k : ℝ → ℂ := fun x => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)
  let convPow : ℕ → ℝ → ℂ :=
    Nat.rec k (fun _ f =>
      MeasureTheory.convolution f k (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume)
  MeasureTheory.Integrable (convPow n) MeasureTheory.volume ∧
  ContinuousAt (convPow n) 0 ∧
  MeasureTheory.Integrable
    (fun ξ : ℝ => (((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) ^ (n + 1)))
    MeasureTheory.volume ∧
  ∀ ξ : ℝ,
    FourierTransform.fourier (convPow n) ξ =
      (((1 / Real.cosh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) ^ (n + 1)) := by
  intro n
  let k : ℝ → ℂ := fun x => ((1 / (2 * Real.pi * Real.cosh (x / 2)) : ℝ) : ℂ)
  let convPow : ℕ → ℝ → ℂ :=
    Nat.rec k (fun _ f =>
      MeasureTheory.convolution f k (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume)
  have hreg := p101_regularity n
  have hrhs := p101_rhs_integrable n
  refine ⟨hreg.1, hreg.2, hrhs, ?_⟩
  intro ξ
  have hbase : ∀ η : ℝ,
      FourierTransform.fourier k η =
        ((1 / Real.cosh (2 * Real.pi ^ 2 * η) : ℝ) : ℂ) := by
    intro η
    have hp := SphereLib.Analysis.Internal.CarlemanMoments.SechIntegrable.Proof.main.2 (2 * Real.pi * η)
    have harg : Real.pi * (2 * Real.pi * η) = 2 * Real.pi ^ 2 * η := by ring
    rw [harg] at hp
    rw [Real.fourier_eq']
    convert hp using 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul]
    rw [show inner ℝ x η = x * η by simp [mul_comm]]
    congr 1
    push_cast
    ring_nf
  exact p101_fourier_of_base hbase n ξ


end SphereLib.Analysis.Internal.CarlemanMoments.ConvolutionPowers.Proof
