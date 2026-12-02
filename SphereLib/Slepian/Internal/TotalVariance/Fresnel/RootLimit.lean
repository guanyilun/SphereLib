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
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! The proof of `TotalVariance.Fresnel.RootLimit`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Fresnel.RootLimit

theorem h2f_root_value_aux (a : ℝ) (ha : 0 < a) :
    (-(Complex.I * (a : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt a : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
  have hunit : Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have harg : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      rw [← pow_two, Real.sq_sqrt (by norm_num)]
    have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hf : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      have hx : Real.sqrt 2 = (Real.sqrt 2)⁻¹ * 2 := by
        calc
          Real.sqrt 2 = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * Real.sqrt 2 := by
            rw [inv_mul_cancel₀ hp.ne', one_mul]
          _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by rw [← mul_assoc]
          _ = (Real.sqrt 2)⁻¹ * 2 := by rw [hs]
      rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), one_div]
      exact hx
    simp_rw [hf]
    apply Complex.ext
    · simp
    · simp [Complex.mul_im]
  have hunit_re : (Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))).re =
      1 / Real.sqrt 2 := by
    have hh := congrArg Complex.re hunit
    simpa only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, one_mul, sub_zero] using hh
  have hunit_im : (Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))).im =
      -(1 / Real.sqrt 2) := by
    have hh := congrArg Complex.im hunit
    simpa only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, sub_zero, zero_add,
      zero_sub] using hh
  have hnorm : ‖-(Complex.I * (a : ℂ))‖ = a := by
    rw [norm_neg, Complex.norm_mul]
    simp [abs_of_pos ha]
  have hre : (-(Complex.I * (a : ℂ))).re = 0 := by simp
  have him : (-(Complex.I * (a : ℂ))).im = -a := by simp
  have hroot : Real.sqrt (a / 2) = Real.sqrt a / Real.sqrt 2 :=
    Real.sqrt_div ha.le 2
  apply Complex.ext
  · rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num, Complex.cpow_inv_two_re,
      hnorm, hre]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hunit_re]
    simp only [mul_zero, sub_zero, add_zero]
    rw [hroot, div_eq_mul_inv]
    ring
  · rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num, Complex.cpow_inv_two_im_eq_neg_sqrt]
    · rw [hnorm, hre]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hunit_im]
      simp only [zero_mul, add_zero, sub_zero]
      rw [hroot, div_eq_mul_inv]
      ring
    · rw [him]
      exact neg_lt_zero.mpr ha

theorem main : h2fRootLimit := by
  intro T hT
  let a : ℝ := Real.pi / T
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos Real.pi_pos hT
  have hden : Filter.Tendsto (fun ε : ℝ => (ε : ℂ) + Complex.I * (T : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I * (T : ℂ))) := by
    have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (continuousAt_id.tendsto).mono_left nhdsWithin_le_nhds
    have hcast : Filter.Tendsto (fun ε : ℝ => (ε : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hid
    simpa using hcast.add_const (Complex.I * (T : ℂ))
  have hden0 : Complex.I * (T : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne')
  have hbase : Filter.Tendsto (fun ε : ℝ => (Real.pi : ℂ) / ((ε : ℂ) + Complex.I * (T : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi : ℂ) / (Complex.I * (T : ℂ)))) :=
    tendsto_const_nhds.div hden hden0
  have hlimval : (Real.pi : ℂ) / (Complex.I * (T : ℂ)) =
      -(Complex.I * (a : ℂ)) := by
    dsimp [a]
    push_cast
    field_simp [Complex.I_ne_zero, (Complex.ofReal_ne_zero.mpr hT.ne')]
    simp [Complex.I_sq]
  have himne : (-(Complex.I * (a : ℂ))).im ≠ 0 := by
    simp [ha.ne']
  have hslit : (-(Complex.I * (a : ℂ))) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr himne)
  have hslitbase : ((Real.pi : ℂ) / (Complex.I * (T : ℂ))) ∈ Complex.slitPlane := by
    rw [hlimval]
    exact hslit
  have hpow : Filter.Tendsto
      (fun ε : ℝ => ((Real.pi : ℂ) / ((ε : ℂ) + Complex.I * (T : ℂ))) ^ (1 / 2 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((Real.pi : ℂ) / (Complex.I * (T : ℂ))) ^ (1 / 2 : ℂ))) := by
    exact hbase.cpow tendsto_const_nhds hslitbase
  have hlimit_eq : ((Real.pi : ℂ) / (Complex.I * (T : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / T) : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
    rw [hlimval]
    simpa [a] using h2f_root_value_aux a ha
  simpa only [hlimit_eq] using hpow


end SphereLib.Slepian.Internal.TotalVariance.Fresnel.RootLimit
