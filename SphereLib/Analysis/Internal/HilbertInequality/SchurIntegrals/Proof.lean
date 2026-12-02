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

/-! The proof of `HilbertInequality.SchurIntegrals`. -/

namespace SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals.Proof

theorem p131_integral (a R : ℝ) (ha : 0 < a) (hR : 0 < R) :
    (∫ w in (0 : ℝ)..R, Real.sqrt (a / w) / (Real.pi * (a + w))) =
      (2 / Real.pi) * Real.arctan (Real.sqrt (R / a)) := by
  let f : ℝ → ℝ := fun w => Real.sqrt (a / w) / (Real.pi * (a + w))
  let g : ℝ → ℝ := fun w => w ^ (-(1 / 2 : ℝ)) * (Real.sqrt a / (Real.pi * (a + w)))
  let F : ℝ → ℝ := fun w => (2 / Real.pi) * Real.arctan (Real.sqrt w / Real.sqrt a)
  have hp : IntervalIntegrable (fun w : ℝ => w ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 R := by
    exact intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (by norm_num)
  have hden : Continuous (fun w : ℝ => Real.pi * (a + w)) := by
    exact continuous_const.mul (continuous_const.add continuous_id)
  have hc : ContinuousOn (fun w : ℝ => Real.sqrt a / (Real.pi * (a + w))) (Set.uIcc 0 R) := by
    refine ContinuousOn.div continuousOn_const hden.continuousOn ?_
    intro w hw
    have hw' : w ∈ Set.Icc (0 : ℝ) R := by
      simpa [Set.uIcc_of_le hR.le] using hw
    exact ne_of_gt (mul_pos Real.pi_pos (add_pos_of_pos_of_nonneg ha hw'.1))
  have hg : IntervalIntegrable g MeasureTheory.volume 0 R := by
    dsimp [g]
    exact hp.mul_continuousOn hc
  have heq : ∀ w ∈ Set.Ioo (0 : ℝ) R, f w = g w := by
    intro w hw
    have hpow : w ^ (-(1 / 2 : ℝ)) = (Real.sqrt w)⁻¹ := by
      rw [Real.rpow_neg hw.1.le, ← Real.sqrt_eq_rpow]
    dsimp [f, g]
    rw [Real.sqrt_div ha.le, hpow]
    field_simp [Real.sqrt_ne_zero'.mpr hw.1, Real.pi_pos.ne',
      (ne_of_gt (mul_pos Real.pi_pos (add_pos_of_pos_of_nonneg ha hw.1.le)))]
  have hf : IntervalIntegrable f MeasureTheory.volume 0 R := by
    apply hg.congr_uIoo
    intro w hw
    have hw' : w ∈ Set.Ioo (0 : ℝ) R := by
      simpa [Set.uIoo_of_le hR.le] using hw
    exact (heq w hw').symm
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) R, HasDerivAt F (f x) x := by
    intro x hx
    have hs : HasDerivAt (fun y : ℝ => Real.sqrt y / Real.sqrt a)
        ((1 / (2 * Real.sqrt x)) / Real.sqrt a) x :=
      (Real.hasDerivAt_sqrt (ne_of_gt hx.1)).div_const (Real.sqrt a)
    have hcomp := (Real.hasDerivAt_arctan (Real.sqrt x / Real.sqrt a)).comp x hs
    have hscale := hcomp.const_mul (2 / Real.pi)
    have hval : (2 / Real.pi) *
        ((1 / (1 + (Real.sqrt x / Real.sqrt a) ^ 2)) *
          ((1 / (2 * Real.sqrt x)) / Real.sqrt a)) = f x := by
      dsimp [f]
      rw [Real.sqrt_div ha.le, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hx.1.le]
      field_simp [Real.sqrt_ne_zero'.mpr ha, Real.sqrt_ne_zero'.mpr hx.1,
        Real.pi_pos.ne',
        (ne_of_gt (mul_pos Real.pi_pos (add_pos_of_pos_of_nonneg ha hx.1.le)))]
      rw [Real.sq_sqrt ha.le]
    convert hscale using 1
    · dsimp [F]
    · exact hval.symm
  have hcont : Continuous F := by
    dsimp [F]
    fun_prop
  have hleft : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [F] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)) ≤ nhds (0 : ℝ))
  have hright : Filter.Tendsto F (nhdsWithin R (Set.Iio R))
      (nhds ((2 / Real.pi) * Real.arctan (Real.sqrt (R / a)))) := by
    have h := (hcont.continuousAt (x := R)).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin R (Set.Iio R) ≤ nhds R)
    simpa [F, Real.sqrt_div hR.le] using h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    hR hderiv hf hleft hright
  have hF0 : F 0 = 0 := by simp [F]
  simpa [f, hF0] using hFTC

theorem main : ∀ (R₁ R₂ u v : ℝ), 0 < R₁ → 0 < R₂ → 0 < u → 0 < v →
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₂ / u)) ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₁ / v)) ∧
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) ≤ 1 ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) ≤ 1 := by
  intro R₁ R₂ u v hR₁ hR₂ hu hv
  have h₁ := p131_integral u R₂ hu hR₂
  have h₂ := p131_integral v R₁ hv hR₁
  constructor
  · exact h₁
  constructor
  · exact h₂
  constructor
  · rw [h₁]
    have hp : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have ht := mul_lt_mul_of_pos_left
      (Real.arctan_lt_pi_div_two (Real.sqrt (R₂ / u))) hp
    have hc : (2 / Real.pi) * (Real.pi / 2) = 1 := by
      field_simp [Real.pi_pos.ne']
    exact le_of_lt (by rw [← hc]; exact ht)
  · rw [h₂]
    have hp : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have ht := mul_lt_mul_of_pos_left
      (Real.arctan_lt_pi_div_two (Real.sqrt (R₁ / v))) hp
    have hc : (2 / Real.pi) * (Real.pi / 2) = 1 := by
      field_simp [Real.pi_pos.ne']
    exact le_of_lt (by rw [← hc]; exact ht)


end SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals.Proof
