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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.PowerIntegrable`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.PowerIntegrable

theorem t2Cut_bounds (c y : ℝ) :
    0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y ∧
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y ≤ 1 := by
  unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut
  split_ifs <;> norm_num

theorem t2Area_stronglyMeasurable {c : ℝ} (hc : c ≤ 1) :
    MeasureTheory.StronglyMeasurable
      (fun r : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r) := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot p.1.2 (Real.cos p.1.1) p.2)
  have hdot : Continuous
      (fun p : (ℝ × ℝ) × ℝ =>
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot p.1.2 (Real.cos p.1.1) p.2) := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    fun_prop
  have hF : Measurable F := by
    dsimp [F, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut]
    exact Measurable.ite (measurableSet_lt hdot.measurable measurable_const)
      measurable_const measurable_const
  let μφ : MeasureTheory.Measure ℝ :=
    MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let μx : MeasureTheory.Measure ℝ :=
    MeasureTheory.volume.restrict (Set.Ioc c 1)
  have hFsm : MeasureTheory.StronglyMeasurable F := hF.stronglyMeasurable
  have hInner : MeasureTheory.StronglyMeasurable
      (fun z : ℝ × ℝ => ∫ φ, F (z, φ) ∂μφ) :=
    hFsm.integral_prod_right'
  have hArea' : MeasureTheory.StronglyMeasurable
      (fun r : ℝ => ∫ x, (∫ φ, F ((r, x), φ) ∂μφ) ∂μx) :=
    hInner.integral_prod_right'
  have heq :
      (fun r : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r) =
        (fun r : ℝ => ∫ x, (∫ φ, F ((r, x), φ) ∂μφ) ∂μx) := by
    funext r
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area
    simp only [intervalIntegral.integral_of_le hc,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rfl
  rw [heq]
  exact hArea'

theorem t2Area_norm_bound {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (r : ℝ) :
    ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r‖ ≤ 2 * Real.pi := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hinner : ∀ x : ℝ,
      ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)
            ∂MeasureTheory.volume‖ ≤ 2 * Real.pi := by
    intro x
    calc
      _ ≤ 1 * |(2 * Real.pi) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (by
          intro φ hφ
          have hb := t2Cut_bounds c
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
      _ = 2 * Real.pi := by rw [sub_zero, abs_of_pos hpi]; ring
  calc
    ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r‖ =
        ‖∫ x in c..1,
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
              (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)
              ∂MeasureTheory.volume‖ := rfl
    _ ≤ (2 * Real.pi) * |1 - c| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.pi) (by
        intro x hx
        exact hinner x)
    _ ≤ 2 * Real.pi := by
      have habs : |1 - c| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left habs
          (show 0 ≤ 2 * Real.pi by positivity))

theorem t2Kernel_continuous (L : ℕ) :
    Continuous (fun r : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r) := by
  unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel
  fun_prop

theorem main (Θ : ℝ) (L : ℕ) (hΘ : Real.cos Θ ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Power Θ L)
      MeasureTheory.volume 0 Real.pi := by
  let c : ℝ := Real.cos Θ
  have hc0 : 0 ≤ c := hΘ.1
  have hc1 : c ≤ 1 := hΘ.2
  have hareaSM : MeasureTheory.StronglyMeasurable
      (fun r : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r) :=
    t2Area_stronglyMeasurable hc1
  have hsinSM : MeasureTheory.StronglyMeasurable (fun r : ℝ => Real.sin r) :=
    Real.continuous_sin.stronglyMeasurable
  have hkernelC : Continuous
      (fun r : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r) :=
    t2Kernel_continuous L
  have hkernelSM : MeasureTheory.StronglyMeasurable
      (fun r : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r) :=
    hkernelC.stronglyMeasurable
  have hpowerSM : MeasureTheory.StronglyMeasurable
      (fun r : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Power Θ L r) := by
    change MeasureTheory.StronglyMeasurable
      (fun r : ℝ =>
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r * Real.sin r /
          (8 * Real.pi)) *
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r) ^ 2)
    exact ((hareaSM.mul hsinSM).mul_const ((8 * Real.pi)⁻¹)).mul
      (hkernelSM.pow 2)
  have hkernelBound : ∃ K : ℝ, 0 ≤ K ∧
      ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
        ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r‖ ≤ K := by
    have hcont : Continuous
        (fun r : ℝ => ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r‖) :=
      hkernelC.norm
    have hbdd : BddAbove
        ((fun r : ℝ => ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r‖) ''
          Set.Icc (0 : ℝ) Real.pi) :=
      isCompact_Icc.bddAbove_image hcont.continuousOn
    rcases hbdd with ⟨K, hK⟩
    refine ⟨max K 0, le_max_right _ _, ?_⟩
    intro r hr
    have hmem : ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r‖ ∈
        (fun x : ℝ => ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L x‖) ''
          Set.Icc (0 : ℝ) Real.pi := ⟨r, hr, rfl⟩
    exact (hK hmem).trans (le_max_left _ _)
  rcases hkernelBound with ⟨K, hK0, hK⟩
  have hsinBound : ∀ r : ℝ, ‖Real.sin r‖ ≤ 1 := by
    intro r
    simpa [Real.norm_eq_abs] using Real.abs_sin_le_one r
  have hpoint : ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Power Θ L r‖ ≤
        (2 * Real.pi) * (K + 1) ^ 2 := by
    intro r hr
    have ha := t2Area_norm_bound hc0 hc1 r
    have hs := hsinBound r
    have hk := hK r hr
    have hden : 1 ≤ ‖(8 * Real.pi : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hnorm :
        ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Power Θ L r‖ =
          (‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r‖ * ‖Real.sin r‖ /
            ‖(8 * Real.pi : ℝ)‖) *
            ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r‖ ^ 2 := by
      simp [c, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Power,
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Weight, norm_mul, norm_div, norm_pow]
    rw [hnorm]
    have hfrac :
        (‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r‖ * ‖Real.sin r‖ /
          ‖(8 * Real.pi : ℝ)‖) ≤ (2 * Real.pi) := by
      apply (div_le_iff₀ (by linarith [hden] : 0 < ‖(8 * Real.pi : ℝ)‖)).2
      have hprod := mul_le_mul ha hs (norm_nonneg (Real.sin r))
        (show 0 ≤ 2 * Real.pi by positivity)
      have hlarge : 2 * Real.pi ≤ (2 * Real.pi) * ‖(8 * Real.pi : ℝ)‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hden
          (show 0 ≤ 2 * Real.pi by positivity)]
      nlinarith
    have hk' : ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r‖ ≤ K + 1 := by
      linarith
    have hsq : ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r‖ ^ 2 ≤ (K + 1) ^ 2 := by
      nlinarith [norm_nonneg (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r), hK0]
    exact mul_le_mul hfrac hsq
      (sq_nonneg ‖SphereLib.Slepian.Internal.TotalVariance.Defs.t2Kernel L r‖)
      (show 0 ≤ 2 * Real.pi by positivity)
  have hint : MeasureTheory.IntegrableOn
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Power Θ L)
      (Set.Ioc (0 : ℝ) Real.pi) MeasureTheory.volume := by
    apply MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
      hpowerSM.aestronglyMeasurable ((2 * Real.pi) * (K + 1) ^ 2)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
    exact hpoint r (Set.Ioc_subset_Icc_self hr)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  exact hint


end SphereLib.Slepian.Internal.TotalVariance.PowerIntegrable
