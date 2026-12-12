import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Crossing.PolarCrossingIntegral
import SphereLib.Internal.Crossing.CapStripIntegralBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-! leaf SHELLTRANS3_st_hemicross of blueprint SHELLTRANS3 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.HemisphereCrossingEstimate

-- SHELLTRANS3_st_hemicross: crossingBound for the hemisphere H = {p | p.1 <= pi/2} with P = 2*pi.
-- Strategy: on the integration box the indicator of H agrees with that of the cap complement
-- {p | cos(pi/2) <= cos p.1}, so the exact cap-polar identity CAPPOLAR_whole.main at Theta = pi/2
-- applies.  Its radial slice int_0^{pi/2} sin t * A t d dt is exactly int_{cos(pi/2)}^1 cfWidth d x dx,
-- which CAPFBOUND_whole.cf_small at Theta = pi/2 bounds by 4 * sin(pi/2) * d = 4 d.  This is the
-- pointwise bound needed to compare with the right-hand side 4 * (2 pi) * int g u * u * sin u.

theorem hemi_pi_pos : (0:ℝ) ≤ Real.pi := Real.pi_pos.le

theorem hemi_pi_half_le : (0:ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]

theorem hemi_chi {θ φ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    ({p : ℝ × ℝ | p.1 ≤ Real.pi / 2}).indicator (fun _ => (1:ℝ)) (θ, φ)
      = ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1}).indicator (fun _ => (1:ℝ)) (θ, φ) := by
  have hiff : (θ ≤ Real.pi / 2) ↔ (Real.cos (Real.pi / 2) ≤ Real.cos θ) :=
    (SphereLib.Internal.Crossing.PolarCrossingIntegral.my_cos_le_iff (Θ := Real.pi / 2) (θ := θ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h0 hπ).1.symm
  by_cases h : θ ≤ Real.pi / 2
  · have hc : Real.cos (Real.pi / 2) ≤ Real.cos θ := hiff.mp h
    have m1 : (θ, φ) ∈ ({p : ℝ × ℝ | p.1 ≤ Real.pi / 2}) := by simpa using h
    have m2 : (θ, φ) ∈ ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1}) := by simpa using hc
    rw [Set.indicator_of_mem m1, Set.indicator_of_mem m2]
  · have hc : ¬ (Real.cos (Real.pi / 2) ≤ Real.cos θ) := fun hh => h (hiff.mpr hh)
    have m1 : (θ, φ) ∉ ({p : ℝ × ℝ | p.1 ≤ Real.pi / 2}) := by simpa using h
    have m2 : (θ, φ) ∉ ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1}) := by simpa using hc
    rw [Set.indicator_of_notMem m1, Set.indicator_of_notMem m2]

/-- The radial crossing profile of the hemisphere boundary in the variables of the cap-polar
identity: the integrand of the distance-`d` slice for a base point of colatitude `t`. -/
noncomputable def hemiW (t d : ℝ) : ℝ :=
  Real.sin t * (2 * Real.pi - 2 * Real.arccos
    ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))

/-- The distance slice of the crossing integral. -/
noncomputable def hemiI (d : ℝ) : ℝ := ∫ t in (0:ℝ)..(Real.pi / 2), hemiW t d

/-- The cap width profile of the hemisphere boundary, with cap height `cos (pi / 2) = 0`. -/
noncomputable def cfW (d x : ℝ) : ℝ :=
  SphereLib.Internal.Crossing.CapStripIntegralBound.cfWidth (Real.cos (Real.pi / 2)) d x

theorem hemiW_measurable (d : ℝ) : Measurable (fun t : ℝ => hemiW t d) := by
  show Measurable (fun t : ℝ => Real.sin t * (2 * Real.pi - 2 * Real.arccos
    ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))))
  fun_prop

theorem hemiW_uncurry_measurable : Measurable (Function.uncurry (fun t d : ℝ => hemiW t d)) := by
  show Measurable (fun p : ℝ × ℝ =>
    Real.sin p.1 * (2 * Real.pi - 2 * Real.arccos
      ((Real.cos (Real.pi / 2) - Real.cos p.1 * Real.cos p.2) / (Real.sin p.1 * Real.sin p.2))))
  fun_prop

theorem hemiI_meas : Measurable hemiI := by
  have h1 : hemiI
      = (fun d : ℝ => ∫ t, hemiW t d ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (Real.pi / 2)))) := by
    funext d
    exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  rw [h1]
  exact (MeasureTheory.StronglyMeasurable.integral_prod_left
    hemiW_uncurry_measurable.stronglyMeasurable).measurable

theorem hemiW_abs_le (t d : ℝ) : |hemiW t d| ≤ 2 * Real.pi := by
  have ha : 0 ≤ Real.arccos
      ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)) :=
    Real.arccos_nonneg _
  have hb : Real.arccos
      ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)) ≤ Real.pi :=
    Real.arccos_le_pi _
  have hcore : 0 ≤ 2 * Real.pi - 2 * Real.arccos
      ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)) := by linarith
  have hcore2 : 2 * Real.pi - 2 * Real.arccos
      ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)) ≤ 2 * Real.pi := by
    linarith
  show |Real.sin t * (2 * Real.pi - 2 * Real.arccos
      ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))| ≤ 2 * Real.pi
  rw [abs_mul, abs_of_nonneg hcore]
  have hs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hmul : |Real.sin t| * (2 * Real.pi - 2 * Real.arccos
      ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))
      ≤ 1 * (2 * Real.pi) :=
    mul_le_mul hs hcore2 hcore (by norm_num)
  linarith

theorem hemiI_abs_bound (d : ℝ) : |hemiI d| ≤ Real.pi ^ 2 := by
  have him : IntervalIntegrable (fun t => hemiW t d) MeasureTheory.volume 0 (Real.pi / 2) :=
    SphereLib.Internal.Crossing.CapStripIntegralBound.cf_bdd (hemiW_measurable d)
      (fun t => by rw [Real.norm_eq_abs]; exact hemiW_abs_le t d) 0 (Real.pi / 2)
  have habs : |hemiI d| ≤ ∫ t in (0:ℝ)..(Real.pi / 2), |hemiW t d| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
  have hmono : (∫ t in (0:ℝ)..(Real.pi / 2), |hemiW t d|)
      ≤ ∫ t in (0:ℝ)..(Real.pi / 2), 2 * Real.pi :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) him.abs intervalIntegrable_const
      (fun t _ => hemiW_abs_le t d)
  have hconst : (∫ t in (0:ℝ)..(Real.pi / 2), 2 * Real.pi) = Real.pi ^ 2 := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  linarith

theorem hemiW_eq_cfW {t d : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    hemiW t d = Real.sin t * cfW d (Real.cos t) := by
  show Real.sin t * (2 * Real.pi - 2 * Real.arccos
      ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))
    = Real.sin t * (2 * Real.pi - 2 * Real.arccos
      ((Real.cos (Real.pi / 2) - Real.cos t * Real.cos d) /
        (SphereLib.Internal.Crossing.CapStripIntegralBound.cfRho (Real.cos t) * Real.sin d)))
  rw [SphereLib.Internal.Crossing.CapStripIntegralBound.cf_rho_cos ht0 htπ]

theorem hemi_subst (d : ℝ) :
    (∫ t in (0:ℝ)..(Real.pi / 2), Real.sin t * cfW d (Real.cos t))
      = ∫ x in (Real.cos (Real.pi / 2))..1, cfW d x := by
  have hsub : (∫ t in (0:ℝ)..(Real.pi / 2), cfW d (Real.cos t) * (- Real.sin t))
      = (∫ y in (Real.cos (0:ℝ))..(Real.cos (Real.pi / 2)), cfW d y) :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (a := 0) (b := Real.pi / 2) (f := Real.cos) (f' := fun x => - Real.sin x) (g := fun x => cfW d x)
      (hf := Real.continuous_cos.continuousOn)
      (hff' := fun x _ => by simpa using Real.hasDerivAt_cos x)
      (hf' := fun x hx => by
        have hp : (0:ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
        have hx' : x ∈ Set.Ioo (0:ℝ) (Real.pi / 2) := by
          rw [min_eq_left hp, max_eq_right hp] at hx
          exact hx
        have hsn : 0 ≤ Real.sin x :=
          Real.sin_nonneg_of_mem_Icc ⟨hx'.1.le, le_trans hx'.2.le (by linarith [Real.pi_pos])⟩
        linarith)
  have h2 : (∫ t in (0:ℝ)..(Real.pi / 2), Real.sin t * cfW d (Real.cos t))
      = - (∫ t in (0:ℝ)..(Real.pi / 2), cfW d (Real.cos t) * (- Real.sin t)) := by
    have h2a : (∫ t in (0:ℝ)..(Real.pi / 2), cfW d (Real.cos t) * (- Real.sin t))
        = ∫ t in (0:ℝ)..(Real.pi / 2), - (Real.sin t * cfW d (Real.cos t)) := by
      refine intervalIntegral.integral_congr ?_
      intro t _
      ring
    rw [h2a, intervalIntegral.integral_neg, neg_neg]
  have h3 : - (∫ y in (Real.cos (0:ℝ))..(Real.cos (Real.pi / 2)), cfW d y)
      = ∫ y in (Real.cos (Real.pi / 2))..(Real.cos (0:ℝ)), cfW d y :=
    (intervalIntegral.integral_symm (Real.cos (0:ℝ)) (Real.cos (Real.pi / 2))).symm
  rw [h2, hsub, h3, Real.cos_zero]

theorem hemi_slice_eq_width (d : ℝ) :
    hemiI d = ∫ x in (Real.cos (Real.pi / 2))..1, cfW d x := by
  have hconv : hemiI d = ∫ t in (0:ℝ)..(Real.pi / 2), Real.sin t * cfW d (Real.cos t) := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    have he : Set.uIcc (0:ℝ) (Real.pi / 2) = Set.Icc (0:ℝ) (Real.pi / 2) :=
      Set.uIcc_of_le (by linarith [Real.pi_pos])
    rw [he] at ht
    exact hemiW_eq_cfW ht.1 (le_trans ht.2 (by linarith [Real.pi_pos]))
  rw [hconv, hemi_subst]

theorem hemi_I_bound (d : ℝ) (hd : 0 < d) (hd' : d < Real.pi) : hemiI d ≤ 4 * d := by
  rw [hemi_slice_eq_width]
  have hcf := SphereLib.Internal.Crossing.CapStripIntegralBound.cf_small (Real.pi / 2) d
    (by linarith [Real.pi_pos]) (le_refl (Real.pi / 2)) hd hd'
  have hA : (4:ℝ) * Real.sin (Real.pi / 2) * d = 4 * d := by
    rw [Real.sin_pi_div_two]
    ring
  rw [← hA]
  exact hcf

theorem hemi_integrable {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ d ∈ Set.Icc (0:ℝ) Real.pi, ‖f d‖ ≤ M) :
    IntervalIntegrable f MeasureTheory.volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) ?_ hf.aestronglyMeasurable ?_
  · exact (measure_Ioc_lt_top (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := Real.pi)).ne
  · refine (MeasureTheory.ae_restrict_iff ?_).mpr ?_
    · exact measurableSet_le hf.norm measurable_const
    · exact Filter.Eventually.of_forall (fun d hd => hM d ⟨hd.1.le, hd.2⟩)

theorem main : SphereLib.Slepian.crossingBound {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} (2 * Real.pi) := by
  intro g hg hg0 hgB
  obtain ⟨B, hBg⟩ := hgB
  have hBpos : 0 ≤ B := le_trans (hg0 0) (hBg 0)
  have hpi0 : (0:ℝ) ≤ Real.pi := Real.pi_pos.le
  have h2pi0 : (0:ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  -- step 1: the four-fold crossing integral with the hemisphere equals the one for the
  -- cap-complement region {p | cos(pi/2) <= cos p.1}
  have hpt2 : ∀ (θ φ θ' φ' : ℝ),
      θ ∈ Set.Icc (0:ℝ) Real.pi → θ' ∈ Set.Icc (0:ℝ) Real.pi →
      (({p : ℝ × ℝ | p.1 ≤ Real.pi / 2}).indicator (fun _ => (1:ℝ)) (θ, φ) *
        (1 - ({p : ℝ × ℝ | p.1 ≤ Real.pi / 2}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      = (({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1}).indicator (fun _ => (1:ℝ)) (θ, φ) *
        (1 - ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') := by
    intro θ φ θ' φ' hθ hθ'
    rw [hemi_chi (θ := θ) (φ := φ) hθ.1 hθ.2, hemi_chi (θ := θ') (φ := φ') hθ'.1 hθ'.2]
  have hLHS :
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          ({p : ℝ × ℝ | p.1 ≤ Real.pi / 2}).indicator (fun _ => (1:ℝ)) (θ, φ) *
            (1 - ({p : ℝ × ℝ | p.1 ≤ Real.pi / 2}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1}).indicator (fun _ => (1:ℝ)) (θ, φ) *
            (1 - ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') := by
    have hbb : ∀ x ∈ Set.uIcc (0:ℝ) Real.pi, x ∈ Set.Icc (0:ℝ) Real.pi := by
      intro x hx
      have he : Set.uIcc (0:ℝ) Real.pi = Set.Icc (0:ℝ) Real.pi :=
        Set.uIcc_of_le (by linarith [Real.pi_pos])
      rw [he] at hx
      exact hx
    refine intervalIntegral.integral_congr ?_
    intro θ hθ
    refine intervalIntegral.integral_congr ?_
    intro φ hφ
    refine intervalIntegral.integral_congr ?_
    intro θ' hθ'
    refine intervalIntegral.integral_congr ?_
    intro φ' hφ'
    exact hpt2 θ φ θ' φ' (hbb θ hθ) (hbb θ' hθ')
  -- step 2: the exact cap-polar identity at Theta = pi/2
  have hP := SphereLib.Internal.Crossing.PolarCrossingIntegral.main (Real.pi / 2) g
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hg hg0 ⟨B, hBg⟩
  have hP' :
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1}).indicator (fun _ => (1:ℝ)) (θ, φ) *
            (1 - ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      = (∫ d in (0:ℝ)..Real.pi, g d * (2 * Real.pi * hemiI d) * Real.sin d) := hP
  -- step 3: pointwise comparison of the two radial integrands
  have hpt : ∀ d ∈ Set.Icc (0:ℝ) Real.pi,
      g d * (2 * Real.pi * hemiI d) * Real.sin d ≤ g d * (2 * Real.pi * (4 * d)) * Real.sin d := by
    intro d hd
    by_cases hs : Real.sin d = 0
    · rw [hs, mul_zero, mul_zero]
    · have hd0 : 0 < d := by
        by_contra hc
        have hle : d ≤ 0 := le_of_not_gt hc
        exact hs (by rw [le_antisymm hle hd.1, Real.sin_zero])
      have hdπ : d < Real.pi := by
        by_contra hc
        have hge : Real.pi ≤ d := le_of_not_gt hc
        exact hs (by rw [le_antisymm hd.2 hge, Real.sin_pi])
      have hIb : hemiI d ≤ 4 * d := hemi_I_bound d hd0 hdπ
      have h2 : 2 * Real.pi * hemiI d ≤ 2 * Real.pi * (4 * d) :=
        mul_le_mul_of_nonneg_left hIb h2pi0
      have hg0d : 0 ≤ g d := hg0 d
      have hs0 : 0 ≤ Real.sin d := Real.sin_nonneg_of_mem_Icc hd
      have h3 : g d * (2 * Real.pi * hemiI d) ≤ g d * (2 * Real.pi * (4 * d)) :=
        mul_le_mul_of_nonneg_left h2 hg0d
      exact mul_le_mul_of_nonneg_right h3 hs0
  -- step 4: measurability, bounds and integrability of the two radial integrands
  have hm1 : Measurable (fun d : ℝ => g d * (2 * Real.pi * hemiI d) * Real.sin d) :=
    (hg.mul (hemiI_meas.const_mul (2 * Real.pi))).mul Real.continuous_sin.measurable
  have hm2 : Measurable (fun d : ℝ => g d * (2 * Real.pi * (4 * d)) * Real.sin d) := by
    fun_prop
  have hbnd1 : ∀ d : ℝ, ‖g d * (2 * Real.pi * hemiI d) * Real.sin d‖ ≤ B * (2 * Real.pi * Real.pi ^ 2) := by
    intro d
    have hg1 : |g d| = g d := abs_of_nonneg (hg0 d)
    have hI1 : |2 * Real.pi * hemiI d| = 2 * Real.pi * |hemiI d| := by
      rw [abs_mul, abs_of_nonneg h2pi0]
    have hI2 : |hemiI d| ≤ Real.pi ^ 2 := hemiI_abs_bound d
    have hs1 : |Real.sin d| ≤ 1 := Real.abs_sin_le_one d
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hg1, hI1]
    have a1 : g d * (2 * Real.pi * |hemiI d|) ≤ B * (2 * Real.pi * (Real.pi ^ 2)) := by
      refine mul_le_mul (hBg d) ?_ (mul_nonneg h2pi0 (abs_nonneg _)) hBpos
      exact mul_le_mul_of_nonneg_left hI2 h2pi0
    have a2 : g d * (2 * Real.pi * |hemiI d|) * |Real.sin d|
        ≤ B * (2 * Real.pi * (Real.pi ^ 2)) * 1 :=
      mul_le_mul a1 hs1 (abs_nonneg _)
        (mul_nonneg hBpos (mul_nonneg h2pi0 (pow_nonneg hpi0 2)))
    have a3 : B * (2 * Real.pi * (Real.pi ^ 2)) * 1 = B * (2 * Real.pi * Real.pi ^ 2) := by ring
    rw [a3] at a2
    exact a2
  have hbnd2 : ∀ d ∈ Set.Icc (0:ℝ) Real.pi,
      ‖g d * (2 * Real.pi * (4 * d)) * Real.sin d‖ ≤ B * (2 * Real.pi * (4 * Real.pi)) := by
    intro d hd
    have hg1 : |g d| = g d := abs_of_nonneg (hg0 d)
    have hnn : (0:ℝ) ≤ 2 * Real.pi * (4 * d) :=
      mul_nonneg h2pi0 (mul_nonneg (by norm_num) hd.1)
    have hs1 : |Real.sin d| ≤ 1 := Real.abs_sin_le_one d
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hg1, abs_of_nonneg hnn]
    have a1 : g d * (2 * Real.pi * (4 * d)) ≤ B * (2 * Real.pi * (4 * Real.pi)) := by
      refine mul_le_mul (hBg d) ?_ hnn hBpos
      nlinarith [hd.2]
    have a2 : g d * (2 * Real.pi * (4 * d)) * |Real.sin d|
        ≤ B * (2 * Real.pi * (4 * Real.pi)) * 1 :=
      mul_le_mul a1 hs1 (abs_nonneg _)
        (mul_nonneg hBpos (mul_nonneg h2pi0 (mul_nonneg (by norm_num) hpi0)))
    have a3 : B * (2 * Real.pi * (4 * Real.pi)) * 1 = B * (2 * Real.pi * (4 * Real.pi)) := by ring
    rw [a3] at a2
    exact a2
  have hfi1 : IntervalIntegrable (fun d => g d * (2 * Real.pi * hemiI d) * Real.sin d)
      MeasureTheory.volume 0 Real.pi :=
    hemi_integrable hm1 (fun d _ => hbnd1 d)
  have hfi2 : IntervalIntegrable (fun d => g d * (2 * Real.pi * (4 * d)) * Real.sin d)
      MeasureTheory.volume 0 Real.pi :=
    hemi_integrable hm2 hbnd2
  have hmono : (∫ d in (0:ℝ)..Real.pi, g d * (2 * Real.pi * hemiI d) * Real.sin d)
      ≤ (∫ d in (0:ℝ)..Real.pi, g d * (2 * Real.pi * (4 * d)) * Real.sin d) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hfi1 hfi2 ?_
    intro d hd
    exact hpt d hd
  -- step 5: assemble
  calc
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        ({p : ℝ × ℝ | p.1 ≤ Real.pi / 2}).indicator (fun _ => (1:ℝ)) (θ, φ) *
          (1 - ({p : ℝ × ℝ | p.1 ≤ Real.pi / 2}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
        = (∫ d in (0:ℝ)..Real.pi, g d * (2 * Real.pi * hemiI d) * Real.sin d) := by
            rw [hLHS]
            exact hP'
    _ ≤ (∫ d in (0:ℝ)..Real.pi, g d * (2 * Real.pi * (4 * d)) * Real.sin d) := hmono
    _ = 4 * (2 * Real.pi) * ∫ u in (0:ℝ)..Real.pi, g u * u * Real.sin u := by
        have hconv : (fun d : ℝ => g d * (2 * Real.pi * (4 * d)) * Real.sin d)
            = (fun d => 4 * (2 * Real.pi) * (g d * d * Real.sin d)) := by
          funext d
          ring
        rw [hconv, intervalIntegral.integral_const_mul]


end SphereLib.Internal.Region.RegionMomentShellTransfer.HemisphereCrossingEstimate
