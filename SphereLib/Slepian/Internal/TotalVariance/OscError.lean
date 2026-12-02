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

/-! The proof of `TotalVariance.OscError`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.OscError

noncomputable def t2OscQ (h : ℝ → ℝ) (x : ℝ) : ℝ := (h (x ^ 2) - h 0) / x
noncomputable def t2OscRem (h : ℝ → ℝ) (T v : ℝ) : ℝ := Real.sin (T * (1 - v)) * (h v - h 0) / Real.sqrt v
noncomputable def t2OscIntegrand (h : ℝ → ℝ) (T v : ℝ) : ℝ := Real.sin (T * (1 - v)) * h v / Real.sqrt v
noncomputable def t2OscCos (T x : ℝ) : ℝ := Real.cos (T * (1 - x ^ 2))
noncomputable def t2OscCosDer (T x : ℝ) : ℝ := -Real.sin (T * (1 - x ^ 2)) * (-2 * T * x)

lemma t2_diff_bound (h : ℝ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hh : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M)
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : |h v - h 0| ≤ M * v := by
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ h x := by
    intro x hx
    obtain ⟨_, d, hd, _⟩ := hh x hx
    exact hd.differentiableAt
  have hbnd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖deriv h x‖ ≤ M := by
    intro x hx
    obtain ⟨_, d, hd, hdM⟩ := hh x hx
    rw [hd.deriv]
    simpa [Real.norm_eq_abs] using hdM
  have hle := Convex.norm_image_sub_le_of_norm_deriv_le hderiv hbnd
    (convex_Icc (0 : ℝ) 1) hv (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
  rw [Real.norm_eq_abs] at hle
  simpa [abs_sub_comm, abs_of_nonneg hv.1] using hle

lemma t2_oscQ_bound (h : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hh : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |t2OscQ h x| ≤ M * x := by
  by_cases hx0 : x = 0
  · subst x
    simp [t2OscQ]
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hx2 : x ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hdiff := t2_diff_bound h M hM hh (x ^ 2) hx2
  rw [t2OscQ, abs_div, abs_of_pos hxpos]
  apply (div_le_iff₀ hxpos).2
  nlinarith

lemma t2_oscQ_contOn (h : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hh : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) :
    ContinuousOn (t2OscQ h) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hm1 : 0 < M + 1 := by linarith
    let δ : ℝ := ε / (M + 1)
    have hδ : 0 < δ := div_pos hε hm1
    refine ⟨δ, hδ, ?_⟩
    intro y hy hyδ
    have hb := t2_oscQ_bound h M hM hh y hy
    have hyid : dist y 0 = y := by simp [Real.dist_eq, abs_of_nonneg hy.1]
    have hylt : y < δ := by simpa [hyid] using hyδ
    have hprod : M * δ < ε := by
      dsimp [δ]
      have hn : M + 1 ≠ 0 := ne_of_gt hm1
      field_simp [hn]
      nlinarith [hε]
    have hdist : dist (t2OscQ h y) (t2OscQ h 0) = |t2OscQ h y| := by
      rw [Real.dist_eq, show t2OscQ h 0 = 0 by simp [t2OscQ], sub_zero]
    rw [hdist]
    calc
      |t2OscQ h y| ≤ M * y := hb
      _ ≤ M * δ := mul_le_mul_of_nonneg_left hylt.le hM
      _ < ε := hprod
  · have hx2 : x ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    obtain ⟨_, d, hd, _⟩ := hh (x ^ 2) hx2
    have hhc : ContinuousAt h (x ^ 2) := hd.continuousAt
    have hsquare : ContinuousAt (fun y : ℝ => y ^ 2) x := by fun_prop
    have hcomp : ContinuousAt (fun y : ℝ => h (y ^ 2)) x := by
      simpa only [Function.comp_def] using
        (ContinuousAt.comp (f := fun y : ℝ => y ^ 2) (g := h) hhc hsquare)
    have hnum : ContinuousAt (fun y : ℝ => h (y ^ 2) - h 0) x := hcomp.sub continuousAt_const
    have hqcont : ContinuousAt (t2OscQ h) x := by
      have ht := hnum.div continuousAt_id hx0
      change ContinuousAt (fun y : ℝ => (h (y ^ 2) - h 0) / y) x
      exact ht
    exact hqcont.continuousWithinAt

lemma t2_oscRem_bound (h : ℝ → ℝ) (M T v : ℝ) (hM : 0 ≤ M)
    (hh : ∀ z ∈ Set.Icc (0 : ℝ) 1, |h z| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d z ∧ |d| ≤ M)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : |t2OscRem h T v| ≤ M * Real.sqrt v := by
  by_cases hv0 : v = 0
  · subst v
    simp [t2OscRem]
  have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
  have hdiff := t2_diff_bound h M hM hh v hv
  have hs : |Real.sin (T * (1 - v))| ≤ 1 := Real.abs_sin_le_one _
  have hroot : 0 < Real.sqrt v := Real.sqrt_pos.2 hvpos
  rw [t2OscRem, abs_div, abs_of_pos hroot, abs_mul]
  apply (div_le_iff₀ hroot).2
  have hnum : |Real.sin (T * (1 - v))| * |h v - h 0| ≤ M * v := by
    calc
      |Real.sin (T * (1 - v))| * |h v - h 0| ≤ 1 * (M * v) :=
        mul_le_mul hs hdiff (abs_nonneg _) (by positivity [hM, hv.1])
      _ = M * v := by ring
  have hsqrt : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv.1
  nlinarith

lemma t2_oscRem_contOn (h : ℝ → ℝ) (M T : ℝ) (hM : 0 ≤ M)
    (hh : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) :
    ContinuousOn (t2OscRem h T) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hm1 : 0 < M + 1 := by linarith
    let a : ℝ := ε / (M + 1)
    have ha : 0 < a := div_pos hε hm1
    refine ⟨a ^ 2, sq_pos_of_pos ha, ?_⟩
    intro y hy hyδ
    have hyid : dist y 0 = y := by simp [Real.dist_eq, abs_of_nonneg hy.1]
    have hylt : y < a ^ 2 := by simpa [hyid] using hyδ
    have hslt : Real.sqrt y < a := (Real.sqrt_lt hy.1 ha.le).2 hylt
    have hb := t2_oscRem_bound h M T y hM hh hy
    have hdist : dist (t2OscRem h T y) (t2OscRem h T 0) = |t2OscRem h T y| := by
      rw [Real.dist_eq, show t2OscRem h T 0 = 0 by simp [t2OscRem], sub_zero]
    have hprod : M * a < ε := by
      dsimp [a]
      have hn : M + 1 ≠ 0 := ne_of_gt hm1
      field_simp [hn]
      nlinarith [hε]
    rw [hdist]
    calc
      |t2OscRem h T y| ≤ M * Real.sqrt y := hb
      _ ≤ M * a := mul_le_mul_of_nonneg_left hslt.le hM
      _ < ε := hprod
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    obtain ⟨_, d, hd, _⟩ := hh x hx
    have hnum : ContinuousAt (fun y : ℝ => Real.sin (T * (1 - y)) * (h y - h 0)) x := by
      have hc : ContinuousAt (fun y : ℝ => Real.sin (T * (1 - y))) x := by fun_prop
      exact hc.mul (hd.continuousAt.sub continuousAt_const)
    have hroot : ContinuousAt Real.sqrt x := Real.continuous_sqrt.continuousAt
    have hden : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hxpos)
    have hcont : ContinuousAt (t2OscRem h T) x := by
      have ht := hnum.div hroot hden
      change ContinuousAt (fun y : ℝ => Real.sin (T * (1 - y)) * (h y - h 0) / Real.sqrt y) x
      exact ht
    exact hcont.continuousWithinAt

lemma t2_oscQ_hasDerivAt (h : ℝ → ℝ) (x d : ℝ)
    (hd : HasDerivAt h d (x ^ 2)) (hxne : x ≠ 0) :
    HasDerivAt (t2OscQ h)
      ((d * (2 * x) * x - (h (x ^ 2) - h 0)) / x ^ 2) x := by
  have hsquare : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    · ext y
      simp
    · norm_num [id_eq] <;> ring
  have hcomp : HasDerivAt (fun y : ℝ => h (y ^ 2)) (d * (2 * x)) x := by
    exact HasDerivAt.comp (x := x) (h := fun y : ℝ => y ^ 2) (h₂ := h) hd hsquare
  have ht := (hcomp.sub_const (h 0)).div (hasDerivAt_id x) hxne
  convert ht using 1
  · funext y
    simp [t2OscQ, id]
  · simp [id]

lemma t2_oscQ_deriv_bound (h : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hh : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M)
    (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) : |deriv (t2OscQ h) x| ≤ 3 * M := by
  have hxpos : 0 < x := hx.1
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hx2 : x ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · nlinarith [mul_nonneg (le_of_lt hxpos) (sub_nonneg.mpr hx.2)]
  obtain ⟨_, d, hd, hdM⟩ := hh (x ^ 2) hx2
  have hq := t2_oscQ_hasDerivAt h x d hd hxne
  have hder : deriv (t2OscQ h) x = 2 * d - (h (x ^ 2) - h 0) / x ^ 2 := by
    rw [hq.deriv]
    field_simp <;> ring
  have hdiff := t2_diff_bound h M hM hh (x ^ 2) hx2
  have hx2pos : 0 < x ^ 2 := sq_pos_of_pos hxpos
  have hquot : |(h (x ^ 2) - h 0) / x ^ 2| ≤ M := by
    rw [abs_div, abs_of_pos hx2pos]
    apply (div_le_iff₀ hx2pos).2
    nlinarith
  rw [hder]
  calc
    |2 * d - (h (x ^ 2) - h 0) / x ^ 2|
        ≤ |2 * d| + |(h (x ^ 2) - h 0) / x ^ 2| := abs_sub _ _
    _ ≤ 2 * M + M := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    _ = 3 * M := by ring

lemma t2_oscQ_deriv_intervalIntegrable (h : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hh : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) :
    IntervalIntegrable (deriv (t2OscQ h)) MeasureTheory.volume 0 1 := by
  have hconst : IntervalIntegrable (fun _ : ℝ => 3 * M) MeasureTheory.volume 0 1 := intervalIntegrable_const
  have hmeas : MeasureTheory.AEStronglyMeasurable (deriv (t2OscQ h))
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    aestronglyMeasurable_deriv (t2OscQ h) (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1))
  have hle : (fun x : ℝ => ‖deriv (t2OscQ h) x‖) ≤ᵐ[MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)]
      (fun x : ℝ => ‖(3 * M : ℝ)‖) := by
    have hle' : (fun x : ℝ => ‖deriv (t2OscQ h) x‖) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun x : ℝ => ‖(3 * M : ℝ)‖) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      have hb := t2_oscQ_deriv_bound h M hM hh x hx
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg hM] using hb
    simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hle'
  exact hconst.mono_fun hmeas hle

lemma t2_osc_integrand_intervalIntegrable (h : ℝ → ℝ) (M T : ℝ) (hM : 0 ≤ M)
    (hh : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) :
    IntervalIntegrable (t2OscIntegrand h T) MeasureTheory.volume 0 1 := by
  have hfuncont : ContinuousOn (t2OscIntegrand h T) (Set.Ioc (0 : ℝ) 1) := by
    intro x hx
    obtain ⟨_, d, hd, _⟩ := hh x ⟨le_of_lt hx.1, hx.2⟩
    have hhc : ContinuousAt h x := hd.continuousAt
    have hnum : ContinuousAt (fun y : ℝ => Real.sin (T * (1 - y)) * h y) x := by
      have hs : ContinuousAt (fun y : ℝ => Real.sin (T * (1 - y))) x := by fun_prop
      exact hs.mul hhc
    have hsqrt : ContinuousAt Real.sqrt x := Real.continuous_sqrt.continuousAt
    have hpos : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx.1)
    have ht := hnum.div hsqrt hpos
    change ContinuousAt (fun y : ℝ => Real.sin (T * (1 - y)) * h y / Real.sqrt y) x at ht
    exact ht.continuousWithinAt
  have hmeas : MeasureTheory.AEStronglyMeasurable (t2OscIntegrand h T)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hfuncont.aestronglyMeasurable measurableSet_Ioc
  have hpint : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hboundint : IntervalIntegrable (fun v : ℝ => M * v ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 :=
    hpint.const_mul M
  have hpt : ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      ‖t2OscIntegrand h T v‖ ≤ M * v ^ (-(1 / 2 : ℝ)) := by
    intro v hv
    have hvicc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hv.1, hv.2⟩
    have hvpos : 0 < v := hv.1
    have hsqrt : Real.sqrt v = v ^ (1 / 2 : ℝ) := by simpa using Real.sqrt_eq_rpow v
    have hinv : (Real.sqrt v)⁻¹ = v ^ (-(1 / 2 : ℝ)) := by
      rw [hsqrt, ← Real.rpow_neg_one, ← Real.rpow_mul (le_of_lt hvpos)]
      norm_num
    rw [Real.norm_eq_abs, t2OscIntegrand, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.2 hvpos), div_eq_mul_inv, hinv]
    have hsin : |Real.sin (T * (1 - v))| ≤ 1 := Real.abs_sin_le_one _
    have hhbound := (hh v hvicc).1
    have hpnonneg : 0 ≤ v ^ (-(1 / 2 : ℝ)) := by positivity
    calc
      |Real.sin (T * (1 - v))| * |h v| * v ^ (-(1 / 2 : ℝ))
          ≤ 1 * M * v ^ (-(1 / 2 : ℝ)) := by
            calc
              |Real.sin (T * (1 - v))| * |h v| * v ^ (-(1 / 2 : ℝ))
                  ≤ (1 * M) * v ^ (-(1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul hsin hhbound (abs_nonneg _) (by norm_num)) hpnonneg
              _ = 1 * M * v ^ (-(1 / 2 : ℝ)) := by ring
      _ = M * v ^ (-(1 / 2 : ℝ)) := by ring
  have hle : (fun v : ℝ => ‖t2OscIntegrand h T v‖) ≤ᵐ[MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)]
      (fun v => ‖M * v ^ (-(1 / 2 : ℝ))‖) := by
    have hle' : (fun v : ℝ => ‖t2OscIntegrand h T v‖) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun v => ‖M * v ^ (-(1 / 2 : ℝ))‖) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with v hv
      have hbound := hpt v hv
      have hvpos : 0 < v := hv.1
      have hpnonneg : 0 ≤ v ^ (-(1 / 2 : ℝ)) := by positivity
      have hnormbound : ‖M * v ^ (-(1 / 2 : ℝ))‖ = M * v ^ (-(1 / 2 : ℝ)) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, abs_of_nonneg hpnonneg]
      rw [hnormbound]
      exact hbound
    simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hle'
  have hmeas' : MeasureTheory.AEStronglyMeasurable (t2OscIntegrand h T)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hmeas
  exact hboundint.mono_fun hmeas' hle

lemma t2_oscQ_square_hasDeriv (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  convert (hasDerivAt_id x).pow 2 using 1
  · ext y
    simp
  · norm_num [id_eq] <;> ring

lemma t2_oscCos_hasDerivAt (T x : ℝ) : HasDerivAt (t2OscCos T) (t2OscCosDer T x) x := by
  have hsquare := t2_oscQ_square_hasDeriv x
  have hinner : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
    simpa using hsquare.const_sub 1
  have hphase : HasDerivAt (fun y : ℝ => T * (1 - y ^ 2)) (-2 * T * x) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hinner.const_mul T
  have hcos := HasDerivAt.comp (x := x) (h := fun y : ℝ => T * (1 - y ^ 2)) (h₂ := Real.cos)
    (Real.hasDerivAt_cos (T * (1 - x ^ 2))) hphase
  convert hcos using 1
  · ext y
    rfl
  · rfl

lemma t2_oscRem_integral_bound (h : ℝ → ℝ) (M T : ℝ) (hM : 0 ≤ M) (hT : 1 ≤ T)
    (hh : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) :
    |∫ v in (0 : ℝ)..1, t2OscRem h T v| ≤ 4 * M / T := by
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hqcont : ContinuousOn (t2OscQ h) (Set.uIcc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      t2_oscQ_contOn h M hM hh
  have hremcont := t2_oscRem_contOn h M T hM hh
  have hqint := t2_oscQ_deriv_intervalIntegrable h M hM hh
  have hcoscont : ContinuousOn (t2OscCos T) (Set.uIcc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      (show ContinuousOn (t2OscCos T) (Set.Icc (0 : ℝ) 1) by
        change ContinuousOn (fun x : ℝ => Real.cos (T * (1 - x ^ 2))) (Set.Icc (0 : ℝ) 1)
        fun_prop)
  have hcosdercont : ContinuousOn (t2OscCosDer T) (Set.uIcc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      (show ContinuousOn (t2OscCosDer T) (Set.Icc (0 : ℝ) 1) by
        change ContinuousOn (fun x : ℝ => -Real.sin (T * (1 - x ^ 2)) * (-2 * T * x)) (Set.Icc (0 : ℝ) 1)
        fun_prop)
  have hcosderint : IntervalIntegrable (t2OscCosDer T) MeasureTheory.volume 0 1 :=
    hcosdercont.intervalIntegrable
  have hqp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (t2OscQ h) (deriv (t2OscQ h) x) x := by
    intro x hx
    obtain ⟨_, d, hd, _⟩ := hh (x ^ 2) (by
      constructor
      · positivity
      · nlinarith [mul_nonneg (le_of_lt hx.1) (sub_nonneg.mpr hx.2.le)])
    have hq := t2_oscQ_hasDerivAt h x d hd (ne_of_gt hx.1)
    rw [hq.deriv]
    exact hq
  have hcp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (t2OscCos T) (t2OscCosDer T x) x := by
    intro x hx
    exact t2_oscCos_hasDerivAt T x
  have hqp' : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (t2OscQ h) (deriv (t2OscQ h) x) x := by
    simpa [min_eq_left (show (0 : ℝ) ≤ 1 by norm_num), max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)] using hqp
  have hcp' : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (t2OscCos T) (t2OscCosDer T x) x := by
    simpa [min_eq_left (show (0 : ℝ) ≤ 1 by norm_num), max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)] using hcp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := t2OscQ h) (v := t2OscCos T)
    hqcont hcoscont hqp' hcp' hqint hcosderint
  have hq0 : t2OscQ h 0 = 0 := by simp [t2OscQ]
  have hIeq : (∫ x in (0 : ℝ)..1, t2OscQ h x * t2OscCosDer T x) =
      t2OscQ h 1 - ∫ x in (0 : ℝ)..1, deriv (t2OscQ h) x * t2OscCos T x := by
    simpa [t2OscCos, hq0] using hibp
  have hq1 : |t2OscQ h 1| ≤ M := by
    have hb := t2_diff_bound h M hM hh 1 (by norm_num)
    simpa [t2OscQ] using hb
  have hconst : IntervalIntegrable (fun _ : ℝ => 3 * M) MeasureTheory.volume 0 1 := intervalIntegrable_const
  have hprodpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ‖deriv (t2OscQ h) x * t2OscCos T x‖ ≤ 3 * M := by
    intro x hx
    have hqb := t2_oscQ_deriv_bound h M hM hh x hx
    have hcb : |t2OscCos T x| ≤ 1 := by
      dsimp [t2OscCos]
      exact Real.abs_cos_le_one _
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |deriv (t2OscQ h) x| * |t2OscCos T x| ≤ (3 * M) * 1 :=
        mul_le_mul hqb hcb (abs_nonneg _) (by positivity)
      _ = 3 * M := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) (by norm_num)
    (Filter.Eventually.of_forall (by
      intro x hx
      exact hprodpt x hx)) hconst
  have hprodint : |∫ x in (0 : ℝ)..1, deriv (t2OscQ h) x * t2OscCos T x| ≤ 3 * M := by
    simpa [Real.norm_eq_abs] using hnorm
  have hIbound : |∫ x in (0 : ℝ)..1, t2OscQ h x * t2OscCosDer T x| ≤ 4 * M := by
    rw [hIeq]
    calc
      |t2OscQ h 1 - ∫ x in (0 : ℝ)..1, deriv (t2OscQ h) x * t2OscCos T x|
          ≤ |t2OscQ h 1| + |∫ x in (0 : ℝ)..1, deriv (t2OscQ h) x * t2OscCos T x| := abs_sub _ _
      _ ≤ M + 3 * M := add_le_add hq1 hprodint
      _ = 4 * M := by ring
  have himage : (fun x : ℝ => x ^ 2) '' Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    constructor
    · positivity
    · nlinarith [mul_nonneg hx'.1 (sub_nonneg.mpr hx'.2)]
  have hsubst := intervalIntegral.integral_comp_mul_deriv''
    (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ => x ^ 2) (f' := fun x => 2 * x)
    (g := t2OscRem h T)
    (by
      intro x hx
      fun_prop)
    (by
      intro x hx
      exact (t2_oscQ_square_hasDeriv x).hasDerivWithinAt)
    (by
      intro x hx
      fun_prop)
    (hremcont.mono himage)
  have hsubst' : (∫ x in (0 : ℝ)..1, t2OscRem h T (x ^ 2) * (2 * x)) =
      ∫ v in (0 : ℝ)..1, t2OscRem h T v := by
    simpa using hsubst
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      t2OscRem h T (x ^ 2) * (2 * x) =
        (1 / T) * (t2OscQ h x * t2OscCosDer T x) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      simp [t2OscRem, t2OscQ, t2OscCosDer]
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hsqrt : Real.sqrt (x ^ 2) = x := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hx.1]
      rw [t2OscRem, t2OscQ, t2OscCosDer, hsqrt]
      field_simp [hx0, ne_of_gt hTpos] <;> ring
  have hcongr : (∫ x in (0 : ℝ)..1, t2OscRem h T (x ^ 2) * (2 * x)) =
      ∫ x in (0 : ℝ)..1, (1 / T) * (t2OscQ h x * t2OscCosDer T x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply hpoint x
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  calc
    |∫ v in (0 : ℝ)..1, t2OscRem h T v| =
        |∫ x in (0 : ℝ)..1, (1 / T) * (t2OscQ h x * t2OscCosDer T x)| := by rw [← hsubst', hcongr]
    _ = (1 / T) * |∫ x in (0 : ℝ)..1, t2OscQ h x * t2OscCosDer T x| := by
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos (one_div_pos.mpr hTpos)]
    _ ≤ (1 / T) * (4 * M) := mul_le_mul_of_nonneg_left hIbound (by positivity)
    _ = 4 * M / T := by ring

lemma t2Osc_difference_integral (h : ℝ → ℝ) (M T : ℝ) (hM : 0 ≤ M)
    (hh : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc h T -
      h 0 * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc (fun _ => 1) T =
        ∫ v in (0 : ℝ)..1, t2OscRem h T v := by
  have hih := t2_osc_integrand_intervalIntegrable h M T hM hh
  have hconst : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |(fun _ : ℝ => (1 : ℝ)) v| ≤ 1 ∧ ∃ d : ℝ,
        HasDerivAt (fun _ : ℝ => (1 : ℝ)) d v ∧ |d| ≤ 1 := by
    intro v hv
    refine ⟨by norm_num, 0, ?_, by norm_num⟩
    simpa using (hasDerivAt_const v (1 : ℝ))
  have hic := t2_osc_integrand_intervalIntegrable (fun _ : ℝ => (1 : ℝ)) 1 T (by norm_num) hconst
  change (∫ v in (0 : ℝ)..1, t2OscIntegrand h T v) -
      h 0 * (∫ v in (0 : ℝ)..1, t2OscIntegrand (fun _ => 1) T v) = _
  calc
    (∫ v in (0 : ℝ)..1, t2OscIntegrand h T v) -
        h 0 * (∫ v in (0 : ℝ)..1, t2OscIntegrand (fun _ => 1) T v) =
      (∫ v in (0 : ℝ)..1, t2OscIntegrand h T v) -
        ∫ v in (0 : ℝ)..1, h 0 * t2OscIntegrand (fun _ => 1) T v := by
          rw [intervalIntegral.integral_const_mul]
    _ = ∫ v in (0 : ℝ)..1,
          t2OscIntegrand h T v - h 0 * t2OscIntegrand (fun _ => 1) T v := by
          rw [← intervalIntegral.integral_sub hih (hic.const_mul (h 0))]
    _ = ∫ v in (0 : ℝ)..1, t2OscRem h T v := by
          apply intervalIntegral.integral_congr
          intro v hv
          simp [t2OscIntegrand, t2OscRem]
          ring

 theorem main :
    ∀ (h : ℝ → ℝ) (M T : ℝ), 0 ≤ M → 1 ≤ T →
      (∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) →
      |SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc (fun _ => 1) T -
        Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T →
      |SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc h T -
        h 0 * Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 6 * M / T := by
  intro h M T hM hT hh herr
  have hcore := t2_oscRem_integral_bound h M T hM hT hh
  have hdiff := t2Osc_difference_integral h M T hM hh
  have h0 : |h 0| ≤ M := (hh 0 (by norm_num)).1
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  set A : ℝ := SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc h T
  set C : ℝ := SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc (fun _ => 1) T
  set B : ℝ := Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)
  have hrem : |A - h 0 * C| ≤ 4 * M / T := by
    rw [show A - h 0 * C = ∫ v in (0 : ℝ)..1, t2OscRem h T v by
      dsimp [A, C]
      exact hdiff]
    exact hcore
  have herr' : |C - B| ≤ 2 / T := by
    simpa [C, B] using herr
  calc
    |SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc h T -
        h 0 * Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| = |A - h 0 * B| := by
      congr 1
      simp [A, B]
      ring
    _ = |(A - h 0 * C) + h 0 * (C - B)| := by congr 1 <;> ring
    _ ≤ |A - h 0 * C| + |h 0 * (C - B)| := by
      calc
        |(A - h 0 * C) + h 0 * (C - B)| = |(A - h 0 * C) - (-(h 0 * (C - B)))| := by rw [sub_neg_eq_add]
        _ ≤ |A - h 0 * C| + |-(h 0 * (C - B))| := abs_sub _ _
        _ = |A - h 0 * C| + |h 0 * (C - B)| := by rw [abs_neg]
    _ ≤ 4 * M / T + (2 * M / T) := by
      apply add_le_add hrem
      rw [abs_mul]
      calc
        |h 0| * |C - B| ≤ M * (2 / T) := mul_le_mul h0 herr' (abs_nonneg _) (by positivity)
        _ = 2 * M / T := by ring
    _ = 6 * M / T := by ring


end SphereLib.Slepian.Internal.TotalVariance.OscError
