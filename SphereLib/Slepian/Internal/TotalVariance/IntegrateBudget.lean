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

/-! The proof of `TotalVariance.IntegrateBudget`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.IntegrateBudget

lemma integral_inv_rsqrt_formula (c a : ℝ) (hc : 0 < c) (hca : c ≤ a) :
    (∫ r in c..a, 1 / (r * Real.sqrt r)) = 2 * (1 / Real.sqrt c - 1 / Real.sqrt a) := by
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x * Real.sqrt x)) (Set.Icc c a) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_id.mul Real.continuous_sqrt.continuousOn) ?_
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hc hx.1
    positivity
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (x * Real.sqrt x)) MeasureTheory.volume c a :=
    hcont.intervalIntegrable_of_Icc hca
  have hderiv : ∀ x ∈ Set.uIcc c a,
      HasDerivAt (fun y : ℝ => -2 / Real.sqrt y) (1 / (x * Real.sqrt x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hca] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hc hx.1
    have hs := Real.hasDerivAt_sqrt hxpos.ne'
    have hi := hs.inv (ne_of_gt (Real.sqrt_pos.2 hxpos))
    have hconst := HasDerivAt.const_mul (-2 : ℝ) hi
    convert hconst using 1
    all_goals
      first
      | (funext y; simp [div_eq_mul_inv])
      | (rw [Real.sq_sqrt (le_of_lt hxpos)]; field_simp [ne_of_gt hxpos, ne_of_gt (Real.sqrt_pos.2 hxpos)])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma invsq_integral_formula (c a : ℝ) (hc : 0 < c) (hca : c ≤ a) :
    (∫ r in c..a, 1 / r ^ 2) = 1 / c - 1 / a := by
  have hcont : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Set.Icc c a) :=
    ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) (by
      intro x hx
      exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hc hx.1)))
  have hint : IntervalIntegrable (fun x : ℝ => 1 / x ^ 2) MeasureTheory.volume c a :=
    hcont.intervalIntegrable_of_Icc hca
  have hderiv : ∀ x ∈ Set.uIcc c a,
      HasDerivAt (fun y : ℝ => -1 / y) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hca] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hc hx.1
    have hi := (hasDerivAt_inv hxpos.ne').const_mul (-1 : ℝ)
    convert hi using 1 <;> simp [div_eq_mul_inv] <;> field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma inv_rsqrt_integral_bound (n a : ℝ) (hn : 0 < n) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hc : 1 / n ≤ a) :
    (∫ r in (1 / n)..a, 1 / (r * Real.sqrt r)) ≤ 2 * Real.sqrt n := by
  have hcpos : 0 < 1 / n := by positivity
  have hform := integral_inv_rsqrt_formula (1 / n) a hcpos hc
  have hcsqrt : Real.sqrt (1 / n) = 1 / Real.sqrt n := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) n]
    simp
  have hrecip : 1 / Real.sqrt (1 / n) = Real.sqrt n := by
    rw [hcsqrt]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hn)]
  rw [hform, hrecip]
  have hnonneg : 0 ≤ 1 / Real.sqrt a := by positivity
  nlinarith

lemma invsq_integral_bound (n a : ℝ) (hn : 0 < n) (ha0 : 0 < a)
    (hc : 1 / n ≤ a) :
    (∫ r in (1 / n)..a, 1 / r ^ 2) ≤ n := by
  have hcpos : 0 < 1 / n := by positivity
  rw [invsq_integral_formula (1 / n) a hcpos hc]
  have hrecip : 1 / (1 / n) = n := by field_simp [ne_of_gt hn]
  rw [hrecip]
  have hnonneg : 0 ≤ 1 / a := by positivity
  linarith

theorem main : ∀ (w : ℕ → ℝ → ℝ) (a B k : ℝ), a ∈ Set.Ioc (0 : ℝ) 1 → 0 < B →
      (∀ L : ℕ, IntervalIntegrable (w L) MeasureTheory.volume 0 Real.pi) →
      (∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) a →
        r ≤ 1 / t2N L → |w L r| ≤ B * t2N L ^ 2) →
      (∀ L : ℕ, |∫ r in a..Real.pi, w L r| ≤ B * t2N L) →
      (∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) a → 1 / t2N L ≤ r →
        |w L r - 2 * k * t2N L * t2Phase L r ^ 2 / r| ≤
          B * (t2N L + Real.sqrt (t2N L) / (r * Real.sqrt r) + 1 / r ^ 2)) →
      (∀ L : ℕ, 1 / t2N L ≤ a →
        |(∫ r in (1 / t2N L)..a, t2Phase L r ^ 2 / r) - (1/2) * Real.log (t2N L)| ≤ B) →
      ∃ C > 0, ∀ L : ℕ, 1 / t2N L ≤ a →
        |(∫ r in (0 : ℝ)..Real.pi, w L r) - k * t2N L * Real.log (t2N L)| ≤ C * t2N L := by
  intro w a B k ha hB hW hinner houter herr hphase
  rcases ha with ⟨ha0, ha1⟩
  let C : ℝ := B * (8 + 2 * |k|)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro L hcut
    let n : ℝ := t2N L
    let c : ℝ := 1 / n
    have hn1 : 1 ≤ n := by
      dsimp [n, SphereLib.Slepian.Internal.TotalVariance.Defs.t2N]
      simpa using add_le_add_right (Nat.cast_nonneg L) (1 : ℝ)
    have hnpos : 0 < n := by linarith
    have hcpos : 0 < c := by dsimp [c]; positivity
    have h0c : 0 ≤ c := le_of_lt hcpos
    have hca : c ≤ a := by simpa [c, n] using hcut
    have hapi : a ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h0pi : 0 ≤ Real.pi := by positivity
    have hcpi : c ≤ Real.pi := le_trans hca hapi
    have hW0 : IntervalIntegrable (w L) MeasureTheory.volume 0 c :=
      (hW L).mono_set' (by
        intro x hx
        rw [Set.uIoc_of_le h0c] at hx
        rw [Set.uIoc_of_le h0pi]
        exact ⟨hx.1, le_trans hx.2 hcpi⟩)
    have hWmid : IntervalIntegrable (w L) MeasureTheory.volume c a :=
      (hW L).mono_set' (by
        intro x hx
        rw [Set.uIoc_of_le hca] at hx
        rw [Set.uIoc_of_le h0pi]
        exact ⟨lt_trans hcpos hx.1, le_trans hx.2 hapi⟩)
    have hWout : IntervalIntegrable (w L) MeasureTheory.volume a Real.pi :=
      (hW L).mono_set' (by
        intro x hx
        rw [Set.uIoc_of_le hapi] at hx
        rw [Set.uIoc_of_le h0pi]
        exact ⟨lt_trans ha0 hx.1, hx.2⟩)
    have hW01 : IntervalIntegrable (w L) MeasureTheory.volume 0 a := hW0.trans hWmid
    have hsplit : (∫ r in (0 : ℝ)..Real.pi, w L r) =
        (∫ r in (0 : ℝ)..c, w L r) + (∫ r in c..a, w L r) + (∫ r in a..Real.pi, w L r) := by
      calc
        (∫ r in (0 : ℝ)..Real.pi, w L r) =
            (∫ r in (0 : ℝ)..a, w L r) + (∫ r in a..Real.pi, w L r) :=
          (intervalIntegral.integral_add_adjacent_intervals hW01 hWout).symm
        _ = (∫ r in (0 : ℝ)..c, w L r) + (∫ r in c..a, w L r) +
            (∫ r in a..Real.pi, w L r) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hW0 hWmid]
    have hInnerNorm : ‖∫ r in (0 : ℝ)..c, w L r‖ ≤ B * n ^ 2 * |c - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (C := B * n ^ 2) (by
        intro x hx
        rw [Set.uIoc_of_le h0c] at hx
        have hxIa : x ∈ Set.Ioc (0 : ℝ) a := ⟨hx.1, le_trans hx.2 hca⟩
        have hxcut' : x ≤ 1 / t2N L := by simpa [c, n] using hx.2
        have hb := hinner L x hxIa hxcut'
        simpa [Real.norm_eq_abs, n] using hb)
    have hInnerEq : B * n ^ 2 * |c - 0| = B * n := by
      rw [abs_of_nonneg (by linarith : 0 ≤ c - 0)]
      dsimp [c]
      field_simp [ne_of_gt hnpos]
      ring
    have hInnerAbs : |∫ r in (0 : ℝ)..c, w L r| ≤ B * n := by
      calc
        |∫ r in (0 : ℝ)..c, w L r| = ‖∫ r in (0 : ℝ)..c, w L r‖ := (Real.norm_eq_abs _).symm
        _ ≤ B * n ^ 2 * |c - 0| := hInnerNorm
        _ = B * n := hInnerEq
    have hOuterAbs : |∫ r in a..Real.pi, w L r| ≤ B * n := by simpa [n] using houter L
    let p : ℝ → ℝ := fun r => t2Phase L r ^ 2 / r
    let m : ℝ → ℝ := fun r => (2 * k * n) * p r
    let e : ℝ → ℝ := fun r => w L r - m r
    let R : ℝ → ℝ := fun r => B * (n + Real.sqrt n / (r * Real.sqrt r) + 1 / r ^ 2)
    have hpcont : ContinuousOn p (Set.Icc c a) := by
      have hpc : Continuous (t2Phase L) := by fun_prop [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Phase]
      dsimp [p]
      exact ContinuousOn.div (hpc.continuousOn.pow 2) continuousOn_id
        (by intro r hr; exact ne_of_gt (lt_of_lt_of_le hcpos hr.1))
    have hpint : IntervalIntegrable p MeasureTheory.volume c a := hpcont.intervalIntegrable_of_Icc hca
    have hmint : IntervalIntegrable m MeasureTheory.volume c a := by
      dsimp [m]
      exact hpint.const_mul (2 * k * n)
    have heint : IntervalIntegrable e MeasureTheory.volume c a := by
      dsimp [e]
      exact hWmid.sub hmint
    have hdencont : ContinuousOn (fun r : ℝ => r * Real.sqrt r) (Set.Icc c a) :=
      continuousOn_id.mul Real.continuous_sqrt.continuousOn
    have hdenne : ∀ r ∈ Set.Icc c a, r * Real.sqrt r ≠ 0 := by
      intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hcpos hr.1
      positivity
    have hrootcont : ContinuousOn (fun r : ℝ => Real.sqrt n / (r * Real.sqrt r)) (Set.Icc c a) :=
      ContinuousOn.div continuousOn_const hdencont hdenne
    have hsquarecont : ContinuousOn (fun r : ℝ => 1 / r ^ 2) (Set.Icc c a) :=
      ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) (by
        intro r hr
        exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hcpos hr.1)))
    have hRcont : ContinuousOn R (Set.Icc c a) := by
      dsimp [R]
      exact continuousOn_const.mul ((continuousOn_const.add hrootcont).add hsquarecont)
    have hRint : IntervalIntegrable R MeasureTheory.volume c a := hRcont.intervalIntegrable_of_Icc hca
    have hpoint : ∀ x ∈ Set.Ioo c a, |e x| ≤ R x := by
      intro x hx
      have hxIa : x ∈ Set.Ioc (0 : ℝ) a := ⟨lt_trans hcpos hx.1, le_of_lt hx.2⟩
      have hxcut' : 1 / t2N L ≤ x := by simpa [c, n] using hx.1.le
      have h := herr L x hxIa hxcut'
      have heq : e x = w L x - 2 * k * t2N L * t2Phase L x ^ 2 / x := by
        dsimp [e, m, p, n]
        ring
      have hReq : R x = B * (t2N L + Real.sqrt (t2N L) / (x * Real.sqrt x) + 1 / x ^ 2) := by
        dsimp [R, n]
      rw [heq, hReq]
      exact h
    have hmono : (∫ r in c..a, |e r|) ≤ ∫ r in c..a, R r :=
      intervalIntegral.integral_mono_on_of_le_Ioo hca heint.abs hRint hpoint
    have hErrAbs : |∫ r in c..a, e r| ≤ ∫ r in c..a, R r := by
      calc
        |∫ r in c..a, e r| = ‖∫ r in c..a, e r‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ r in c..a, |e r| := intervalIntegral.norm_integral_le_integral_norm hca
        _ ≤ ∫ r in c..a, R r := hmono
    have hrootBound := inv_rsqrt_integral_bound n a hnpos ha0 ha1 (by simpa [c] using hca)
    have hsquareBound := invsq_integral_bound n a hnpos ha0 (by simpa [c] using hca)
    have hconstInt : IntervalIntegrable (fun _ : ℝ => n) MeasureTheory.volume c a := intervalIntegrable_const
    have hrootInt : IntervalIntegrable (fun r : ℝ => Real.sqrt n / (r * Real.sqrt r)) MeasureTheory.volume c a :=
      hrootcont.intervalIntegrable_of_Icc hca
    have hsquareInt : IntervalIntegrable (fun r : ℝ => 1 / r ^ 2) MeasureTheory.volume c a :=
      hsquarecont.intervalIntegrable_of_Icc hca
    have hRformula : (∫ r in c..a, R r) = B * (n * (a - c) +
        Real.sqrt n * (∫ r in c..a, 1 / (r * Real.sqrt r)) +
        (∫ r in c..a, 1 / r ^ 2)) := by
      dsimp [R]
      rw [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_add (hconstInt.add hrootInt) hsquareInt]
      rw [intervalIntegral.integral_add hconstInt hrootInt]
      rw [intervalIntegral.integral_const]
      have hrootfun : (fun r : ℝ => Real.sqrt n / (r * Real.sqrt r)) =
          (fun r : ℝ => Real.sqrt n * (1 / (r * Real.sqrt r))) := by
        funext r
        ring
      rw [hrootfun, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]
      ring
    have hlen : 0 ≤ a - c ∧ a - c ≤ 1 := by constructor <;> linarith [ha1, hca, h0c]
    have hrootmult : Real.sqrt n * (∫ r in c..a, 1 / (r * Real.sqrt r)) ≤ 2 * n := by
      calc
        Real.sqrt n * (∫ r in c..a, 1 / (r * Real.sqrt r)) ≤ Real.sqrt n * (2 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hrootBound (Real.sqrt_nonneg n)
        _ = 2 * n := by
          calc
            Real.sqrt n * (2 * Real.sqrt n) = 2 * (Real.sqrt n) ^ 2 := by ring
            _ = 2 * n := by rw [Real.sq_sqrt (le_of_lt hnpos)]
    have hbase : n * (a - c) + Real.sqrt n * (∫ r in c..a, 1 / (r * Real.sqrt r)) +
        (∫ r in c..a, 1 / r ^ 2) ≤ 4 * n := by
      have hlen' : n * (a - c) ≤ n := by nlinarith
      have hsquare' : (∫ r in c..a, 1 / r ^ 2) ≤ n := by simpa [c] using hsquareBound
      nlinarith [hlen', hrootmult, hsquare']
    have hRbound : (∫ r in c..a, R r) ≤ 4 * B * n := by
      rw [hRformula]
      have hmul := mul_le_mul_of_nonneg_left hbase (le_of_lt hB)
      nlinarith
    have hErrAbs' : |∫ r in c..a, e r| ≤ 4 * B * n := le_trans hErrAbs hRbound
    let J : ℝ := ∫ r in c..a, p r
    have hJ : |J - (1 / 2) * Real.log n| ≤ B := by
      simpa [J, p, c, n] using hphase L hcut
    have hmodelInt : (∫ r in c..a, m r) = (2 * k * n) * J := by
      dsimp [m, J]
      rw [intervalIntegral.integral_const_mul]
    have hcoef : |2 * k * n| = 2 * |k| * n := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (le_of_lt hnpos)]
    have hphaseAbs : |(∫ r in c..a, m r) - k * n * Real.log n| ≤ 2 * |k| * B * n := by
      rw [hmodelInt]
      have hid : 2 * k * n * J - k * n * Real.log n =
          (2 * k * n) * (J - (1 / 2) * Real.log n) := by ring
      calc
        |2 * k * n * J - k * n * Real.log n| =
            |2 * k * n| * |J - (1 / 2) * Real.log n| := by simpa only [hid, abs_mul]
        _ ≤ |2 * k * n| * B := mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
        _ = 2 * |k| * B * n := by
          calc
            |2 * k * n| * B = (2 * |k| * n) * B := congrArg (fun x : ℝ => x * B) hcoef
            _ = 2 * |k| * B * n := by ring
    have hwdecomp : (∫ r in c..a, w L r) = (∫ r in c..a, e r) + (∫ r in c..a, m r) := by
      calc
        (∫ r in c..a, w L r) = (∫ r in c..a, e r + m r) := by
          apply intervalIntegral.integral_congr
          intro r hr
          simp [e, m]
        _ = (∫ r in c..a, e r) + (∫ r in c..a, m r) :=
          intervalIntegral.integral_add heint hmint
    have hdecomp : |(∫ r in (0 : ℝ)..Real.pi, w L r) - k * n * Real.log n| ≤ C * n := by
      rw [hsplit, hwdecomp]
      calc
        |(∫ r in (0 : ℝ)..c, w L r) + ((∫ r in c..a, e r) + (∫ r in c..a, m r)) +
            (∫ r in a..Real.pi, w L r) - k * n * Real.log n| =
            |(∫ r in (0 : ℝ)..c, w L r) + (∫ r in c..a, e r) +
              ((∫ r in c..a, m r) - k * n * Real.log n) + (∫ r in a..Real.pi, w L r)| := by
                congr 1 <;> ring
        _ ≤ |∫ r in (0 : ℝ)..c, w L r| + |∫ r in c..a, e r| +
            |(∫ r in c..a, m r) - k * n * Real.log n| + |∫ r in a..Real.pi, w L r| := by
          calc
            _ ≤ |(∫ r in (0 : ℝ)..c, w L r) + (∫ r in c..a, e r) +
                ((∫ r in c..a, m r) - k * n * Real.log n)| + |∫ r in a..Real.pi, w L r| := abs_add_le _ _
            _ ≤ (|∫ r in (0 : ℝ)..c, w L r| + |∫ r in c..a, e r| +
                |(∫ r in c..a, m r) - k * n * Real.log n|) + |∫ r in a..Real.pi, w L r| := by
                  have habs₁ := abs_add_le (∫ r in (0 : ℝ)..c, w L r) (∫ r in c..a, e r)
                  have habs₂ := abs_add_le ((∫ r in (0 : ℝ)..c, w L r) + (∫ r in c..a, e r))
                    ((∫ r in c..a, m r) - k * n * Real.log n)
                  nlinarith
        _ ≤ B * n + 4 * B * n + 2 * |k| * B * n + B * n := by
          gcongr
        _ ≤ C * n := by
          dsimp [C]
          ring_nf
          nlinarith [abs_nonneg k, le_of_lt hnpos, le_of_lt hB]
    simpa [n] using hdecomp


end SphereLib.Slepian.Internal.TotalVariance.IntegrateBudget
