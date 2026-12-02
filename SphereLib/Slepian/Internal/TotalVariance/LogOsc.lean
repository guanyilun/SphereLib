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

/-! The proof of `TotalVariance.LogOsc`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.LogOsc

lemma t2_osc_ibp (n a : ℝ) (hn : 0 < n) (_ha : 0 < a) (hle : 1 / n ≤ a) :
    (∫ x in (1 / n)..a, Real.cos ((2 * n) * id x) * (-(x ^ 2)⁻¹)) =
      Real.cos ((2 * n) * id a) * a⁻¹ - Real.cos ((2 * n) * id (1 / n)) * (1 / n)⁻¹ -
        ∫ x in (1 / n)..a, ((-Real.sin ((2 * n) * id x)) * ((2 * n) * 1)) * x⁻¹ := by
  have hb : 0 < 1 / n := one_div_pos.mpr hn
  have hpos : ∀ x ∈ Set.uIcc (1 / n) a, 0 < x := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 / n) a := by
      simpa only [Set.uIcc_of_le hle] using hx
    exact lt_of_lt_of_le hb hx'.1
  have hdu : IntervalIntegrable
      (fun x : ℝ => ((-Real.sin ((2 * n) * id x)) * ((2 * n) * 1)))
      MeasureTheory.volume (1 / n) a := by
    have hc : Continuous (fun x : ℝ => ((-Real.sin ((2 * n) * id x)) * ((2 * n) * 1))) := by fun_prop
    exact hc.intervalIntegrable (1 / n) a
  have hq : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) MeasureTheory.volume (1 / n) a := by
    apply intervalIntegral.intervalIntegrable_inv (f := fun x : ℝ => x ^ 2)
    · intro x hx
      exact pow_ne_zero 2 (ne_of_gt (hpos x hx))
    · fun_prop
  have hdv : IntervalIntegrable (fun x : ℝ => -(x ^ 2)⁻¹) MeasureTheory.volume (1 / n) a := by
    simpa only [neg_mul, one_mul] using hq.const_mul (-1 : ℝ)
  have hu : ∀ x ∈ Set.uIcc (1 / n) a,
      HasDerivAt (fun y : ℝ => Real.cos ((2 * n) * id y))
        ((-Real.sin ((2 * n) * id x)) * ((2 * n) * 1)) x := by
    intro x hx
    have hinner : HasDerivAt (fun y : ℝ => (2 * n) * id y) ((2 * n) * 1) x :=
      (hasDerivAt_id x).const_mul (2 * n)
    exact (Real.hasDerivAt_cos ((2 * n) * id x)).comp x hinner
  have hv : ∀ x ∈ Set.uIcc (1 / n) a,
      HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := by
    intro x hx
    exact hasDerivAt_inv (ne_of_gt (hpos x hx))
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ => Real.cos ((2 * n) * id x))
    (u' := fun x : ℝ => ((-Real.sin ((2 * n) * id x)) * ((2 * n) * 1)))
    (v := fun x : ℝ => x⁻¹)
    (v' := fun x : ℝ => -(x ^ 2)⁻¹)
    hu hv hdu hdv

lemma t2_inv_sq_integral (n a : ℝ) (hn : 0 < n) (_ha : 0 < a) (hle : 1 / n ≤ a) :
    (∫ x in (1 / n)..a, (x ^ 2)⁻¹) = n - a⁻¹ := by
  have hb : 0 < 1 / n := one_div_pos.mpr hn
  have hpos : ∀ x ∈ Set.uIcc (1 / n) a, 0 < x := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 / n) a := by
      simpa only [Set.uIcc_of_le hle] using hx
    exact lt_of_lt_of_le hb hx'.1
  have hsqcont : ContinuousOn (fun x : ℝ => x ^ 2) (Set.uIcc (1 / n) a) := by fun_prop
  have hqcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc (1 / n) a) :=
    hsqcont.inv₀ (by intro x hx; exact pow_ne_zero 2 (ne_of_gt (hpos x hx)))
  have hdiff : ∀ x ∈ Set.uIcc (1 / n) a,
      DifferentiableAt ℝ (fun x : ℝ => x⁻¹) x := by
    intro x hx
    exact (hasDerivAt_inv (ne_of_gt (hpos x hx))).differentiableAt
  have hftc : (∫ x in (1 / n)..a, -(x ^ 2)⁻¹) = a⁻¹ - (1 / n)⁻¹ := by
    simpa only [deriv_inv'] using
      (intervalIntegral.integral_deriv_eq_sub' (fun x : ℝ => x⁻¹) deriv_inv' hdiff hqcont.neg)
  have hq : (∫ x in (1 / n)..a, (x ^ 2)⁻¹) = (1 / n)⁻¹ - a⁻¹ := by
    calc
      (∫ x in (1 / n)..a, (x ^ 2)⁻¹) = - ∫ x in (1 / n)..a, -(x ^ 2)⁻¹ := by simp
      _ = - (a⁻¹ - (1 / n)⁻¹) := by rw [hftc]
      _ = (1 / n)⁻¹ - a⁻¹ := by ring
  have hinv : (1 / n : ℝ)⁻¹ = n := by field_simp [hn.ne']
  rw [hq, hinv]

lemma t2_osc_ibp_standard (n a : ℝ) (hn : 0 < n) (ha : 0 < a) (hle : 1 / n ≤ a) :
    (∫ x in (1 / n)..a, Real.cos (2 * n * x) * (-(x ^ 2)⁻¹)) =
      Real.cos (2 * n * a) * a⁻¹ - Real.cos (2 * n * (1 / n)) * (1 / n)⁻¹ -
        ∫ x in (1 / n)..a, ((-Real.sin (2 * n * x)) * (2 * n)) * x⁻¹ := by
  simpa only [id, one_mul, mul_one] using t2_osc_ibp n a hn ha hle

lemma t2_phase_identity (n r : ℝ) :
    Real.sin (n * r - Real.pi / 4) ^ 2 = (1 - Real.sin (2 * n * r)) / 2 := by
  rw [Real.sin_sq_eq_half_sub]
  have hcos : Real.cos (2 * (n * r - Real.pi / 4)) = Real.sin (2 * n * r) := by
    rw [show 2 * (n * r - Real.pi / 4) = 2 * n * r - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  rw [hcos]
  ring

lemma t2_osc_integral_bound (n a : ℝ) (hn : 0 < n) (ha : 0 < a) (hle : 1 / n ≤ a) :
    |∫ x in (1 / n)..a, Real.sin (2 * n * x) * x⁻¹| ≤ 2 := by
  have hb : 0 < 1 / n := one_div_pos.mpr hn
  have hpos : ∀ x ∈ Set.uIcc (1 / n) a, 0 < x := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 / n) a := by
      simpa only [Set.uIcc_of_le hle] using hx
    exact lt_of_lt_of_le hb hx'.1
  let q : ℝ → ℝ := fun x => (x ^ 2)⁻¹
  let f : ℝ → ℝ := fun x => Real.cos (2 * n * x) * q x
  let I : ℝ := ∫ x in (1 / n)..a, Real.sin (2 * n * x) * x⁻¹
  let J : ℝ := ∫ x in (1 / n)..a, f x
  let B : ℝ := Real.cos (2 * n * a) * a⁻¹ - Real.cos (2 * n * (1 / n)) * (1 / n)⁻¹
  have hsqcont : ContinuousOn (fun x : ℝ => x ^ 2) (Set.uIcc (1 / n) a) := by fun_prop
  have hqcont : ContinuousOn q (Set.uIcc (1 / n) a) := by
    dsimp [q]
    exact hsqcont.inv₀ (by intro x hx; exact pow_ne_zero 2 (ne_of_gt (hpos x hx)))
  have hqint : IntervalIntegrable q MeasureTheory.volume (1 / n) a := hqcont.intervalIntegrable
  have hccont : ContinuousOn (fun x : ℝ => Real.cos (2 * n * x)) (Set.uIcc (1 / n) a) := by fun_prop
  have hfcont : ContinuousOn f (Set.uIcc (1 / n) a) := by
    dsimp [f]
    exact hccont.mul hqcont
  have hfint : IntervalIntegrable f MeasureTheory.volume (1 / n) a := hfcont.intervalIntegrable
  have habsint : IntervalIntegrable (fun x => |f x|) MeasureTheory.volume (1 / n) a :=
    hfcont.abs.intervalIntegrable
  have hpoint : ∀ x ∈ Set.Icc (1 / n) a, |f x| ≤ q x := by
    intro x hx
    dsimp [f, q]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (x ^ 2)⁻¹ by positivity)]
    have hqpos : 0 ≤ (x ^ 2)⁻¹ := by positivity
    nlinarith [mul_nonneg hqpos (sub_nonneg.mpr (Real.abs_cos_le_one (2 * n * x)))]
  have hJabs : |J| ≤ n := by
    calc
      |J| ≤ ∫ x in (1 / n)..a, |f x| := by
        dsimp [J]
        exact intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ x in (1 / n)..a, q x :=
        intervalIntegral.integral_mono_on hle habsint hqint hpoint
      _ = n - a⁻¹ := by
        dsimp [q]
        exact t2_inv_sq_integral n a hn ha hle
      _ ≤ n := sub_le_self _ (by positivity)
  have hsincont : ContinuousOn (fun x : ℝ => Real.sin (2 * n * x)) (Set.uIcc (1 / n) a) := by fun_prop
  have hIint : IntervalIntegrable (fun x : ℝ => Real.sin (2 * n * x) * x⁻¹)
      MeasureTheory.volume (1 / n) a := by
    have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume (1 / n) a := by
      have hcont : ContinuousOn (fun x : ℝ => x) (Set.uIcc (1 / n) a) := by fun_prop
      exact intervalIntegral.intervalIntegrable_inv (f := fun x : ℝ => x) (by
        intro x hx
        exact ne_of_gt (hpos x hx)) hcont
    exact hinv.continuousOn_mul hsincont
  have hleft : (∫ x in (1 / n)..a, Real.cos (2 * n * x) * (-(x ^ 2)⁻¹)) = -J := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [J, f, q]
    ring
  have hscale : (∫ x in (1 / n)..a, ((-Real.sin (2 * n * x)) * (2 * n)) * x⁻¹) = -(2 * n) * I := by
    calc
      _ = ∫ x in (1 / n)..a, (-(2 * n)) * (Real.sin (2 * n * x) * x⁻¹) := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      _ = -(2 * n) * I := by
        dsimp [I]
        rw [intervalIntegral.integral_const_mul]
  have hstd := t2_osc_ibp_standard n a hn ha hle
  rw [hleft, hscale] at hstd
  have heq : -J = B + (2 * n) * I := by
    dsimp [B]
    nlinarith [hstd]
  have haInv : a⁻¹ ≤ n := by
    calc
      a⁻¹ = 1 / a := by simp [one_div]
      _ ≤ 1 / (1 / n) := one_div_le_one_div_of_le hb hle
      _ = n := by field_simp [hn.ne']
  have hbInv : (1 / n : ℝ)⁻¹ = n := by field_simp [hn.ne']
  have hA : |Real.cos (2 * n * a) * a⁻¹| ≤ n := by
    calc
      |Real.cos (2 * n * a) * a⁻¹| = |Real.cos (2 * n * a)| * a⁻¹ := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ a⁻¹ by positivity)]
      _ ≤ 1 * a⁻¹ := by
        exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
      _ ≤ n := by simpa only [one_mul] using haInv
  have hD : |Real.cos (2 * n * (1 / n)) * (1 / n)⁻¹| ≤ n := by
    rw [hbInv]
    calc
      |Real.cos (2 * n * (1 / n)) * n| = |Real.cos (2 * n * (1 / n))| * n := by
        rw [abs_mul, abs_of_nonneg hn.le]
      _ ≤ 1 * n := by
        exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hn.le
      _ = n := by ring
  have hB : |B| ≤ 2 * n := by
    dsimp [B]
    calc
      |Real.cos (2 * n * a) * a⁻¹ - Real.cos (2 * n * (1 / n)) * (1 / n)⁻¹| ≤
          |Real.cos (2 * n * a) * a⁻¹| + |Real.cos (2 * n * (1 / n)) * (1 / n)⁻¹| := by
        simpa [sub_eq_add_neg, abs_neg] using
          (abs_add_le (Real.cos (2 * n * a) * a⁻¹)
            (-(Real.cos (2 * n * (1 / n)) * (1 / n)⁻¹)))
      _ ≤ n + n := add_le_add hA hD
      _ = 2 * n := by ring
  have hrel : (2 * n) * I = -(B + J) := by nlinarith [heq]
  have hmulNorm : |(2 * n) * I| = (2 * n) * |I| := by
    calc
      |(2 * n) * I| = |2 * n| * |I| := abs_mul _ _
      _ = (2 * n) * |I| := by rw [abs_of_pos (by positivity)]
  have hmul : (2 * n) * |I| ≤ (2 * n) * 2 := by
    calc
      (2 * n) * |I| = |(2 * n) * I| := hmulNorm.symm
      _ = |B + J| := by rw [hrel, abs_neg, add_comm]
      _ ≤ |B| + |J| := abs_add_le _ _
      _ ≤ 2 * n + n := add_le_add hB hJabs
      _ ≤ (2 * n) * 2 := by nlinarith [hn]
  exact le_of_mul_le_mul_left hmul (by positivity)

lemma t2_log_integral (n a : ℝ) (hn : 0 < n) (ha : 0 < a) (hle : 1 / n ≤ a) :
    (∫ x in (1 / n)..a, x⁻¹) = Real.log a + Real.log n := by
  have hb : 0 < 1 / n := one_div_pos.mpr hn
  have hpos : ∀ x ∈ Set.uIcc (1 / n) a, 0 < x := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 / n) a := by
      simpa only [Set.uIcc_of_le hle] using hx
    exact lt_of_lt_of_le hb hx'.1
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc (1 / n) a) := by
    exact continuousOn_id.inv₀ (by intro x hx; exact ne_of_gt (hpos x hx))
  have hdiff : ∀ x ∈ Set.uIcc (1 / n) a, DifferentiableAt ℝ Real.log x := by
    intro x hx
    exact (Real.hasDerivAt_log (ne_of_gt (hpos x hx))).differentiableAt
  have hftc : (∫ x in (1 / n)..a, x⁻¹) = Real.log a - Real.log (1 / n) := by
    simpa only [Real.deriv_log'] using
      (intervalIntegral.integral_deriv_eq_sub' Real.log Real.deriv_log' hdiff hcont)
  have hloginv : Real.log (1 / n) = -Real.log n := by
    rw [one_div]
    exact Real.log_inv n
  rw [hftc, hloginv]
  ring

lemma t2_phase_integral_decomp (n a : ℝ) (hn : 0 < n) (ha : 0 < a) (hle : 1 / n ≤ a) :
    (∫ r in (1 / n)..a, Real.sin (n * r - Real.pi / 4) ^ 2 / r) =
      (1 / 2) * (Real.log a + Real.log n) -
        (1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹) := by
  have hb : 0 < 1 / n := one_div_pos.mpr hn
  have hpos : ∀ r ∈ Set.uIcc (1 / n) a, 0 < r := by
    intro r hr
    have hr' : r ∈ Set.Icc (1 / n) a := by
      simpa only [Set.uIcc_of_le hle] using hr
    exact lt_of_lt_of_le hb hr'.1
  have hinv : IntervalIntegrable (fun r : ℝ => r⁻¹) MeasureTheory.volume (1 / n) a := by
    have hcont : ContinuousOn (fun r : ℝ => r) (Set.uIcc (1 / n) a) := by fun_prop
    exact intervalIntegral.intervalIntegrable_inv (f := fun r : ℝ => r)
      (by intro r hr; exact ne_of_gt (hpos r hr)) hcont
  have hsincont : ContinuousOn (fun r : ℝ => Real.sin (2 * n * r)) (Set.uIcc (1 / n) a) := by fun_prop
  have hosc : IntervalIntegrable (fun r : ℝ => Real.sin (2 * n * r) * r⁻¹)
      MeasureTheory.volume (1 / n) a := hinv.continuousOn_mul hsincont
  have hlog := t2_log_integral n a hn ha hle
  calc
    (∫ r in (1 / n)..a, Real.sin (n * r - Real.pi / 4) ^ 2 / r) =
        ∫ r in (1 / n)..a, (1 / 2) * r⁻¹ - (1 / 2) * (Real.sin (2 * n * r) * r⁻¹) := by
          apply intervalIntegral.integral_congr
          intro r hr
          change Real.sin (n * r - Real.pi / 4) ^ 2 / r =
            (1 / 2) * r⁻¹ - (1 / 2) * (Real.sin (2 * n * r) * r⁻¹)
          rw [t2_phase_identity n r]
          ring
    _ = (1 / 2) * (∫ r in (1 / n)..a, r⁻¹) -
          (1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹) := by
          rw [intervalIntegral.integral_sub (hinv.const_mul (1 / 2)) (hosc.const_mul (1 / 2))]
          simp only [intervalIntegral.integral_const_mul]
    _ = (1 / 2) * (Real.log a + Real.log n) -
          (1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹) := by rw [hlog]

theorem main : ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ L : ℕ, 1 / t2N L ≤ a →
      |(∫ r in (1 / t2N L)..a, t2Phase L r ^ 2 / r) - (1 / 2) * Real.log (t2N L)| ≤ C := by
  intro a ha
  rcases Set.mem_Ioc.mp ha with ⟨ha0, _⟩
  refine ⟨2 + |Real.log a|, by positivity, ?_⟩
  intro L hL
  let n : ℝ := t2N L
  have hn : 0 < n := by
    dsimp [n, t2N]
    positivity
  have hle : 1 / n ≤ a := by simpa [n] using hL
  have hdecomp := t2_phase_integral_decomp n a hn ha0 hle
  have hphase : (∫ r in (1 / n)..a, t2Phase L r ^ 2 / r) =
      (1 / 2) * (Real.log a + Real.log n) -
        (1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹) := by
    simpa [t2Phase, n] using hdecomp
  have hosc := t2_osc_integral_bound n a hn ha0 hle
  have hdiff : (∫ r in (1 / n)..a, t2Phase L r ^ 2 / r) - (1 / 2) * Real.log n =
      (1 / 2) * Real.log a -
        (1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹) := by
    rw [hphase]
    ring
  calc
    |(∫ r in (1 / n)..a, t2Phase L r ^ 2 / r) - (1 / 2) * Real.log n| =
        |(1 / 2) * Real.log a -
          (1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹)| := by rw [hdiff]
    _ ≤ |(1 / 2) * Real.log a| +
          |(1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹)| := by
        calc
          |(1 / 2) * Real.log a - (1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹)| =
              |(1 / 2) * Real.log a + (-(1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹))| := by ring_nf
          _ ≤ |(1 / 2) * Real.log a| +
                |-(1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹)| := abs_add_le _ _
          _ = |(1 / 2) * Real.log a| +
                |(1 / 2) * (∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹)| := by simp only [abs_mul, abs_neg]
    _ = (1 / 2) * |Real.log a| +
          (1 / 2) * |∫ r in (1 / n)..a, Real.sin (2 * n * r) * r⁻¹| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2) * |Real.log a| + 1 := by nlinarith [hosc]
    _ ≤ 2 + |Real.log a| := by nlinarith [abs_nonneg (Real.log a)]


end SphereLib.Slepian.Internal.TotalVariance.LogOsc
