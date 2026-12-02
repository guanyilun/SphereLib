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
import SphereLib.Slepian.Internal.BulkVariance.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.AngularEquation`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.AngularEquation

lemma t3_neg_sum (a x : ℝ) : -a * x + -a * x + -x = -(2 * a + 1) * x := by
  ring

lemma t3_poly_cos_deriv (p : Polynomial ℝ) (t : ℝ) :
    deriv (fun z : ℝ => p.eval (Real.cos z)) t =
      - Real.sin t * p.derivative.eval (Real.cos t) := by
  change deriv ((fun x : ℝ => p.eval x) ∘ Real.cos) t = _
  rw [deriv_comp t (p.differentiableAt) Real.differentiableAt_cos]
  simp
  ring

lemma t3_poly_cos_second (p : Polynomial ℝ) (t : ℝ) :
    deriv (deriv (fun z : ℝ => p.eval (Real.cos z))) t =
      Real.sin t ^ 2 * p.derivative.derivative.eval (Real.cos t) -
        Real.cos t * p.derivative.eval (Real.cos t) := by
  have hfun : deriv (fun z : ℝ => p.eval (Real.cos z)) =
      fun z => -Real.sin z * p.derivative.eval (Real.cos z) := by
    funext z
    rw [t3_poly_cos_deriv]
  rw [hfun]
  change deriv ((fun z : ℝ => -Real.sin z) *
      (fun z => p.derivative.eval (Real.cos z))) t = _
  rw [deriv_mul (by fun_prop) (by fun_prop)]
  have hs : deriv (fun z : ℝ => -Real.sin z) t = -Real.cos t := by
    simp
  rw [hs, t3_poly_cos_deriv]
  ring

lemma t3u_rpow_form (l m : ℕ) (t : ℝ)
    (ht : 0 < t ∧ t < Real.pi) :
    t3u l m t =
      Real.sqrt ((2 * (l : ℝ) + 1) / 2 * ((l - m).factorial : ℝ) /
        ((l + m).factorial : ℝ)) *
        Real.sin t ^ ((m : ℝ) + 1 / 2) * (t3P l m).eval (Real.cos t) := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin2 : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hpow' : (Real.sin t ^ (2 : ℝ)) ^ ((m : ℝ) / 2) =
      Real.sin t ^ (m : ℝ) := by
    calc
      (Real.sin t ^ (2 : ℝ)) ^ ((m : ℝ) / 2) =
          Real.sin t ^ (2 * ((m : ℝ) / 2)) := by
        symm
        exact Real.rpow_mul (le_of_lt hs) 2 ((m : ℝ) / 2)
      _ = Real.sin t ^ (m : ℝ) := by
        rw [show 2 * ((m : ℝ) / 2) = (m : ℝ) by ring]
  have hbase : Real.sin t ^ (2 : ℝ) = Real.sin t ^ 2 := by
    convert Real.rpow_natCast (Real.sin t) 2 using 1 <;> norm_num
  have hpow : (Real.sin t ^ 2) ^ ((m : ℝ) / 2) = Real.sin t ^ (m : ℝ) := by
    simpa only [hbase] using hpow'
  have hprod : Real.sin t ^ (1 / 2 : ℝ) * Real.sin t ^ (m : ℝ) =
      Real.sin t ^ ((m : ℝ) + 1 / 2) := by
    calc
      _ = Real.sin t ^ (m : ℝ) * Real.sin t ^ (1 / 2 : ℝ) := by ring
      _ = Real.sin t ^ ((m : ℝ) + 1 / 2) := by
        rw [← Real.rpow_add hs]
  have hsqrt : Real.sqrt (Real.sin t) = Real.sin t ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
  unfold t3u SphereLib.Slepian.assocLegendreN
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3P
  rw [hsin2, hpow, hsqrt]
  calc
    _ = Real.sqrt ((2 * (l : ℝ) + 1) / 2 * ((l - m).factorial : ℝ) /
          ((l + m).factorial : ℝ)) *
        (Real.sin t ^ (1 / 2 : ℝ) * Real.sin t ^ (m : ℝ)) *
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval
            (Real.cos t) := by ring
    _ = _ := by rw [hprod]

lemma t3_sin_rpow_deriv (a t : ℝ) (ht : 0 < t ∧ t < Real.pi) :
    deriv (fun z : ℝ => Real.sin z ^ a) t =
      a * Real.sin t ^ (a - 1) * Real.cos t := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  change deriv ((fun x : ℝ => x ^ a) ∘ Real.sin) t = _
  rw [deriv_comp t (Real.differentiableAt_rpow_const_of_ne a hs.ne')
    Real.differentiableAt_sin]
  simp [Real.deriv_rpow_const]

lemma t3_sin_rpow_second (a t : ℝ) (ht : 0 < t ∧ t < Real.pi) :
    deriv (deriv (fun z : ℝ => Real.sin z ^ a)) t =
      a * (a - 1) * Real.sin t ^ (a - 2) * Real.cos t ^ 2 -
        a * Real.sin t ^ a := by
  let H : ℝ → ℝ := fun z => a * Real.sin z ^ (a - 1) * Real.cos z
  have hEq : deriv (fun z : ℝ => Real.sin z ^ a) =ᶠ[nhds t] H := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
    exact t3_sin_rpow_deriv a z ⟨hz.1, hz.2⟩
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hpowdiff : DifferentiableAt ℝ (fun z : ℝ => Real.sin z ^ (a - 1)) t := by
    change DifferentiableAt ℝ ((fun x : ℝ => x ^ (a - 1)) ∘ Real.sin) t
    exact (Real.differentiableAt_rpow_const_of_ne (a - 1) hs.ne').comp t
      Real.differentiableAt_sin
  have hHdiff : DifferentiableAt ℝ H t := by
    dsimp [H]
    exact ((hpowdiff.const_mul a).mul Real.differentiableAt_cos)
  have hHderiv : deriv H t =
      a * (a - 1) * Real.sin t ^ (a - 2) * Real.cos t ^ 2 -
        a * Real.sin t ^ a := by
    change deriv ((fun z : ℝ => a * Real.sin z ^ (a - 1)) *
        (fun z => Real.cos z)) t = _
    rw [deriv_mul (hpowdiff.const_mul a) Real.differentiableAt_cos]
    rw [deriv_const_mul a hpowdiff, t3_sin_rpow_deriv (a - 1) t ht]
    simp only [Real.deriv_cos]
    rw [show a - 1 - 1 = a - 2 by ring]
    have hm : Real.sin t ^ (a - 1) * Real.sin t = Real.sin t ^ a := by
      calc
        _ = Real.sin t ^ (a - 1) * Real.sin t ^ (1 : ℝ) := by simp
        _ = Real.sin t ^ ((a - 1) + 1) := by rw [← Real.rpow_add hs]
        _ = _ := by rw [show (a - 1) + 1 = a by ring]
    have hterm : a * Real.sin t ^ (a - 1) * -Real.sin t =
        -a * Real.sin t ^ a := by
      calc
        _ = a * (Real.sin t ^ (a - 1) * -Real.sin t) := by ring
        _ = a * (-(Real.sin t ^ (a - 1) * Real.sin t)) := by ring
        _ = a * (-(Real.sin t ^ a)) := by rw [hm]
        _ = _ := by ring
    rw [hterm]
    ring
  rw [hEq.deriv_eq, hHderiv]

lemma t3_second_product (f g : ℝ → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hdf : DifferentiableAt ℝ (deriv f) t) (hdg : DifferentiableAt ℝ (deriv g) t)
    (hnear : ∀ᶠ z in nhds t, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z) :
    deriv (deriv (fun z => f z * g z)) t =
      deriv (deriv f) t * g t + deriv f t * deriv g t +
        deriv f t * deriv g t + f t * deriv (deriv g) t := by
  let A : ℝ → ℝ := fun z => deriv f z * g z
  let B : ℝ → ℝ := fun z => f z * deriv g z
  have hEq : deriv (fun z => f z * g z) =ᶠ[nhds t] (A + B) := by
    filter_upwards [hnear] with z hz
    change deriv ((fun z => f z) * (fun z => g z)) z = _
    rw [deriv_mul hz.1 hz.2]
    rfl
  rw [hEq.deriv_eq]
  dsimp only [A, B]
  change deriv (fun z => (deriv f * g) z + (f * deriv g) z) t = _
  rw [deriv_fun_add (hdf.mul hg) (hf.mul hdg)]
  change deriv (fun z => deriv f z * g z) t +
      deriv (fun z => f z * deriv g z) t = _
  change deriv (fun z => deriv f z * g z) t +
      deriv (fun z => f z * deriv g z) t = _
  rw [deriv_fun_mul hdf hg, deriv_fun_mul hf hdg]
  ring


lemma t3_cross_total_generic (a X c P m : ℝ) (hcoef : 2 * a + 1 = 2 * (m + 1)) :
    -a * X * c * P + -a * X * c * P + X * (-c * P) =
      -2 * (m + 1) * X * c * P := by
  nlinarith [congrArg (fun q : ℝ => q * (X * c * P)) hcoef]

theorem main : (∀ l m : ℕ, t3polyODE l m) → t3angularODE := by
  intro hpoly
  unfold t3angularODE
  intro l m hml
  unfold t3ode
  intro t ht
  change 0 < t ∧ t < Real.pi ∧ (m : ℝ) < t3k l * Real.sin t at ht
  rcases ht with ⟨ht0, htpi, hallowed⟩
  let p : Polynomial ℝ := t3P l m
  let a : ℝ := (m : ℝ) + 1 / 2
  let s : ℝ := Real.sin t
  let c : ℝ := Real.cos t
  let C : ℝ := Real.sqrt ((2 * (l : ℝ) + 1) / 2 * ((l - m).factorial : ℝ) /
    ((l + m).factorial : ℝ))
  let f : ℝ → ℝ := fun z => Real.sin z ^ a
  let g : ℝ → ℝ := fun z => p.eval (Real.cos z)
  let F : ℝ → ℝ := fun z => C * (f z * g z)
  have htpi' : 0 < t ∧ t < Real.pi := ⟨ht0, htpi⟩
  have hs : 0 < s := by
    dsimp [s]
    exact Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hsin2 : 1 - c ^ 2 = s ^ 2 := by
    dsimp [s, c]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hpowCD : ContDiffAt ℝ 2 f t := by
    dsimp [f]
    change ContDiffAt ℝ 2 ((fun x : ℝ => x ^ a) ∘ Real.sin) t
    exact (Real.contDiffAt_rpow_const_of_ne (n := 2) hs.ne').comp t (by fun_prop)
  have hpolyGlobal : ContDiff ℝ 2 (fun x : ℝ => p.eval x) := by
    induction p using Polynomial.induction_on' with
    | add q r hq hr =>
        simpa [Polynomial.eval_add] using hq.add hr
    | monomial n b =>
        simpa [Polynomial.eval_monomial] using
          (contDiff_const.mul (contDiff_id.pow n))
  have hpolyCD : ContDiffAt ℝ 2 g t := by
    dsimp [g]
    exact hpolyGlobal.contDiffAt.comp t (by fun_prop)
  have hprodCD : ContDiffAt ℝ 2 (fun z : ℝ => f z * g z) t := hpowCD.mul hpolyCD
  have hFCD : ContDiffAt ℝ 2 F t := by
    dsimp [F]
    exact contDiffAt_const.mul hprodCD
  have hlocal : (fun z : ℝ => t3u l m z) =ᶠ[nhds t] F := by
    filter_upwards [isOpen_Ioo.mem_nhds htpi'] with z hz
    have hz' : 0 < z ∧ z < Real.pi := ⟨hz.1, hz.2⟩
    simpa [F, f, g, C, p, a, mul_assoc] using t3u_rpow_form l m z hz'
  have huCD : ContDiffAt ℝ 2 (t3u l m) t := hFCD.congr_of_eventuallyEq hlocal
  have hdf : DifferentiableAt ℝ (deriv f) t :=
    (hpowCD.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (deriv g) t :=
    (hpolyCD.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf : DifferentiableAt ℝ f t := hpowCD.differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ g t := hpolyCD.differentiableAt (by norm_num)
  have hnear : ∀ᶠ z in nhds t, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z := by
    filter_upwards [isOpen_Ioo.mem_nhds htpi'] with z hz
    constructor
    · have hsz : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
      change DifferentiableAt ℝ ((fun x : ℝ => x ^ a) ∘ Real.sin) z
      exact (Real.differentiableAt_rpow_const_of_ne a hsz.ne').comp z
        Real.differentiableAt_sin
    · change DifferentiableAt ℝ ((fun x : ℝ => p.eval x) ∘ Real.cos) z
      fun_prop
  have hdfval : deriv f t = a * s ^ (a - 1) * c := by
    dsimp [f, s, c]
    exact t3_sin_rpow_deriv a t htpi'
  have hgval : deriv g t = -s * p.derivative.eval c := by
    dsimp [g, s, c]
    exact t3_poly_cos_deriv p t
  have hddf : deriv (deriv f) t =
      a * (a - 1) * s ^ (a - 2) * c ^ 2 - a * s ^ a := by
    dsimp [f, s, c]
    exact t3_sin_rpow_second a t htpi'
  have hddg : deriv (deriv g) t =
      s ^ 2 * p.derivative.derivative.eval c - c * p.derivative.eval c := by
    dsimp [g, s, c]
    exact t3_poly_cos_second p t
  have hpolyEq := congrArg (fun q : Polynomial ℝ => q.eval c) (hpoly l m)
  have hpolyEval : (1 - c ^ 2) * p.derivative.derivative.eval c -
      2 * ((m : ℝ) + 1) * c * p.derivative.eval c +
      ((l : ℝ) - m) * ((l : ℝ) + m + 1) * p.eval c = 0 := by
    simpa [t3polyODE, p, t3P, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow] using hpolyEq
  have hODE : s ^ 2 * p.derivative.derivative.eval c -
      2 * ((m : ℝ) + 1) * c * p.derivative.eval c +
      ((l : ℝ) - m) * ((l : ℝ) + m + 1) * p.eval c = 0 := by
    rw [← hsin2]
    exact hpolyEval
  have hkpos : 0 < t3k l := by
    dsimp [t3k]
    positivity
  have hden : 0 < t3k l * s := mul_pos hkpos hs
  have hratio : 0 ≤ (m : ℝ) / (t3k l * s) ∧ (m : ℝ) / (t3k l * s) < 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg m) (le_of_lt hden)
    · exact (div_lt_one hden).2 (by simpa [s] using hallowed)
  have hrad : 0 ≤ 1 - ((m : ℝ) / (t3k l * s)) ^ 2 := by
    nlinarith [hratio.1, hratio.2]
  have hq : t3q l m t ^ 2 = 1 - ((m : ℝ) / (t3k l * s)) ^ 2 := by
    simp [t3q, s, Real.sq_sqrt hrad]
  have hV : (t3k l) ^ 2 * t3q l m t ^ 2 + t3r t =
      (t3k l) ^ 2 + (1 / 4 - (m : ℝ) ^ 2) / s ^ 2 := by
    rw [hq]
    dsimp [t3r, s]
    field_simp [ne_of_gt hs, ne_of_gt hkpos]
    <;> ring
  have hlambda : ((l : ℝ) - m) * ((l : ℝ) + m + 1) =
      (t3k l) ^ 2 - a ^ 2 := by
    dsimp [t3k, a]
    push_cast
    ring
  have hpow1 : s ^ (a - 1) * s = s ^ a := by
    calc
      s ^ (a - 1) * s = s ^ (a - 1) * s ^ (1 : ℝ) := by simp
      _ = s ^ ((a - 1) + 1) := by rw [← Real.rpow_add hs]
      _ = s ^ a := by congr 1 <;> ring
  have hpow2 : s ^ (a - 2) * s ^ 2 = s ^ a := by
    calc
      s ^ (a - 2) * s ^ 2 = s ^ (a - 2) * s ^ (2 : ℝ) := by norm_num
      _ = s ^ ((a - 2) + 2) := by rw [← Real.rpow_add hs]
      _ = s ^ a := by congr 1 <;> ring
  have hcross : (a * s ^ (a - 1) * c) * (-s * p.derivative.eval c) =
      -a * s ^ a * c * p.derivative.eval c := by
    calc
      _ = -a * (s ^ (a - 1) * s) * c * p.derivative.eval c := by ring
      _ = _ := by rw [hpow1]
  have hpterm :
      (a * (a - 1) * s ^ (a - 2) * c ^ 2 - a * s ^ a +
        ((t3k l) ^ 2 + (1 / 4 - (m : ℝ) ^ 2) / s ^ 2) * s ^ a) * p.eval c =
        ((l : ℝ) - m) * ((l : ℝ) + m + 1) * s ^ a * p.eval c := by
    have hdiv' : s ^ a / s ^ (2 : ℝ) = s ^ (a - 2) :=
      (Real.rpow_sub hs a (2 : ℝ)).symm
    have hdiv : s ^ a / s ^ 2 = s ^ (a - 2) := by
      rw [← Real.rpow_natCast]
      exact hdiv'
    have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith [hsin2]
    have hconst : a * (a - 1) + (1 / 4 - (m : ℝ) ^ 2) = 0 := by
      dsimp [a]
      push_cast
      ring
    calc
      _ = (a * (a - 1) * s ^ (a - 2) * c ^ 2 - a * s ^ a +
          (t3k l) ^ 2 * s ^ a + (1 / 4 - (m : ℝ) ^ 2) * (s ^ a / s ^ 2)) *
            p.eval c := by ring
      _ = (a * (a - 1) * s ^ (a - 2) * (1 - s ^ 2) - a * s ^ a +
          (t3k l) ^ 2 * s ^ a + (1 / 4 - (m : ℝ) ^ 2) * s ^ (a - 2)) *
            p.eval c := by rw [hc2, hdiv]
      _ = ((t3k l) ^ 2 - a ^ 2) * s ^ a * p.eval c := by
          have hpot :
              a * (a - 1) * s ^ (a - 2) * (1 - s ^ 2) - a * s ^ a +
                  (t3k l) ^ 2 * s ^ a + (1 / 4 - (m : ℝ) ^ 2) * s ^ (a - 2) =
                ((t3k l) ^ 2 - a ^ 2) * s ^ a := by
            calc
              _ = (a * (a - 1) + (1 / 4 - (m : ℝ) ^ 2)) * s ^ (a - 2) -
                    a * (a - 1) * s ^ (a - 2) * s ^ 2 - a * s ^ a +
                    (t3k l) ^ 2 * s ^ a := by ring
              _ = 0 * s ^ (a - 2) - a * (a - 1) * s ^ a - a * s ^ a +
                    (t3k l) ^ 2 * s ^ a := by
                rw [hconst]
                calc
                  _ = 0 * s ^ (a - 2) - a * (a - 1) * (s ^ (a - 2) * s ^ 2) -
                        a * s ^ a + (t3k l) ^ 2 * s ^ a := by ring
                  _ = _ := by rw [hpow2]
              _ = _ := by ring
          rw [hpot]
      _ = _ := by rw [hlambda]
  have hpterm2 :
      (a * (a - 1) * s ^ (a - 2) * c ^ 2 - a * s ^ a) * p.eval c +
        ((t3k l) ^ 2 + (1 / 4 - (m : ℝ) ^ 2) / s ^ 2) *
          (s ^ a * p.eval c) =
        ((l : ℝ) - m) * ((l : ℝ) + m + 1) * s ^ a * p.eval c := by
    calc
      _ = (a * (a - 1) * s ^ (a - 2) * c ^ 2 - a * s ^ a +
          ((t3k l) ^ 2 + (1 / 4 - (m : ℝ) ^ 2) / s ^ 2) * s ^ a) * p.eval c := by ring
      _ = _ := hpterm
  have hcoef : 2 * a + 1 = 2 * ((m : ℝ) + 1) := by
    dsimp [a]
    push_cast
    ring
  have t3_cross_sum (x y : ℝ) :
      -a * x * y + -a * x * y + x * (-y) = -(2 * a + 1) * (x * y) := by
    ring
  have hcrossTotal :
      (a * s ^ (a - 1) * c) * (-s * p.derivative.eval c) +
        (a * s ^ (a - 1) * c) * (-s * p.derivative.eval c) +
        s ^ a * (-c * p.derivative.eval c) =
        -2 * ((m : ℝ) + 1) * s ^ a * c * p.derivative.eval c := by
    generalize hX : s ^ a = X at *
    rw [hcross]
    simpa only [mul_assoc] using
      t3_cross_total_generic a X c (p.derivative.eval c) (m : ℝ) hcoef
  have hbaseODE :
    deriv (deriv (fun z : ℝ => f z * g z)) t +
        ((t3k l) ^ 2 * t3q l m t ^ 2 + t3r t) * (f t * g t) = 0 := by
    rw [t3_second_product f g t hf hg hdf hdg hnear,
      hddf, hddg, hdfval, hgval, hV]
    calc
      _ = ((a * (a - 1) * s ^ (a - 2) * c ^ 2 - a * s ^ a) * p.eval c +
          ((t3k l) ^ 2 + (1 / 4 - (m : ℝ) ^ 2) / s ^ 2) *
            (s ^ a * p.eval c)) +
          (a * s ^ (a - 1) * c) * (-s * p.derivative.eval c) +
          (a * s ^ (a - 1) * c) * (-s * p.derivative.eval c) +
          s ^ a * (s ^ 2 * p.derivative.derivative.eval c -
            c * p.derivative.eval c) := by
        dsimp [f, g]
        ring
      _ = s ^ a * (s ^ 2 * p.derivative.derivative.eval c -
          2 * ((m : ℝ) + 1) * c * p.derivative.eval c +
          ((l : ℝ) - m) * ((l : ℝ) + m + 1) * p.eval c) := by
        rw [hpterm2]
        calc
          _ = ((l : ℝ) - m) * ((l : ℝ) + m + 1) * s ^ a * p.eval c +
              ((a * s ^ (a - 1) * c) * (-s * p.derivative.eval c) +
                (a * s ^ (a - 1) * c) * (-s * p.derivative.eval c) +
                s ^ a * (-c * p.derivative.eval c)) +
              s ^ a * s ^ 2 * p.derivative.derivative.eval c := by ring
          _ = _ := by rw [hcrossTotal]; ring
      _ = 0 := by rw [hODE]; ring
  have hFsecond : deriv (deriv F) t =
      C * deriv (deriv (fun z : ℝ => f z * g z)) t := by
    have hEq : deriv F =ᶠ[nhds t] (fun z => C * deriv (fun y : ℝ => f y * g y) z) := by
      filter_upwards [hnear] with z hz
      exact deriv_const_mul C (hz.1.mul hz.2)
    calc
      _ = deriv (fun z => C * deriv (fun y : ℝ => f y * g y) z) t := hEq.deriv_eq
      _ = _ := deriv_const_mul C
        ((hprodCD.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hFode : deriv (deriv F) t +
      ((t3k l) ^ 2 * t3q l m t ^ 2 + t3r t) * F t = 0 := by
    rw [hFsecond]
    dsimp [F]
    calc
      C * deriv (deriv (fun z : ℝ => f z * g z)) t +
          (t3k l ^ 2 * t3q l m t ^ 2 + t3r t) * (C * (f t * g t)) =
        C * (deriv (deriv (fun z : ℝ => f z * g z)) t +
          (t3k l ^ 2 * t3q l m t ^ 2 + t3r t) * (f t * g t)) := by ring
      _ = 0 := by rw [hbaseODE]; ring
  have hD1 : deriv (t3u l m) =ᶠ[nhds t] deriv F := hlocal.deriv
  have hD2 : deriv (deriv (t3u l m)) t = deriv (deriv F) t := hD1.deriv_eq
  have huval : t3u l m t = F t := hlocal.self_of_nhds
  constructor
  · exact huCD
  · rw [hD2, huval]
    exact hFode


end SphereLib.Slepian.Internal.BulkVariance.AngularEquation
