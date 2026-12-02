import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! Internal: machine-found (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner
open SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! The proof of `IntegralOrthogonality.NormStep`. -/

namespace SphereLib.Wigner.Internal.IntegralOrthogonality.NormStep

-- WORTH_wo_norm_step: woRecursion -> woOrthDiff -> woNormStep
-- Helper lemmas are prefixed wons_.  Every interval integral is wrapped in
-- parentheses so that the integral binder does not swallow surrounding terms.

/-! ### pure algebra of the two recursions multiplied by a neighbouring d -/

theorem wons_alg_left (A a' a c cb s d0 d1 dm : ℝ)
    (h : a' * d1 = A * (cb - c) * d0 - a * dm) :
    a' * (d1 ^ 2 * s) =
      A * (cb * (d0 * d1 * s)) + A * (-c) * (d0 * d1 * s) - a * (dm * d1 * s) := by
  rw [pow_two]
  have h1 : a' * (d1 * d1 * s) = (a' * d1) * (d1 * s) := by ring
  rw [h1, h]
  ring

theorem wons_alg_right (A a' a c cb s d0 d1 d2 : ℝ)
    (h : a' * d2 = A * (cb - c) * d1 - a * d0) :
    a' * (d2 * d0 * s) =
      A * (cb * (d0 * d1 * s)) + A * (-c) * (d0 * d1 * s) - a * (d0 ^ 2 * s) := by
  rw [pow_two]
  have h1 : a' * (d2 * d0 * s) = (a' * d2) * (d0 * s) := by ring
  rw [h1, h]
  ring

/-! ### continuity of the small-d functions -/

theorem wons_smallD_cont (l : ℕ) (m' m : ℤ) : Continuous (fun β : ℝ => SphereLib.Wigner.smallD l m' m β) := by
  unfold SphereLib.Wigner.smallD
  fun_prop

theorem wons_cont_pair (a b : ℕ) (m' m : ℤ) :
    Continuous (fun β : ℝ => SphereLib.Wigner.smallD a m' m β * SphereLib.Wigner.smallD b m' m β * Real.sin β) :=
  ((wons_smallD_cont a m' m).mul (wons_smallD_cont b m' m)).mul Real.continuous_sin

/-! ### interval integral toolkit -/

theorem wons_int3 (F G H : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    (∫ β in (0:ℝ)..Real.pi, F β + G β - H β) =
      ((∫ β in (0:ℝ)..Real.pi, F β) + (∫ β in (0:ℝ)..Real.pi, G β)) - (∫ β in (0:ℝ)..Real.pi, H β) := by
  have e1 : (∫ β in (0:ℝ)..Real.pi, F β + G β - H β)
      = (∫ β in (0:ℝ)..Real.pi, (F + G) β) - (∫ β in (0:ℝ)..Real.pi, H β) :=
    intervalIntegral.integral_sub ((Continuous.add hF hG).intervalIntegrable 0 Real.pi)
      (hH.intervalIntegrable 0 Real.pi)
  have e2 : (∫ β in (0:ℝ)..Real.pi, (F + G) β)
      = (∫ β in (0:ℝ)..Real.pi, F β) + (∫ β in (0:ℝ)..Real.pi, G β) :=
    intervalIntegral.integral_add (hF.intervalIntegrable 0 Real.pi) (hG.intervalIntegrable 0 Real.pi)
  rw [e2] at e1
  exact e1

theorem wons_int_mul_const (c : ℝ) (F : ℝ → ℝ) :
    (∫ β in (0:ℝ)..Real.pi, c * F β) = c * (∫ β in (0:ℝ)..Real.pi, F β) :=
  intervalIntegral.integral_const_mul c F

/-! ### the two explicit low cases -/

theorem wons_smallD_zero (β : ℝ) : SphereLib.Wigner.smallD 0 0 0 β = 1 := by
  norm_num [SphereLib.Wigner.smallD, SphereLib.Wigner.facZ, SphereLib.Wigner.invFacZ]

theorem wons_smallD_one (β : ℝ) : SphereLib.Wigner.smallD 1 0 0 β = Real.cos β := by
  have hsum : SphereLib.Wigner.smallD 1 0 0 β = Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 := by
    norm_num [SphereLib.Wigner.smallD, SphereLib.Wigner.facZ, SphereLib.Wigner.invFacZ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hsum, ← Real.cos_two_mul' (β / 2)]
  congr 1
  field_simp

theorem wons_int_sin : (∫ β in (0:ℝ)..Real.pi, Real.sin β) = 2 := by
  have hderiv : deriv (fun y : ℝ => -Real.cos y) = fun y => Real.sin y := by
    funext y
    have h2 : deriv (fun y : ℝ => -Real.cos y) y = - -Real.sin y := (Real.hasDerivAt_cos y).neg.deriv
    rw [h2]
    ring
  have hdiff : ∀ x ∈ Set.uIcc (0:ℝ) Real.pi, DifferentiableAt ℝ (fun y : ℝ => -Real.cos y) x := by
    intro x _
    fun_prop
  have hcont : ContinuousOn (fun y : ℝ => Real.sin y) (Set.uIcc (0:ℝ) Real.pi) :=
    Real.continuous_sin.continuousOn
  have key := intervalIntegral.integral_deriv_eq_sub' (fun y : ℝ => -Real.cos y) hderiv hdiff hcont
  exact key.trans (by norm_num)

theorem wons_int_cos_sq_sin : (∫ β in (0:ℝ)..Real.pi, Real.cos β ^ 2 * Real.sin β) = 2 / 3 := by
  have hderiv : deriv (fun y : ℝ => -(Real.cos y) ^ 3 / 3) = fun y => Real.cos y ^ 2 * Real.sin y := by
    funext y
    have h := ((Real.hasDerivAt_cos y).fun_pow 3).neg.div_const 3
    have h2 : deriv (fun y : ℝ => -(Real.cos y) ^ 3 / 3) y = -(↑3 * Real.cos y ^ (3 - 1) * -Real.sin y) / 3 := h.deriv
    rw [h2]
    push_cast
    ring
  have hdiff : ∀ x ∈ Set.uIcc (0:ℝ) Real.pi, DifferentiableAt ℝ (fun y : ℝ => -(Real.cos y) ^ 3 / 3) x := by
    intro x _
    fun_prop
  have hcont : ContinuousOn (fun y : ℝ => Real.cos y ^ 2 * Real.sin y) (Set.uIcc (0:ℝ) Real.pi) :=
    (Real.continuous_cos.pow 2).mul Real.continuous_sin |>.continuousOn
  have key := intervalIntegral.integral_deriv_eq_sub' (fun y : ℝ => -(Real.cos y) ^ 3 / 3) hderiv hdiff hcont
  exact key.trans (by norm_num)

/-! ### the pointwise identities from the two applications of the recursion -/

theorem wons_pt_left (hrec : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woRecursion)
    (l : ℕ) (m' m : ℤ) (β : ℝ) (hl : 1 ≤ l) (hm' : |m'| ≤ (l:ℤ)) (hm : |m| ≤ (l:ℤ)) :
    SphereLib.Wigner.smallDAlpha (l + 1) m' m * (SphereLib.Wigner.smallD (l + 1) m' m β ^ 2 * Real.sin β)
      = (2 * (l:ℝ) + 1) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
        + (2 * (l:ℝ) + 1) * (-(↑m' * ↑m / (↑l * (↑l + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)
        - SphereLib.Wigner.smallDAlpha l m' m * (SphereLib.Wigner.smallD (l - 1) m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β) :=
  wons_alg_left _ _ _ _ _ _ _ _ _ (hrec l m' m β hl hm' hm)

theorem wons_pt_right (hrec : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woRecursion)
    (l : ℕ) (m' m : ℤ) (β : ℝ) (h1 : 1 ≤ l + 1) (hm1' : |m'| ≤ ((l + 1 : ℕ) : ℤ)) (hm1 : |m| ≤ ((l + 1 : ℕ) : ℤ)) :
    SphereLib.Wigner.smallDAlpha (l + 2) m' m * (SphereLib.Wigner.smallD (l + 2) m' m β * SphereLib.Wigner.smallD l m' m β * Real.sin β)
      = (2 * (l:ℝ) + 3) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
        + (2 * (l:ℝ) + 3) * (-(↑m' * ↑m / (↑(l + 1) * (↑(l + 1) + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)
        - SphereLib.Wigner.smallDAlpha (l + 1) m' m * (SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) := by
  have h := hrec (l + 1) m' m β h1 hm1' hm1
  have hc : (2:ℝ) * ↑(l + 1) + 1 = 2 * ↑l + 3 := by push_cast; ring
  rw [hc, Nat.add_sub_cancel] at h
  exact wons_alg_right _ _ _ _ _ _ _ _ _ h

/-! ### positivity of the recursion coefficient at l+1 -/

theorem wons_alpha_pos (l : ℕ) (m' m : ℤ) (hm' : |m'| ≤ (l:ℤ)) (hm : |m| ≤ (l:ℤ)) :
    0 < SphereLib.Wigner.smallDAlpha (l + 1) m' m := by
  have hz1 : (m' : ℤ) ^ 2 < ((l + 1 : ℕ) : ℤ) ^ 2 := by
    have h1 : |m'| < ((l + 1 : ℕ) : ℤ) := lt_of_le_of_lt hm' (by omega)
    have h2 : |m'| < |((l + 1 : ℕ) : ℤ)| := by rwa [abs_of_nonneg (Int.natCast_nonneg (l + 1))]
    exact sq_lt_sq.mpr h2
  have hz2 : (m : ℤ) ^ 2 < ((l + 1 : ℕ) : ℤ) ^ 2 := by
    have h1 : |m| < ((l + 1 : ℕ) : ℤ) := lt_of_le_of_lt hm (by omega)
    have h2 : |m| < |((l + 1 : ℕ) : ℤ)| := by rwa [abs_of_nonneg (Int.natCast_nonneg (l + 1))]
    exact sq_lt_sq.mpr h2
  have h1 : (0:ℝ) < ((l + 1 : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2 := by
    have hzz : (((m' : ℤ) ^ 2 : ℤ) : ℝ) < (((((l + 1 : ℕ) : ℤ) ^ 2 : ℤ)) : ℝ) := Int.cast_lt.mpr hz1
    push_cast at hzz
    push_cast
    linarith
  have h2 : (0:ℝ) < ((l + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    have hzz : (((m : ℤ) ^ 2 : ℤ) : ℝ) < (((((l + 1 : ℕ) : ℤ) ^ 2 : ℤ)) : ℝ) := Int.cast_lt.mpr hz2
    push_cast at hzz
    push_cast
    linarith
  have h3 : (0:ℝ) < (((l + 1 : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2) * (((l + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) := mul_pos h1 h2
  have h4 : 0 < Real.sqrt ((((l + 1 : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2) * (((l + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2)) :=
    Real.sqrt_pos.mpr h3
  show 0 < Real.sqrt ((((l + 1 : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2) * (((l + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2)) / ((l + 1 : ℕ) : ℝ)
  exact div_pos h4 (by positivity)

/-! ### the two integrated relations -/

theorem wons_rel_left (hrec : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woRecursion)
    (horth : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woOrthDiff)
    (l : ℕ) (m' m : ℤ) (hl : 1 ≤ l) (hm' : |m'| ≤ (l:ℤ)) (hm : |m| ≤ (l:ℤ)) :
    SphereLib.Wigner.smallDAlpha (l + 1) m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l + 1) m' m β ^ 2 * Real.sin β)
      = (2 * (l:ℝ) + 1) * (∫ β in (0:ℝ)..Real.pi, Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)) := by
  have hI : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallDAlpha (l + 1) m' m * (SphereLib.Wigner.smallD (l + 1) m' m β ^ 2 * Real.sin β))
      = (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 1) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
          + (2 * (l:ℝ) + 1) * (-(↑m' * ↑m / (↑l * (↑l + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)
          - SphereLib.Wigner.smallDAlpha l m' m * (SphereLib.Wigner.smallD (l - 1) m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)) := by
    apply intervalIntegral.integral_congr
    intro β _
    exact wons_pt_left hrec l m' m β hl hm' hm
  have hL : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallDAlpha (l + 1) m' m * (SphereLib.Wigner.smallD (l + 1) m' m β ^ 2 * Real.sin β))
      = SphereLib.Wigner.smallDAlpha (l + 1) m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l + 1) m' m β ^ 2 * Real.sin β) :=
    intervalIntegral.integral_const_mul _ _
  have hval : (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 1) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
          + (2 * (l:ℝ) + 1) * (-(↑m' * ↑m / (↑l * (↑l + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)
          - SphereLib.Wigner.smallDAlpha l m' m * (SphereLib.Wigner.smallD (l - 1) m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
      = (2 * (l:ℝ) + 1) * (∫ β in (0:ℝ)..Real.pi, Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)) := by
    have h3 : (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 1) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
          + (2 * (l:ℝ) + 1) * (-(↑m' * ↑m / (↑l * (↑l + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)
          - SphereLib.Wigner.smallDAlpha l m' m * (SphereLib.Wigner.smallD (l - 1) m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
        = ((∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 1) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)))
            + (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 1) * (-(↑m' * ↑m / (↑l * (↑l + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)))
          - (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallDAlpha l m' m * (SphereLib.Wigner.smallD (l - 1) m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)) :=
      wons_int3 _ _ _
        (continuous_const.mul (Real.continuous_cos.mul (wons_cont_pair l (l + 1) m' m)))
        (continuous_const.mul (wons_cont_pair l (l + 1) m' m))
        (continuous_const.mul (wons_cont_pair (l - 1) (l + 1) m' m))
    have c1 : (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 1) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)))
        = (2 * (l:ℝ) + 1) * (∫ β in (0:ℝ)..Real.pi, Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)) :=
      wons_int_mul_const _ _
    have c2 : (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 1) * (-(↑m' * ↑m / (↑l * (↑l + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
        = (2 * (l:ℝ) + 1) * (-(↑m' * ↑m / (↑l * (↑l + 1)))) * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β) :=
      wons_int_mul_const _ _
    have c3 : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallDAlpha l m' m * (SphereLib.Wigner.smallD (l - 1) m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
        = SphereLib.Wigner.smallDAlpha l m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l - 1) m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β) :=
      wons_int_mul_const _ _
    have hx : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β) = 0 :=
      horth l (l + 1) m' m (by omega)
    have hy : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l - 1) m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β) = 0 :=
      horth (l - 1) (l + 1) m' m (by omega)
    rw [h3, c1, c2, c3, hx, hy]
    ring
  rw [← hL, hI, hval]

theorem wons_rel_right (hrec : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woRecursion)
    (horth : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woOrthDiff)
    (l : ℕ) (m' m : ℤ) (hm' : |m'| ≤ (l:ℤ)) (hm : |m| ≤ (l:ℤ)) :
    SphereLib.Wigner.smallDAlpha (l + 1) m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β)
      = (2 * (l:ℝ) + 3) * (∫ β in (0:ℝ)..Real.pi, Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)) := by
  have hI : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallDAlpha (l + 2) m' m * (SphereLib.Wigner.smallD (l + 2) m' m β * SphereLib.Wigner.smallD l m' m β * Real.sin β))
      = (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 3) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
          + (2 * (l:ℝ) + 3) * (-(↑m' * ↑m / (↑(l + 1) * (↑(l + 1) + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)
          - SphereLib.Wigner.smallDAlpha (l + 1) m' m * (SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β)) := by
    apply intervalIntegral.integral_congr
    intro β _
    exact wons_pt_right hrec l m' m β (by omega) (by omega) (by omega)
  have hL : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallDAlpha (l + 2) m' m * (SphereLib.Wigner.smallD (l + 2) m' m β * SphereLib.Wigner.smallD l m' m β * Real.sin β))
      = SphereLib.Wigner.smallDAlpha (l + 2) m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l + 2) m' m β * SphereLib.Wigner.smallD l m' m β * Real.sin β) :=
    intervalIntegral.integral_const_mul _ _
  have hval : (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 3) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
          + (2 * (l:ℝ) + 3) * (-(↑m' * ↑m / (↑(l + 1) * (↑(l + 1) + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)
          - SphereLib.Wigner.smallDAlpha (l + 1) m' m * (SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β))
      = (2 * (l:ℝ) + 3) * (∫ β in (0:ℝ)..Real.pi, Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
        - SphereLib.Wigner.smallDAlpha (l + 1) m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) := by
    have h3 : (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 3) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
          + (2 * (l:ℝ) + 3) * (-(↑m' * ↑m / (↑(l + 1) * (↑(l + 1) + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)
          - SphereLib.Wigner.smallDAlpha (l + 1) m' m * (SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β))
        = ((∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 3) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)))
            + (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 3) * (-(↑m' * ↑m / (↑(l + 1) * (↑(l + 1) + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)))
          - (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallDAlpha (l + 1) m' m * (SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β)) :=
      wons_int3 _ _ _
        (continuous_const.mul (Real.continuous_cos.mul (wons_cont_pair l (l + 1) m' m)))
        (continuous_const.mul (wons_cont_pair l (l + 1) m' m))
        (continuous_const.mul (((wons_smallD_cont l m' m).pow 2).mul Real.continuous_sin))
    have c1 : (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 3) * (Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)))
        = (2 * (l:ℝ) + 3) * (∫ β in (0:ℝ)..Real.pi, Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β)) :=
      wons_int_mul_const _ _
    have c2 : (∫ β in (0:ℝ)..Real.pi, (2 * (l:ℝ) + 3) * (-(↑m' * ↑m / (↑(l + 1) * (↑(l + 1) + 1)))) * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
        = (2 * (l:ℝ) + 3) * (-(↑m' * ↑m / (↑(l + 1) * (↑(l + 1) + 1)))) * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β) :=
      wons_int_mul_const _ _
    have c3 : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallDAlpha (l + 1) m' m * (SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β))
        = SphereLib.Wigner.smallDAlpha (l + 1) m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) :=
      wons_int_mul_const _ _
    have hx : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β) = 0 :=
      horth l (l + 1) m' m (by omega)
    rw [h3, c1, c2, c3, hx]
    ring
  have horth2 : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l + 2) m' m β * SphereLib.Wigner.smallD l m' m β * Real.sin β) = 0 :=
    horth (l + 2) l m' m (by omega)
  have key : (2 * (l:ℝ) + 3) * (∫ β in (0:ℝ)..Real.pi, Real.cos β * (SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD (l + 1) m' m β * Real.sin β))
        - SphereLib.Wigner.smallDAlpha (l + 1) m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) = 0 := by
    rw [← hval, ← hI, hL, horth2]
    ring
  linarith

/-! ### the leaf -/

theorem main (hrec : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woRecursion)
    (horth : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woOrthDiff) :
    SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woNormStep := by
  intro l m' m hyp
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hm'm : m' = 0 ∧ m = 0 := by
      have h := max_le_iff.mp hyp
      exact ⟨abs_nonpos_iff.mp h.1, abs_nonpos_iff.mp h.2⟩
    rcases hm'm with ⟨rfl, rfl⟩
    have h1 : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (0 + 1) 0 0 β ^ 2 * Real.sin β)
        = (∫ β in (0:ℝ)..Real.pi, Real.cos β ^ 2 * Real.sin β) := by
      rw [Nat.zero_add]
      apply intervalIntegral.integral_congr
      intro β _
      show SphereLib.Wigner.smallD 1 0 0 β ^ 2 * Real.sin β = Real.cos β ^ 2 * Real.sin β
      rw [wons_smallD_one]
    have h0 : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD 0 0 0 β ^ 2 * Real.sin β)
        = (∫ β in (0:ℝ)..Real.pi, Real.sin β) := by
      apply intervalIntegral.integral_congr
      intro β _
      show SphereLib.Wigner.smallD 0 0 0 β ^ 2 * Real.sin β = Real.sin β
      rw [wons_smallD_zero, one_pow, one_mul]
    rw [h1, h0, wons_int_cos_sq_sin, wons_int_sin]
    norm_num
  · have hl' : 1 ≤ l := by omega
    have hm' : |m'| ≤ (l:ℤ) := (max_le_iff.mp hyp).1
    have hm : |m| ≤ (l:ℤ) := (max_le_iff.mp hyp).2
    have K1 := wons_rel_left hrec horth l m' m hl' hm' hm
    have K2 := wons_rel_right hrec horth l m' m hm' hm
    have ha : 0 < SphereLib.Wigner.smallDAlpha (l + 1) m' m := wons_alpha_pos l m' m hm' hm
    have hchain : SphereLib.Wigner.smallDAlpha (l + 1) m' m * ((2 * (l:ℝ) + 3) * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l + 1) m' m β ^ 2 * Real.sin β))
        = SphereLib.Wigner.smallDAlpha (l + 1) m' m * ((2 * (l:ℝ) + 1) * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β)) := by
      have e1 : SphereLib.Wigner.smallDAlpha (l + 1) m' m * ((2 * (l:ℝ) + 3) * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l + 1) m' m β ^ 2 * Real.sin β))
          = (2 * (l:ℝ) + 3) * (SphereLib.Wigner.smallDAlpha (l + 1) m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l + 1) m' m β ^ 2 * Real.sin β)) := by ring
      have e2 : SphereLib.Wigner.smallDAlpha (l + 1) m' m * ((2 * (l:ℝ) + 1) * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β))
          = (2 * (l:ℝ) + 1) * (SphereLib.Wigner.smallDAlpha (l + 1) m' m * (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β)) := by ring
      rw [e1, e2, K1, K2]
      ring
    exact mul_left_cancel₀ ha.ne' hchain


end SphereLib.Wigner.Internal.IntegralOrthogonality.NormStep
