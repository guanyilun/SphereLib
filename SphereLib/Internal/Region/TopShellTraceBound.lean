import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.ShellMomentMassBound
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
open Matrix

/-! leaf P466_whole of blueprint P466 -/

namespace SphereLib.Internal.Region.TopShellTraceBound

-- P466_whole: analytic preparation (derivatives of expNegInvGlue / Real.smoothTransition).

theorem p466_ediff (x : ℝ) : deriv expNegInvGlue x = (x⁻¹) ^ 2 * expNegInvGlue x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  simp only [Polynomial.derivative_one, sub_zero, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, mul_one, one_mul] at h
  exact h.deriv

theorem p466_e_pos (x : ℝ) (hx : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
  show (if x ≤ 0 then (0:ℝ) else Real.exp (-x⁻¹)) = Real.exp (-x⁻¹)
  simp [hx]

theorem p466_u2exp (u : ℝ) (hu : 2 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 1 := by
  have hup : 0 < u := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have h2 : 2 * Real.log u ≤ u := by
    have hA : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hmul : Real.log (2 * (u / 2)) = Real.log 2 + Real.log (u / 2) :=
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (u / 2 : ℝ) ≠ 0)
    rw [mul_div_cancel₀ u (by norm_num : (2:ℝ) ≠ 0)] at hmul
    have hB := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 2)
    rw [mul_sub, mul_one, mul_div_cancel₀ u (by norm_num : (2:ℝ) ≠ 0)] at hB
    rw [hmul]
    nlinarith
  have h3 : Real.log (u ^ 2) ≤ u := by
    rw [Real.log_pow]
    exact h2
  have h4 : u ^ 2 ≤ Real.exp u :=
    (Real.log_le_iff_le_exp (by positivity : 0 < u ^ 2)).mp h3
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos u)).mpr h4

theorem p466_ratio1 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * b / (a + b) ^ 2 ≤ a / b := by
  have h1 : 0 < (a + b) ^ 2 := by positivity
  rw [div_le_div_iff₀ h1 hb]
  nlinarith [sq_nonneg (a + b), sq_nonneg a]

theorem p466_ratio2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * b / (a + b) ^ 2 ≤ 1 / 4 := by
  have h1 : 0 < (a + b) ^ 2 := by positivity
  rw [div_le_iff₀ h1]
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

theorem p466_exp_two_le : Real.exp 2 ≤ 9 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h1 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
  rw [h]
  nlinarith [Real.exp_nonneg (1:ℝ)]

theorem p466_st_deriv (x : ℝ) :
    deriv Real.smoothTransition x =
      (expNegInvGlue x * expNegInvGlue (1 - x) * ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2))
        / (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by
  have hEd : DifferentiableAt ℝ expNegInvGlue x := by
    simpa using expNegInvGlue.differentiable_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  have hE : HasDerivAt expNegInvGlue (deriv expNegInvGlue x) x := hEd.hasDerivAt
  have hE1' : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 - x)) (1 - x) := by
    have h : DifferentiableAt ℝ expNegInvGlue (1 - x) := by
      simpa using expNegInvGlue.differentiable_polynomial_eval_inv_mul (1 : Polynomial ℝ) (1 - x)
    exact h.hasDerivAt
  have hinner : HasDerivAt (fun y : ℝ => (1:ℝ) - y) (-1) x :=
    HasDerivAt.const_sub 1 (hasDerivAt_id x)
  have hc : HasDerivAt (expNegInvGlue ∘ (fun y : ℝ => (1:ℝ) - y))
      (deriv expNegInvGlue (1 - x) * (-1)) x :=
    HasDerivAt.comp (h := fun y : ℝ => (1:ℝ) - y) (h₂ := expNegInvGlue)
      (h₂' := deriv expNegInvGlue (1 - x)) (h' := (-1:ℝ)) (x := x) hE1' hinner
  have hE1 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (deriv expNegInvGlue (1 - x) * (-1)) x := hc
  have hG : HasDerivAt (fun y : ℝ => expNegInvGlue y + expNegInvGlue (1 - y))
      (deriv expNegInvGlue x + deriv expNegInvGlue (1 - x) * (-1)) x :=
    hE.add hE1
  have hd : 0 < expNegInvGlue x + expNegInvGlue (1 - x) :=
    Real.smoothTransition.pos_denom x
  have hdiv : HasDerivAt (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      ((deriv expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x))
        - expNegInvGlue x * (deriv expNegInvGlue x + deriv expNegInvGlue (1 - x) * (-1)))
        / (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x :=
    hE.div hG (ne_of_gt hd)
  have hfun : (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      = Real.smoothTransition := rfl
  have hnum : deriv expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x))
      - expNegInvGlue x * (deriv expNegInvGlue x + deriv expNegInvGlue (1 - x) * (-1))
      = expNegInvGlue x * expNegInvGlue (1 - x) * ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2) := by
    rw [p466_ediff, p466_ediff (1 - x)]
    ring
  rw [hfun] at hdiv
  rw [← hnum]
  exact hdiv.deriv

-- P466_whole: stage 2 — explicit derivative bound and Lipschitz bound for Real.smoothTransition.

theorem p466_shape (a b c d : ℝ) : a * b * c / d = (a * b / d) * c := by
  rw [div_mul_eq_mul_div]

theorem p466_key (s t : ℝ) (hs : 2 ≤ s) (ht : 0 < t) (ht2 : t ≤ 2) :
    Real.exp (-s) * Real.exp (-t) * (s ^ 2 + t ^ 2) / (Real.exp (-s) + Real.exp (-t)) ^ 2 ≤ 10 := by
  have hA : 0 < Real.exp (-s) := Real.exp_pos _
  have hB : 0 < Real.exp (-t) := Real.exp_pos _
  have hrat : Real.exp (-s) / Real.exp (-t) = Real.exp t * Real.exp (-s) := by
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  have hb1 : Real.exp (-s) * Real.exp (-t) / (Real.exp (-s) + Real.exp (-t)) ^ 2
      ≤ Real.exp (-s) / Real.exp (-t) := p466_ratio1 _ _ hA hB
  have hb2 : Real.exp (-s) * Real.exp (-t) / (Real.exp (-s) + Real.exp (-t)) ^ 2
      ≤ 1 / 4 := p466_ratio2 _ _ hA hB
  have hdec : Real.exp (-s) * s ^ 2 ≤ 1 := by
    have h := p466_u2exp s hs
    rw [mul_comm] at h
    exact h
  have hexp : Real.exp t ≤ Real.exp 2 := Real.exp_le_exp.mpr ht2
  have h1 : Real.exp (-s) * Real.exp (-t) * s ^ 2 / (Real.exp (-s) + Real.exp (-t)) ^ 2 ≤ 9 := by
    rw [p466_shape]
    have h1a : (Real.exp (-s) * Real.exp (-t) / (Real.exp (-s) + Real.exp (-t)) ^ 2) * s ^ 2
        ≤ (Real.exp (-s) / Real.exp (-t)) * s ^ 2 :=
      mul_le_mul_of_nonneg_right hb1 (sq_nonneg s)
    have h1b : (Real.exp (-s) / Real.exp (-t)) * s ^ 2
        = Real.exp t * (Real.exp (-s) * s ^ 2) := by
      rw [hrat]
      ring
    have h1c : Real.exp t * (Real.exp (-s) * s ^ 2) ≤ 9 := by
      have e1 : 0 ≤ Real.exp (-s) * s ^ 2 := by positivity
      have e2 : Real.exp t * (Real.exp (-s) * s ^ 2) ≤ Real.exp 2 * (Real.exp (-s) * s ^ 2) :=
        mul_le_mul_of_nonneg_right hexp e1
      have e3 : Real.exp 2 * (Real.exp (-s) * s ^ 2) ≤ 9 := by
        have := mul_le_mul_of_nonneg_left hdec (Real.exp_nonneg 2)
        rw [mul_one] at this
        exact le_trans this p466_exp_two_le
      exact le_trans e2 e3
    rw [h1b] at h1a
    exact le_trans h1a h1c
  have h2 : Real.exp (-s) * Real.exp (-t) * t ^ 2 / (Real.exp (-s) + Real.exp (-t)) ^ 2 ≤ 1 := by
    rw [p466_shape]
    have h2a : (Real.exp (-s) * Real.exp (-t) / (Real.exp (-s) + Real.exp (-t)) ^ 2) * t ^ 2
        ≤ (1 / 4) * t ^ 2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg t)
    have ht3 : t ^ 2 ≤ 4 := by nlinarith
    calc
      (Real.exp (-s) * Real.exp (-t) / (Real.exp (-s) + Real.exp (-t)) ^ 2) * t ^ 2
          ≤ (1 / 4) * t ^ 2 := h2a
      _ ≤ (1 / 4) * 4 := mul_le_mul_of_nonneg_left ht3 (by norm_num)
      _ = 1 := by norm_num
  have hsp : Real.exp (-s) * Real.exp (-t) * (s ^ 2 + t ^ 2) / (Real.exp (-s) + Real.exp (-t)) ^ 2
      = Real.exp (-s) * Real.exp (-t) * s ^ 2 / (Real.exp (-s) + Real.exp (-t)) ^ 2
        + Real.exp (-s) * Real.exp (-t) * t ^ 2 / (Real.exp (-s) + Real.exp (-t)) ^ 2 := by
    rw [mul_add, add_div]
  rw [hsp]
  linarith

theorem p466_st_deriv_le (x : ℝ) : |deriv Real.smoothTransition x| ≤ 10 := by
  rw [p466_st_deriv]
  have hnn : 0 ≤ expNegInvGlue x * expNegInvGlue (1 - x) * ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2) :=
    mul_nonneg (mul_nonneg (expNegInvGlue.nonneg x) (expNegInvGlue.nonneg (1 - x)))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have habs : |(expNegInvGlue x * expNegInvGlue (1 - x) * ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2))
        / (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2|
      = (expNegInvGlue x * expNegInvGlue (1 - x) * ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2))
        / (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 :=
    abs_of_nonneg (div_nonneg hnn (sq_nonneg _))
  rw [habs]
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    simp
  by_cases hx' : 1 ≤ x
  · have hb : expNegInvGlue (1 - x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    rw [hb]
    simp
  · have hx0 : 0 < x := lt_of_not_ge hx
    have hx1 : x < 1 := lt_of_not_ge hx'
    have hy0 : 0 < 1 - x := by linarith
    rw [p466_e_pos x hx0, p466_e_pos (1 - x) hy0]
    by_cases hxh : x ≤ 1 / 2
    · have hu : 2 ≤ x⁻¹ := by
        rw [le_inv_comm₀ (by norm_num : (0:ℝ) < 2) hx0]
        have : (2:ℝ)⁻¹ = 1 / 2 := by norm_num
        rw [this]
        exact hxh
      have hv : (1 - x)⁻¹ ≤ 2 := by
        rw [← inv_inv (2:ℝ)]
        exact (inv_le_inv₀ (by positivity : 0 < 1 - x)
          (by norm_num : 0 < (2:ℝ)⁻¹)).mpr (by
            have : (2:ℝ)⁻¹ = 1 / 2 := by norm_num
            rw [this]; linarith)
      exact p466_key x⁻¹ (1 - x)⁻¹ hu (by positivity) hv
    · have hxh2 : 1 / 2 < x := lt_of_not_ge hxh
      have hu : 2 ≤ (1 - x)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num : (0:ℝ) < 2) hy0]
        have : (2:ℝ)⁻¹ = 1 / 2 := by norm_num
        rw [this]
        linarith
      have hv : x⁻¹ ≤ 2 := by
        rw [← inv_inv (2:ℝ)]
        exact (inv_le_inv₀ (by positivity : 0 < x)
          (by norm_num : 0 < (2:ℝ)⁻¹)).mpr (by
            have : (2:ℝ)⁻¹ = 1 / 2 := by norm_num
            rw [this]; linarith)
      have hkey := p466_key (1 - x)⁻¹ x⁻¹ hu (by positivity) hv
      rw [mul_comm (Real.exp (-x⁻¹)) (Real.exp (-(1 - x)⁻¹)),
        add_comm (x⁻¹ ^ 2) ((1 - x)⁻¹ ^ 2),
        add_comm (Real.exp (-x⁻¹)) (Real.exp (-(1 - x)⁻¹))]
      exact hkey

theorem p466_st_lip (a b : ℝ) :
    |Real.smoothTransition a - Real.smoothTransition b| ≤ 10 * |a - b| := by
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ Real.smoothTransition x := fun x =>
    (Real.smoothTransition.contDiff.differentiable (n := (1:ℕ∞)) one_ne_zero).differentiableAt
  have hkey : ∀ u v : ℝ, |Real.smoothTransition v - Real.smoothTransition u| ≤ 10 * |v - u| := by
    intro u v
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.smoothTransition)
      (s := Set.univ) (x := u) (y := v) (fun x _ => hdiff x)
      (fun x _ => p466_st_deriv_le x) convex_univ
      (trivial : u ∈ Set.univ) (trivial : v ∈ Set.univ)
    simpa [Real.norm_eq_abs] using h
  have e1 : |Real.smoothTransition a - Real.smoothTransition b|
      = |Real.smoothTransition b - Real.smoothTransition a| := abs_sub_comm _ _
  have e2 : |a - b| = |b - a| := abs_sub_comm _ _
  rw [e1, e2]
  exact hkey a b

-- P466_whole: stage 3 (v2) — E0/E1 bounds and the difference bound.

theorem p466_sum2 (L : ℕ) : (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1)) = ((L:ℝ) + 1) ^ 2 := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem p466_shell_diff (L j : ℕ) (hj : ¬ (2:ℝ) ^ j ≤ ((L:ℝ) + 1) / 4) :
    (∑ l ∈ Finset.range L,
        ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
      ≤ 57600 := by
  have hsq := SphereLib.Internal.Crossing.ShellMomentMassBound.sm_shellw_diffsq 10
    (by norm_num) p466_st_lip L j
  have hlt : ((L:ℝ) + 1) / 4 < (2:ℝ) ^ j := lt_of_not_ge hj
  have hx : ((L:ℝ) + 1) < (2:ℝ) ^ j * 4 := by
    rwa [div_lt_iff₀ (by norm_num : (0:ℝ) < 4)] at hlt
  have hpow : (2:ℝ) ^ (j + 2) = 4 * (2:ℝ) ^ j := by
    rw [pow_add]
    ring
  have h4sq : (4:ℝ) ^ j = ((2:ℝ) ^ j) ^ 2 := by
    rw [show (4:ℝ) = (2:ℝ) ^ 2 by norm_num]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hcore : ((L:ℝ) + 1) * (36 * (10:ℝ) ^ 2 * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j)) ≤ 57600 := by
    have h4 : 0 < (4:ℝ) ^ j := by positivity
    have h2j : 0 < (2:ℝ) ^ j := by positivity
    have hcleared : ((L:ℝ) + 1) * (36 * (10:ℝ) ^ 2) * (2:ℝ) ^ (j + 2) ≤ 57600 * (4:ℝ) ^ j := by
      rw [hpow, h4sq]
      have h1 : ((L:ℝ) + 1) * (36 * (10:ℝ) ^ 2) * (4 * (2:ℝ) ^ j)
          = 14400 * (((L:ℝ) + 1) * (2:ℝ) ^ j) := by ring
      rw [h1, pow_two]
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hx)
        (by positivity : 0 ≤ 14400 * (2:ℝ) ^ j)
      nlinarith [h2j]
    have hdiv : ((L:ℝ) + 1) * (36 * (10:ℝ) ^ 2) * (2:ℝ) ^ (j + 2) / (4:ℝ) ^ j ≤ 57600 :=
      (div_le_iff₀ h4).mpr hcleared
    have heq : ((L:ℝ) + 1) * (36 * (10:ℝ) ^ 2 * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j))
        = ((L:ℝ) + 1) * (36 * (10:ℝ) ^ 2) * (2:ℝ) ^ (j + 2) / (4:ℝ) ^ j := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [heq]
    exact hdiv
  exact le_trans hsq hcore

theorem p466_E0_bound (L : ℕ) (W : ℕ → ℝ) (hW : ∀ l ≤ L, 0 ≤ W l ∧ W l ≤ 1) :
    SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L W ≤ ((L:ℝ) + 1) ^ 2 / (4 * Real.pi) := by
  show (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * (W l) ^ 2) / (4 * Real.pi)
      ≤ ((L:ℝ) + 1) ^ 2 / (4 * Real.pi)
  have hsum : (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * (W l) ^ 2) ≤ ((L:ℝ) + 1) ^ 2 := by
    have h1 : ∀ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * (W l) ^ 2 ≤ 2 * (l:ℝ) + 1 := by
      intro l hl
      have hl' : l ≤ L := by
        have := Finset.mem_range.mp hl
        omega
      have hww := hW l hl'
      have hsq : (W l) ^ 2 ≤ 1 := by nlinarith [hww.1, hww.2]
      have hnn : 0 ≤ 2 * (l:ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hsq hnn
      simpa using this
    have h2 := Finset.sum_le_sum h1
    rw [p466_sum2 L] at h2
    exact h2
  exact div_le_div_of_nonneg_right hsum (by positivity)

theorem p466_E1_bound (L : ℕ) (W : ℕ → ℝ) (S : Finset ℕ) (hcard : S.card ≤ 2)
    (hd : ∀ l < L, ((l:ℝ) + 1) * (W (l + 1) - W l) ^ 2
      ≤ 2 * ∑ j ∈ S, ((l:ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
    (hSdiff : ∀ j ∈ S, (∑ l ∈ Finset.range L, ((l:ℝ) + 1) *
        (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) ≤ 57600)
    (hlast : ((L:ℝ) + 1) * (W L) ^ 2 ≤ 3) :
    SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L W ≤ (250000:ℝ) / (4 * Real.pi) := by
  have hg : ∀ l ≤ L, SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L W l = W l := by
    intro l hl
    show (if l ≤ L then W l else 0) = W l
    rw [if_pos hl]
  have hgtop : SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L W (L + 1) = 0 := by
    show (if (L + 1) ≤ L then W (L + 1) else 0) = 0
    rw [if_neg (by omega)]
  have hsum : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
      (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L W (l + 1)
        - SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L W l) ^ 2)
      = (∑ l ∈ Finset.range L, ((l:ℝ) + 1) * (W (l + 1) - W l) ^ 2) + ((L:ℝ) + 1) * (W L) ^ 2 := by
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro l hl
      have hl' : l < L := Finset.mem_range.mp hl
      rw [hg (l + 1) (by omega), hg l (le_of_lt hl')]
    · rw [hgtop, hg L le_rfl]
      ring
  have hmid : (∑ l ∈ Finset.range L, ((l:ℝ) + 1) * (W (l + 1) - W l) ^ 2) ≤ 230400 := by
    have hle : ∀ l ∈ Finset.range L, ((l:ℝ) + 1) * (W (l + 1) - W l) ^ 2
        ≤ 2 * ∑ j ∈ S, ((l:ℝ) + 1) *
            (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := by
      intro l hl
      exact hd l (Finset.mem_range.mp hl)
    have h1 := Finset.sum_le_sum hle
    have h2 : (∑ l ∈ Finset.range L, 2 * ∑ j ∈ S, ((l:ℝ) + 1) *
        (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
        = 2 * ∑ j ∈ S, (∑ l ∈ Finset.range L, ((l:ℝ) + 1) *
            (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) := by
      rw [← Finset.mul_sum (s := Finset.range L)
        (f := fun l => ∑ j ∈ S, ((l:ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
        (a := 2)]
      rw [Finset.sum_comm]
    rw [h2] at h1
    have h3 : (∑ j ∈ S, (∑ l ∈ Finset.range L, ((l:ℝ) + 1) *
        (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2))
        ≤ 57600 * (S.card : ℝ) := by
      have h := Finset.sum_le_sum (fun j hj => hSdiff j hj)
      rw [Finset.sum_const] at h
      rw [nsmul_eq_mul] at h
      have h' : (S.card : ℝ) * 57600 = 57600 * (S.card : ℝ) := by ring
      rw [h'] at h
      exact h
    have h4 : (S.card : ℝ) ≤ 2 := Nat.cast_le.mpr hcard
    have h5 : (57600:ℝ) * (S.card : ℝ) ≤ 57600 * 2 := mul_le_mul_of_nonneg_left h4 (by norm_num)
    have h6 : 2 * (∑ j ∈ S, (∑ l ∈ Finset.range L, ((l:ℝ) + 1) *
        (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2))
        ≤ 2 * ((57600:ℝ) * (S.card : ℝ)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    have h7 : (2:ℝ) * ((57600:ℝ) * (S.card : ℝ)) ≤ 230400 := by nlinarith [h5]
    exact le_trans h1 (le_trans h6 h7)
  have htot : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
      (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L W (l + 1)
        - SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L W l) ^ 2) ≤ 250000 := by
    rw [hsum]
    have := add_le_add hmid hlast
    norm_num at this
    linarith
  show (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
      (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L W (l + 1)
        - SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L W l) ^ 2) / (4 * Real.pi)
      ≤ (250000:ℝ) / (4 * Real.pi)
  exact div_le_div_of_nonneg_right htot (by positivity)

theorem p466_diff (L : ℕ) (t : ℕ → ℝ) (S : Finset ℕ)
    (hsub : S ⊆ Finset.range (SphereLib.Slepian.shellCount L))
    (hcard : S.card ≤ 2)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (hz : ∀ j, j ∉ S → t j = 0) (l : ℕ) (hl : l < L) :
    ((l:ℝ) + 1) *
      ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j (l + 1))
      - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j l)) ^ 2
      ≤ 2 * ∑ j ∈ S, ((l:ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := by
  classical
  have hdiff : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j (l + 1))
      - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j l)
      = ∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        t j * SphereLib.Slepian.shellWeight L j (l + 1) - t j * SphereLib.Slepian.shellWeight L j l
          = t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) := by
      intro j _; ring
    rw [Finset.sum_congr rfl h1]
    refine (Finset.sum_subset hsub ?_).symm
    intro j _ hj
    have hjS : j ∉ S := by simpa using hj
    rw [hz j hjS, zero_mul]
  have habs : |∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)|
      ≤ ∑ j ∈ S, |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l| := by
    have h1 : ∀ j ∈ S, |t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)|
        ≤ |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l| := by
      intro j hj
      have hw : 0 ≤ |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l| := abs_nonneg _
      calc |t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)|
          = |t j| * |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l| := abs_mul _ _
      _ = t j * |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l| := by
          rw [abs_of_nonneg (ht j).1]
      _ ≤ 1 * |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l| :=
          mul_le_mul_of_nonneg_right (ht j).2 hw
      _ = |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l| := one_mul _
    have h2 := Finset.abs_sum_le_sum_abs (s := S)
      (f := fun j : ℕ => t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l))
    exact le_trans h2 (Finset.sum_le_sum h1)
  have hsq : (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2
      ≤ (∑ j ∈ S, |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l|) ^ 2 := by
    have hpos : 0 ≤ ∑ j ∈ S, |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l| :=
      Finset.sum_nonneg (fun j _ => abs_nonneg _)
    have h1 : abs (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l))
        ≤ abs (∑ j ∈ S, |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l|) := by
      rw [abs_of_nonneg hpos]
      exact habs
    exact sq_le_sq.mpr h1
  have hcard' : (∑ j ∈ S, |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l|) ^ 2
      ≤ (S.card : ℝ) * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S)
      (f := fun j : ℕ => |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l|)
    simp only [sq_abs] at h
    exact h
  have hfin : (S.card : ℝ) * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2
      ≤ 2 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := by
    have h1 : (S.card : ℝ) ≤ 2 := Nat.cast_le.mpr hcard
    exact mul_le_mul_of_nonneg_right h1
      (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hbase : (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2
      ≤ 2 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 :=
    le_trans (le_trans hsq hcard') hfin
  have hconv : ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j (l + 1))
      - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j l)) ^ 2
      = (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2 := by
    rw [hdiff]
  have hbase2 : ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j (l + 1))
      - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j l)) ^ 2
      ≤ 2 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := by
    rw [hconv]
    exact hbase
  have hmul : ((l:ℝ) + 1) *
      ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j (l + 1))
      - (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j l)) ^ 2
      ≤ ((l:ℝ) + 1) * (2 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) :=
    mul_le_mul_of_nonneg_left hbase2 (by positivity)
  have hsh : ((l:ℝ) + 1) * (2 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
      = 2 * ∑ j ∈ S, ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := by
    have hs : ((l:ℝ) + 1) * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2
        = ∑ j ∈ S, ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 :=
      Finset.mul_sum (s := S)
        (f := fun j : ℕ => (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
        (a := (l:ℝ) + 1)
    rw [mul_left_comm ((l:ℝ) + 1) (2:ℝ) (∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2), hs]
  rw [hsh] at hmul
  exact hmul

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (P L : ℕ) (t : ℕ → ℝ),
  MeasurableSet Ω → (0 : ℝ) ≤ P →
  SphereLib.Slepian.crossingBound Ω ((P : ℝ)) →
  (∀ j, 0 ≤ t j ∧ t j ≤ 1) →
  (∀ j, j ∉ SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.stTopSet L → t j = 0) →
  (SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.stTopSet L).card ≤ 2 →
  |SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tval Ω L t t| ≤
    400 * (P : ℝ) * (((L : ℝ) + 1) * (SphereLib.Slepian.shellCount L : ℝ)) *
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L := by
  intro Ω P L t hΩ hP hcb ht hz hcard
  set W : ℕ → ℝ := (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      t j * SphereLib.Slepian.shellWeight L j l) with hWeq
  -- Step 0: the bilinear form is nonnegative on the diagonal.
  have hnonneg : 0 ≤ SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tval Ω L t t :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tval_self_nonneg Ω L t hΩ
  rw [abs_of_nonneg hnonneg]
  -- Step 1: expand tval into the standard degree-multiplier trace.
  have htv : SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tval Ω L t t =
      (SphereLib.Slepian.degreeMultiplier L W * SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L W * SphereLib.Slepian.regionGram Ω L).trace.re := by
    rw [SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.tval_eq_trace]
    rfl
  rw [htv]
  -- Step 2: the explicit CROSSMASS bound.
  have hcore := SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_core Ω (P:ℝ) L W hΩ hP hcb
  -- Step 3: 0 ≤ W l ≤ 1 for l ≤ L (shell partition of unity).
  have hW : ∀ l ≤ L, 0 ≤ W l ∧ W l ≤ 1 := by
    intro l hl
    have hsum : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        SphereLib.Slepian.shellWeight L j l) = 1 :=
      SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.shellsum_sum L l hl
    have hterm : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        0 ≤ t j * SphereLib.Slepian.shellWeight L j l ∧
          t j * SphereLib.Slepian.shellWeight L j l ≤ SphereLib.Slepian.shellWeight L j l := by
      intro j hj
      have hw := SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.shellsum_bounds L l j hl
      refine ⟨mul_nonneg (ht j).1 hw.1, ?_⟩
      have h1 : SphereLib.Slepian.shellWeight L j l * t j ≤ SphereLib.Slepian.shellWeight L j l * 1 :=
        mul_le_mul_of_nonneg_left (ht j).2 hw.1
      have h2 : SphereLib.Slepian.shellWeight L j l * t j ≤ SphereLib.Slepian.shellWeight L j l := by
        rw [mul_one] at h1
        exact h1
      rwa [mul_comm] at h2
    refine ⟨Finset.sum_nonneg (fun j hj => (hterm j hj).1), ?_⟩
    have h2 := Finset.sum_le_sum (fun j hj => (hterm j hj).2)
    rw [hsum] at h2
    exact h2
  -- Step 4: E0 bound.
  have hE0b : SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L W ≤ ((L:ℝ) + 1) ^ 2 / (4 * Real.pi) :=
    p466_E0_bound L W hW
  -- Step 5: top-shell facts and the E1 bound.
  have hsub : SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.stTopSet L ⊆
      Finset.range (SphereLib.Slepian.shellCount L) := by
    intro j hj
    exact (Finset.mem_filter.mp hj).1
  have hSdiff : ∀ j ∈ SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.stTopSet L,
      (∑ l ∈ Finset.range L, ((l:ℝ) + 1) *
        (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) ≤ 57600 := by
    intro j hj
    have hm := SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stTopSet_mem L j hj
    exact p466_shell_diff L j hm.2
  have hd : ∀ l < L, ((l:ℝ) + 1) * (W (l + 1) - W l) ^ 2
      ≤ 2 * ∑ j ∈ SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.stTopSet L, ((l:ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := by
    intro l hl
    exact p466_diff L t (SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.stTopSet L)
      hsub hcard ht hz l hl
  have hlast : ((L:ℝ) + 1) * (W L) ^ 2 ≤ 3 := by
    by_cases h0 : (0:ℕ) ∈ SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.stTopSet L
    · have hm := SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stTopSet_mem L 0 h0
      have h01 : (2:ℝ) ^ (0:ℕ) = 1 := by norm_num
      rw [h01] at hm
      have hX : ((L:ℝ) + 1) / 4 < 1 := lt_of_not_ge hm.2
      have hX4 : ((L:ℝ) + 1) < 4 := by
        have h := (div_lt_iff₀ (by norm_num : (0:ℝ) < 4)).mp hX
        norm_num at h
        exact h
      have hL : ((L:ℝ) + 1) ≤ 3 := by
        have h1 : (((L + 1 : ℕ) : ℝ) : ℝ) < 4 := by
          rw [Nat.cast_add, Nat.cast_one]
          exact hX4
        have h2 : (L:ℕ) + 1 < 4 := by exact_mod_cast h1
        exact_mod_cast (by omega : (L:ℕ) + 1 ≤ 3)
      have hW1 : (W L) ^ 2 ≤ 1 := by
        have hww := hW L le_rfl
        nlinarith
      have hmul := mul_le_mul hL hW1 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
      simpa using hmul
    · have ht0 : t 0 = 0 := hz 0 h0
      have hFL : W L = 0 := by
        show (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), t j * SphereLib.Slepian.shellWeight L j L) = 0
        apply Finset.sum_eq_zero
        intro j hj
        rcases Nat.eq_zero_or_pos j with (rfl | hjpos)
        · rw [ht0, zero_mul]
        · have hj1 : (1:ℕ) ≤ j := by omega
          rw [SphereLib.Internal.Crossing.ShellMomentMassBound.sm_shellw_L_zero L j hj1, mul_zero]
      rw [hFL]
      norm_num
  have hE1b : SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L W ≤ (250000:ℝ) / (4 * Real.pi) :=
    p466_E1_bound L W (SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.stTopSet L)
      hcard hd hSdiff hlast
  -- Step 6: combine E0 and E1 under the square root.
  have hE0n : 0 ≤ SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L W :=
    SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0_nonneg L W
  have hE1n : 0 ≤ SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L W :=
    SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1_nonneg L W
  have hposE : 0 ≤ ((L:ℝ) + 1) ^ 2 / (4 * Real.pi) := by positivity
  have hprod : SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L W *
      SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L W ≤
      (((L:ℝ) + 1) ^ 2 / (4 * Real.pi)) * ((250000:ℝ) / (4 * Real.pi)) :=
    mul_le_mul hE0b hE1b hE1n hposE
  have hident : (((L:ℝ) + 1) ^ 2 / (4 * Real.pi)) * ((250000:ℝ) / (4 * Real.pi))
      = (((L:ℝ) + 1) * 500 / (4 * Real.pi)) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hident] at hprod
  have hnn : 0 ≤ ((L:ℝ) + 1) * 500 / (4 * Real.pi) := by positivity
  have hsqrt : Real.sqrt (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L W *
      SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L W) ≤
      ((L:ℝ) + 1) * 500 / (4 * Real.pi) := by
    have h := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq hnn] at h
    exact h
  -- Step 7: the explicit constant sqrt 2 * 500 / (4 pi) <= 400.
  have hsq2 : Real.sqrt 2 ≤ (3:ℝ) / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hconstnum : Real.sqrt 2 * (500:ℝ) ≤ 400 * (4 * Real.pi) := by
    have h1 : Real.sqrt 2 * (500:ℝ) ≤ (3 / 2 : ℝ) * 500 := mul_le_mul_of_nonneg_right hsq2 (by norm_num)
    have h2 : (3 / 2 : ℝ) * 500 = 750 := by norm_num
    rw [h2] at h1
    have h3 : (750:ℝ) ≤ 1600 * (3:ℝ) := by norm_num
    have h4 : (1600:ℝ) * 3 ≤ 1600 * Real.pi := mul_le_mul_of_nonneg_left (le_of_lt hpi) (by norm_num)
    have h5 : (400 * (4 * Real.pi) : ℝ) = 1600 * Real.pi := by ring
    rw [h5]
    linarith
  have hconst0 : Real.sqrt 2 * (500:ℝ) / (4 * Real.pi) ≤ 400 :=
    (div_le_iff₀ (by positivity : (0:ℝ) < 4 * Real.pi)).mpr hconstnum
  -- Step 8: close with 1 <= shellCount L and 1 <= stB L.
  have hsc1 : (1:ℕ) ≤ SphereLib.Slepian.shellCount L := by
    rw [SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_val L]
    omega
  have hsc : (1:ℝ) ≤ (SphereLib.Slepian.shellCount L : ℝ) := by exact_mod_cast hsc1
  have hB : (1:ℝ) ≤ (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ) := by
    exact_mod_cast (SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.stB_ge_one L)
  have hstepA : Real.sqrt 2 * (P:ℝ) *
      Real.sqrt (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L W *
        SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L W) ≤
      Real.sqrt 2 * (P:ℝ) * (((L:ℝ) + 1) * 500 / (4 * Real.pi)) :=
    mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (Real.sqrt_nonneg 2) hP)
  have heqA : Real.sqrt 2 * (P:ℝ) * (((L:ℝ) + 1) * 500 / (4 * Real.pi))
      = (P:ℝ) * ((L:ℝ) + 1) * (Real.sqrt 2 * (500:ℝ) / (4 * Real.pi)) := by ring
  have hstepB : (P:ℝ) * ((L:ℝ) + 1) * (Real.sqrt 2 * (500:ℝ) / (4 * Real.pi))
      ≤ (P:ℝ) * ((L:ℝ) + 1) * 400 :=
    mul_le_mul_of_nonneg_left hconst0 (mul_nonneg hP (by positivity))
  have hscB : (1:ℝ) ≤ (SphereLib.Slepian.shellCount L : ℝ) *
      ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hsc hB
  have hstepC : (P:ℝ) * ((L:ℝ) + 1) * 400 ≤
      400 * (P:ℝ) * (((L:ℝ) + 1) * (SphereLib.Slepian.shellCount L : ℝ)) *
        ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)) := by
    have h1 : (400:ℝ) ≤ 400 *
        ((SphereLib.Slepian.shellCount L : ℝ) * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ))) := by
      have h1a := mul_le_mul_of_nonneg_left hscB (by norm_num : (0:ℝ) ≤ 400)
      rw [mul_one] at h1a
      exact h1a
    have h2 : (P:ℝ) * ((L:ℝ) + 1) * 400 ≤
        (P:ℝ) * ((L:ℝ) + 1) *
          (400 * ((SphereLib.Slepian.shellCount L : ℝ) * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)))) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hP (by positivity))
    have h3 : (P:ℝ) * ((L:ℝ) + 1) *
        (400 * ((SphereLib.Slepian.shellCount L : ℝ) * ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)))) =
        400 * (P:ℝ) * (((L:ℝ) + 1) * (SphereLib.Slepian.shellCount L : ℝ)) *
          ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)) := by ring
    rw [h3] at h2
    exact h2
  have hfinal : Real.sqrt 2 * (P:ℝ) *
      Real.sqrt (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L W *
        SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L W) ≤
      400 * (P:ℝ) * (((L:ℝ) + 1) * (SphereLib.Slepian.shellCount L : ℝ)) *
        ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)) := by
    calc Real.sqrt 2 * (P:ℝ) *
        Real.sqrt (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L W *
          SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L W)
        ≤ Real.sqrt 2 * (P:ℝ) * (((L:ℝ) + 1) * 500 / (4 * Real.pi)) := hstepA
      _ = (P:ℝ) * ((L:ℝ) + 1) * (Real.sqrt 2 * (500:ℝ) / (4 * Real.pi)) := heqA
      _ ≤ (P:ℝ) * ((L:ℝ) + 1) * 400 := hstepB
      _ ≤ 400 * (P:ℝ) * (((L:ℝ) + 1) * (SphereLib.Slepian.shellCount L : ℝ)) *
          ((SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stB L : ℝ)) := hstepC
  exact le_trans hcore hfinal


end SphereLib.Internal.Region.TopShellTraceBound
