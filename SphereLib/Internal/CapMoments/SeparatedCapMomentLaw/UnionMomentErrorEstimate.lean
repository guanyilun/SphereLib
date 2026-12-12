import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound
open Matrix
open SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs

/-! leaf CAPSLAW3_cs_step of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.UnionMomentErrorEstimate

theorem fl_squeeze (u b : ℕ → ℝ) (hb : ∀ L, |u L| ≤ b L)
    (h : Filter.Tendsto b Filter.atTop (nhds 0)) : Filter.Tendsto u Filter.atTop (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun L => norm_nonneg _) ?_)
  intro L
  show ‖u L‖ ≤ b L
  rw [Real.norm_eq_abs]
  exact hb L

theorem fl_inv_log_le (L : ℕ) (hL : 2 ≤ L) :
    (1:ℝ) / Real.log L ≤ (1 / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log L)⁻¹) := by
  have hlog2 : (0:ℝ) < Real.log 2 :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.log_two_pos
  have h2L : Real.log 2 ≤ Real.log (L : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hL)
  have hLlog : (0:ℝ) < Real.log (L : ℝ) := lt_of_lt_of_le hlog2 h2L
  have hs : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (L : ℝ)) := Real.sqrt_le_sqrt h2L
  have hss : Real.sqrt (Real.log (L : ℝ)) * Real.sqrt (Real.log (L : ℝ)) = Real.log (L : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hLlog)
  have hsq : Real.sqrt ((Real.log L)⁻¹) = 1 / Real.sqrt (Real.log (L : ℝ)) := by
    rw [Real.sqrt_inv, inv_eq_one_div]
  have hstep : (1:ℝ) / Real.sqrt (Real.log L) ≤ 1 / Real.sqrt (Real.log 2) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hlog2) hs
  have h1 : (1:ℝ) / Real.log L = (1 / Real.sqrt (Real.log L)) * (1 / Real.sqrt (Real.log L)) := by
    rw [one_div_mul_one_div, hss]
  rw [hsq, h1]
  exact mul_le_mul_of_nonneg_right hstep (by positivity)

theorem fl_sqrt_prod (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (L : ℕ) (hL : 2 ≤ L) :
    Real.sqrt (K * (L : ℝ)) * Real.sqrt (C * ((L : ℝ) * Real.log L)) =
      Real.sqrt (K * C) * (L : ℝ) * Real.sqrt (Real.log L) := by
  have hL0 : (0:ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 0 ≤ L)
  have hnn : 0 ≤ K * (L : ℝ) := mul_nonneg hK hL0
  calc Real.sqrt (K * (L:ℝ)) * Real.sqrt (C * ((L:ℝ) * Real.log L))
        = Real.sqrt ((K * (L:ℝ)) * (C * ((L:ℝ) * Real.log L))) := (Real.sqrt_mul hnn _).symm
    _ = Real.sqrt (K * C * ((L:ℝ) ^ 2 * Real.log L)) := by congr 1; ring
    _ = Real.sqrt (K * C) * Real.sqrt ((L:ℝ) ^ 2 * Real.log L) :=
          Real.sqrt_mul (mul_nonneg hK hC) _
    _ = Real.sqrt (K * C) * (Real.sqrt ((L:ℝ) ^ 2) * Real.sqrt (Real.log L)) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
    _ = Real.sqrt (K * C) * ((L:ℝ) * Real.sqrt (Real.log L)) := by rw [Real.sqrt_sq hL0]
    _ = Real.sqrt (K * C) * (L:ℝ) * Real.sqrt (Real.log L) := by ring

theorem main (n : ℕ) (X Y Z a b t : ℕ → ℝ) (c C : ℝ)
    (hbound : ∀ L : ℕ, 2 ≤ L → |X L - Y L - Z L| ≤ 4 ^ n * (t L + Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L))))
    (ht : ∀ L : ℕ, 2 ≤ L → 0 ≤ t L ∧ t L ≤ c * L)
    (hab : ∀ L : ℕ, 2 ≤ L → a L ≤ C * (L * Real.log L) ∧ b L ≤ C * (L * Real.log L)) :
    Filter.Tendsto (fun L : ℕ => (X L - Y L - Z L) / (L * Real.log L)) Filter.atTop (nhds 0) := by
  set K := max c 0
  set K' := max C 0
  have hK : 0 ≤ K := le_max_right c 0
  have hK' : 0 ≤ K' := le_max_right C 0
  have hden : ∀ L : ℕ, 2 ≤ L → (0:ℝ) < (L : ℝ) * Real.log (L : ℝ) :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.logL_pos
  have hkey : ∀ L : ℕ, 2 ≤ L →
      |X L - Y L - Z L| ≤ 4 ^ n * (K * (L:ℝ) + 2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L)) := by
    intro L hL
    have ht' := ht L hL
    have hab' := hab L hL
    have hL0 : (0:ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 0 ≤ L)
    have hLlog : (0:ℝ) ≤ Real.log (L : ℝ) :=
      le_of_lt (lt_of_lt_of_le SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.log_two_pos
        (Real.log_le_log (by norm_num) (by exact_mod_cast hL)))
    have hct : t L ≤ K * L := le_trans ht'.2 (mul_le_mul_of_nonneg_right (le_max_left c 0) hL0)
    have ha : a L ≤ K' * ((L:ℝ) * Real.log L) :=
      le_trans hab'.1 (mul_le_mul_of_nonneg_right (le_max_left C 0) (le_of_lt (hden L hL)))
    have hb : b L ≤ K' * ((L:ℝ) * Real.log L) :=
      le_trans hab'.2 (mul_le_mul_of_nonneg_right (le_max_left C 0) (le_of_lt (hden L hL)))
    have hst : Real.sqrt (t L) ≤ Real.sqrt (K * (L:ℝ)) := Real.sqrt_le_sqrt hct
    have hsa : Real.sqrt (a L) ≤ Real.sqrt (K' * ((L:ℝ) * Real.log L)) := Real.sqrt_le_sqrt ha
    have hsb : Real.sqrt (b L) ≤ Real.sqrt (K' * ((L:ℝ) * Real.log L)) := Real.sqrt_le_sqrt hb
    have hsum : Real.sqrt (a L) + Real.sqrt (b L) ≤ 2 * Real.sqrt (K' * ((L:ℝ) * Real.log L)) := by
      linarith
    have hprod : Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L)) ≤
        2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L) := by
      have hnn : 0 ≤ Real.sqrt (t L) := Real.sqrt_nonneg _
      have p1 : Real.sqrt (t L) * Real.sqrt (a L) ≤
          Real.sqrt (K * (L:ℝ)) * Real.sqrt (K' * ((L:ℝ) * Real.log L)) :=
        mul_le_mul hst hsa (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have p2 : Real.sqrt (t L) * Real.sqrt (b L) ≤
          Real.sqrt (K * (L:ℝ)) * Real.sqrt (K' * ((L:ℝ) * Real.log L)) :=
        mul_le_mul hst hsb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h1 : Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L)) ≤
          Real.sqrt (K * (L:ℝ)) * (2 * Real.sqrt (K' * ((L:ℝ) * Real.log L))) := by
        rw [mul_add]
        nlinarith [p1, p2]
      calc Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L))
            ≤ Real.sqrt (K * (L:ℝ)) * (2 * Real.sqrt (K' * ((L:ℝ) * Real.log L))) := h1
        _ = 2 * (Real.sqrt (K * (L:ℝ)) * Real.sqrt (K' * ((L:ℝ) * Real.log L))) := by ring
        _ = 2 * (Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L)) := by
              rw [fl_sqrt_prod K K' hK hK' L hL]
        _ = 2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L) := by ring
    have hfin : t L + Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L)) ≤
        K * (L:ℝ) + 2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L) := by
      linarith
    exact le_trans (hbound L hL)
      (mul_le_mul_of_nonneg_left hfin (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n))
  refine fl_squeeze (fun L => (X L - Y L - Z L) / (L * Real.log L))
    (fun L => (4:ℝ) ^ n * (K / Real.sqrt (Real.log 2) + 2 * Real.sqrt (K * K')) *
      Real.sqrt ((Real.log (L:ℝ))⁻¹)) ?_ ?_
  · intro L
    by_cases hL : 2 ≤ L
    · have hLlog : (0:ℝ) < Real.log (L : ℝ) :=
        lt_of_lt_of_le SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.log_two_pos
          (Real.log_le_log (by norm_num) (by exact_mod_cast hL))
      have hdenL := hden L hL
      have habs : |(X L - Y L - Z L) / ((L:ℝ) * Real.log L)| =
          |X L - Y L - Z L| / ((L:ℝ) * Real.log L) := by
        rw [abs_div, abs_of_pos hdenL]
      have hnum := hkey L hL
      have h3 : ((4:ℝ) ^ n * (K / Real.log L + 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L))) *
          ((L:ℝ) * Real.log L) =
          4 ^ n * (K * (L:ℝ) + 2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L)) := by
        have hA : (K / Real.log L) * ((L:ℝ) * Real.log L) = K * (L:ℝ) := by
          rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hLlog.ne']
        have hB : (2 * Real.sqrt (K * K') / Real.sqrt (Real.log L)) * ((L:ℝ) * Real.log L) =
            2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L) := by
          rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, Real.div_sqrt]
          try ring
        rw [mul_assoc, add_mul, hA, hB]
        try ring
      have hdiv : |X L - Y L - Z L| / ((L:ℝ) * Real.log L) ≤
          (4:ℝ) ^ n * (K / Real.log L + 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L)) := by
        rw [div_le_iff₀ hdenL, h3]
        exact hnum
      have hk : K / Real.log L ≤ (K / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log (L:ℝ))⁻¹) := by
        have h1 : (1:ℝ) / Real.log L ≤
            (1 / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log L)⁻¹) := fl_inv_log_le L hL
        calc K / Real.log L = K * (1 / Real.log L) := by ring
          _ ≤ K * ((1 / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log L)⁻¹)) :=
                mul_le_mul_of_nonneg_left h1 hK
          _ = (K / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log L)⁻¹) := by
                rw [← mul_assoc, mul_one_div]
      have hsq : 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L) =
          2 * Real.sqrt (K * K') * Real.sqrt ((Real.log (L:ℝ))⁻¹) := by
        rw [Real.sqrt_inv, inv_eq_one_div, mul_one_div]
      have hre : (K / Real.log L + 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L)) ≤
          (K / Real.sqrt (Real.log 2) + 2 * Real.sqrt (K * K')) * Real.sqrt ((Real.log (L:ℝ))⁻¹) := by
        rw [add_mul, ← hsq]
        exact add_le_add hk (le_of_eq rfl)
      have hfin2 : (4:ℝ) ^ n * (K / Real.log L + 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L)) ≤
          4 ^ n * (K / Real.sqrt (Real.log 2) + 2 * Real.sqrt (K * K')) * Real.sqrt ((Real.log (L:ℝ))⁻¹) := by
        have h5 := mul_le_mul_of_nonneg_left hre (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n)
        simpa [mul_assoc] using h5
      rw [habs]
      exact le_trans hdiv hfin2
    · have hsmall : L = 0 ∨ L = 1 := by omega
      rcases hsmall with h0 | h1
      · subst h0
        simp [Real.log_zero]
      · subst h1
        simp [Real.log_one]
  · have hcont : Filter.Tendsto Real.sqrt (nhds (0:ℝ)) (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt).tendsto 0
    rw [Real.sqrt_zero] at hcont
    have h1 : Filter.Tendsto (fun L : ℕ => (Real.log (L:ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((Real.tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop))
    have h2 : Filter.Tendsto (fun L : ℕ => Real.sqrt ((Real.log (L:ℝ))⁻¹)) Filter.atTop (nhds 0) :=
      hcont.comp h1
    have h3 := h2.const_mul ((4:ℝ) ^ n * (K / Real.sqrt (Real.log 2) + 2 * Real.sqrt (K * K')))
    simpa using h3


end SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.UnionMomentErrorEstimate
