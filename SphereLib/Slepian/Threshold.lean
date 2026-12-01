import Mathlib

/-!
# The plunge threshold in optical units

For `0 < ε < 1/2`, the threshold `t = 2 sqrt(ε(1-ε))` on the singular values of the one-cut operator corresponds to
the logarithm in the plunge law: `2 arcosh (1/t) = log ((1-ε)/ε)`.

Proof by MiMo (agent job sphlean_cal, item L3, 2026-11-30), checked by `lean_judge.py`.
-/

namespace SphereLib.Slepian

-- Strategy: put z = Real.sqrt ((1 - eps) / eps), s = Real.sqrt (eps * (1 - eps)).
-- Facts: eps * z = s (l3_h1), s * z = 1 - eps (l3_h2), hence z + z⁻¹ = s⁻¹ (l3_h3).
-- So cosh (log z) = (z + z⁻¹) / 2 = 1 / (2 * s) (l3_hc), and arcosh (1 / (2 * s)) = log z
-- by Real.arcosh_cosh (as log z is nonnegative). Then 2 * log z = log (z ^ 2) = log ((1 - eps) / eps).

private lemma l3_h1 {ε : ℝ} (h0 : 0 < ε) :
    ε * Real.sqrt ((1 - ε) / ε) = Real.sqrt (ε * (1 - ε)) := by
  have e1 : 0 ≤ ε := le_of_lt h0
  have hne : ε ≠ 0 := h0.ne'
  have step : ε ^ 2 * ((1 - ε) / ε) = ε * (1 - ε) := by
    field_simp [hne]
  calc ε * Real.sqrt ((1 - ε) / ε) = Real.sqrt (ε ^ 2) * Real.sqrt ((1 - ε) / ε) := by
        rw [Real.sqrt_sq e1]
    _ = Real.sqrt (ε ^ 2 * ((1 - ε) / ε)) := (Real.sqrt_mul (sq_nonneg ε) ((1 - ε) / ε)).symm
    _ = Real.sqrt (ε * (1 - ε)) := by rw [step]

private lemma l3_h2 {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    Real.sqrt (ε * (1 - ε)) * Real.sqrt ((1 - ε) / ε) = 1 - ε := by
  have e2 : 0 ≤ 1 - ε := by linarith
  have hne : ε ≠ 0 := h0.ne'
  have step : (ε * (1 - ε)) * ((1 - ε) / ε) = (1 - ε) ^ 2 := by
    field_simp [hne]
  calc Real.sqrt (ε * (1 - ε)) * Real.sqrt ((1 - ε) / ε)
      = Real.sqrt (ε * (1 - ε) * ((1 - ε) / ε)) :=
        (Real.sqrt_mul (mul_nonneg (le_of_lt h0) e2) ((1 - ε) / ε)).symm
    _ = Real.sqrt ((1 - ε) ^ 2) := by rw [step]
    _ = 1 - ε := Real.sqrt_sq e2

private lemma l3_h3 {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    Real.sqrt ((1 - ε) / ε) + (Real.sqrt ((1 - ε) / ε))⁻¹
      = (Real.sqrt (ε * (1 - ε)))⁻¹ := by
  have hz : 0 < Real.sqrt ((1 - ε) / ε) := Real.sqrt_pos.mpr (div_pos (by linarith) h0)
  have hzne : Real.sqrt ((1 - ε) / ε) ≠ 0 := hz.ne'
  have ha : ε * Real.sqrt ((1 - ε) / ε) = Real.sqrt (ε * (1 - ε)) := l3_h1 h0
  have hb : Real.sqrt (ε * (1 - ε)) * Real.sqrt ((1 - ε) / ε) = 1 - ε := l3_h2 h0 h1
  have h4 : (Real.sqrt ((1 - ε) / ε))⁻¹ * Real.sqrt (ε * (1 - ε)) = ε := by
    rw [← ha, mul_left_comm, inv_mul_cancel₀ hzne, mul_one]
  have key :
      (Real.sqrt ((1 - ε) / ε) + (Real.sqrt ((1 - ε) / ε))⁻¹)
        * Real.sqrt (ε * (1 - ε)) = 1 := by
    rw [add_mul, mul_comm (Real.sqrt ((1 - ε) / ε)) (Real.sqrt (ε * (1 - ε))), hb, h4]
    ring
  exact eq_inv_of_mul_eq_one_left key

private lemma l3_hc {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    Real.cosh (Real.log (Real.sqrt ((1 - ε) / ε)))
      = 1 / (2 * Real.sqrt (ε * (1 - ε))) := by
  have hz : 0 < Real.sqrt ((1 - ε) / ε) := Real.sqrt_pos.mpr (div_pos (by linarith) h0)
  have h3 : Real.sqrt ((1 - ε) / ε) + (Real.sqrt ((1 - ε) / ε))⁻¹
      = (Real.sqrt (ε * (1 - ε)))⁻¹ := l3_h3 h0 h1
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hz, h3, div_eq_mul_inv, one_div, mul_inv]
  exact mul_comm _ _

theorem two_arcosh_threshold : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    2 * Real.arcosh (1 / (2 * Real.sqrt (ε * (1 - ε)))) = Real.log ((1 - ε) / ε) := by
  intro ε h0 h1
  have e2 : 0 ≤ 1 - ε := by linarith
  have hc : Real.cosh (Real.log (Real.sqrt ((1 - ε) / ε)))
      = 1 / (2 * Real.sqrt (ε * (1 - ε))) := l3_hc h0 h1
  have hl : 0 ≤ Real.log (Real.sqrt ((1 - ε) / ε)) := by
    apply Real.log_nonneg
    have h : (1 : ℝ) ≤ (1 - ε) / ε := by
      rw [one_le_div₀ h0]
      linarith
    have h' : Real.sqrt 1 ≤ Real.sqrt ((1 - ε) / ε) := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_one] at h'
  rw [← hc, Real.arcosh_cosh hl, Real.log_sqrt (div_nonneg e2 (le_of_lt h0))]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  exact mul_div_cancel₀ _ h2

end SphereLib.Slepian
