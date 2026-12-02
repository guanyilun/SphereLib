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
import SphereLib.Analysis.Internal.MomentsToCount.PolynomialTests.Proof
import SphereLib.Analysis.Internal.MomentsToCount.Squeeze.Proof

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! The proof of `MomentsToCount`. -/

namespace SphereLib.Analysis.Internal.MomentsToCount.Proof

noncomputable def mcountUp (a γ t : ℝ) : ℝ := min 1 (max 0 ((t - a) / γ))

noncomputable def mcountDown (a γ t : ℝ) : ℝ := min 1 (max 0 ((a - t) / γ))

noncomputable def mcountLower (ε γ : ℝ) : ℝ → ℝ :=
  fun t => mcountUp ε γ t * mcountDown (1 - ε) γ t * (t * (1 - t))⁻¹

noncomputable def mcountUpper (ε γ : ℝ) : ℝ → ℝ :=
  fun t => mcountUp (ε - γ) γ t * mcountDown (1 - ε + γ) γ t * (t * (1 - t))⁻¹

theorem mcount_up_cont (a γ : ℝ) : Continuous (mcountUp a γ) := by
  change Continuous (fun t => min 1 (max 0 ((t - a) / γ)))
  exact continuous_const.min
    (continuous_const.max ((continuous_id.sub continuous_const).div_const γ))

theorem mcount_down_cont (a γ : ℝ) : Continuous (mcountDown a γ) := by
  change Continuous (fun t => min 1 (max 0 ((a - t) / γ)))
  exact continuous_const.min
    (continuous_const.max ((continuous_const.sub continuous_id).div_const γ))

theorem mcount_ramp_up_eq_zero {a γ t : ℝ} (hγ : 0 < γ) (ht : t ≤ a) :
    mcountUp a γ t = 0 := by
  have : (t - a) / γ ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
  simp [mcountUp, this]

theorem mcount_ramp_up_eq_one {a γ t : ℝ} (hγ : 0 < γ) (ht : a + γ ≤ t) :
    mcountUp a γ t = 1 := by
  have : 1 ≤ (t - a) / γ := by
    rw [le_div_iff₀ hγ]
    nlinarith
  simp [mcountUp, this]

theorem mcount_ramp_down_eq_zero {a γ t : ℝ} (hγ : 0 < γ) (ht : a ≤ t) :
    mcountDown a γ t = 0 := by
  have : (a - t) / γ ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
  simp [mcountDown, this]

theorem mcount_ramp_down_eq_one {a γ t : ℝ} (hγ : 0 < γ) (ht : t ≤ a - γ) :
    mcountDown a γ t = 1 := by
  have : 1 ≤ (a - t) / γ := by
    rw [le_div_iff₀ hγ]
    nlinarith
  simp [mcountDown, this]

theorem mcount_ramp_nonneg (a γ t : ℝ) : 0 ≤ mcountUp a γ t ∧ 0 ≤ mcountDown a γ t := by
  constructor <;> dsimp [mcountUp, mcountDown] <;> positivity

theorem mcount_ramp_le_one (a γ t : ℝ) :
    mcountUp a γ t ≤ 1 ∧ mcountDown a γ t ≤ 1 := by
  constructor <;> dsimp [mcountUp, mcountDown] <;> exact min_le_left _ _

theorem mcount_cont_aux {a b γ : ℝ} (ha : 0 < a) (hb : b < 1) (hγ : 0 < γ) :
    Continuous (fun t : ℝ => mcountUp a γ t * mcountDown b γ t * (t * (1 - t))⁻¹) := by
  have hup : Continuous (mcountUp a γ) := mcount_up_cont a γ
  have hdown : Continuous (mcountDown b γ) := mcount_down_cont b γ
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx0 : x = 0
  · subst hx0
    have hev : (fun t : ℝ => mcountUp a γ t * mcountDown b γ t * (t * (1 - t))⁻¹)
        =ᶠ[nhds (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds ha] with t ht
      have : mcountUp a γ t = 0 := mcount_ramp_up_eq_zero hγ (le_of_lt ht)
      simp [this]
    exact continuousAt_const.congr_of_eventuallyEq hev
  · by_cases hx1 : x = 1
    · subst hx1
      have hev : (fun t : ℝ => mcountUp a γ t * mcountDown b γ t * (t * (1 - t))⁻¹)
          =ᶠ[nhds (1 : ℝ)] (fun _ => 0) := by
        filter_upwards [Ioi_mem_nhds hb] with t ht
        have : mcountDown b γ t = 0 := mcount_ramp_down_eq_zero hγ (le_of_lt ht)
        simp [this]
      exact continuousAt_const.congr_of_eventuallyEq hev
    · have hne : x * (1 - x) ≠ 0 := by
        have hx0' : x ≠ 0 := hx0
        have hx1' : 1 - x ≠ 0 := by
          intro he
          apply hx1
          linarith
        exact mul_ne_zero hx0' hx1'
      have hw : ContinuousAt (fun t : ℝ => (t * (1 - t))⁻¹) x :=
        ContinuousAt.inv₀ (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hne
      exact (hup.continuousAt.mul hdown.continuousAt).mul hw

theorem mcount_log_int (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    (∫ t in (ε : ℝ)..(1 - ε), (t * (1 - t))⁻¹) = 2 * Real.log ((1 - ε) / ε) := by
  have hsub : ε ≤ 1 - ε := by linarith
  have hne : ∀ x ∈ Set.uIcc ε (1 - ε), x ≠ 0 ∧ 1 - x ≠ 0 := by
    intro x hx
    have hxlo : ε ≤ x := by
      have := Set.mem_uIcc.mp hx
      rcases this with h | h <;> linarith
    have hxhi : x ≤ 1 - ε := by
      have := Set.mem_uIcc.mp hx
      rcases this with h | h <;> linarith
    constructor <;> linarith
  have hderiv : ∀ x ∈ Set.uIcc ε (1 - ε),
      HasDerivAt (fun t : ℝ => Real.log t - Real.log (1 - t)) ((x * (1 - x))⁻¹) x := by
    intro x hx
    have hxne := hne x hx
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne.1
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1 : ℝ) / (1 - x)) x :=
      HasDerivAt.log (HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' x)) hxne.2
    have h3 : HasDerivAt (fun t : ℝ => Real.log t - Real.log (1 - t))
        (x⁻¹ - (-1 / (1 - x))) x := HasDerivAt.sub h1 h2
    convert h3 using 1
    have hx1 : x ≠ 0 := hxne.1
    have hx2 : 1 - x ≠ 0 := hxne.2
    field_simp [hx1, hx2]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (t * (1 - t))⁻¹)
      MeasureTheory.volume ε (1 - ε) := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.inv₀ ?_ ?_
    · exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    · intro x hx
      exact mul_ne_zero (hne x hx).1 (hne x hx).2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hval :
      (fun t : ℝ => Real.log t - Real.log (1 - t)) (1 - ε) -
        (fun t : ℝ => Real.log t - Real.log (1 - t)) ε
        = 2 * Real.log ((1 - ε) / ε) := by
    simp only [sub_sub_cancel]
    have h1 : 0 < 1 - ε := by linarith
    have h2 : 0 < ε := hε
    rw [Real.log_div (by linarith) (by linarith)]
    ring
  rw [hval] at hftc
  exact hftc

theorem mcount_w_le (ε t : ℝ) (hε : 0 < ε) (h1 : ε / 2 ≤ t) (h2 : t ≤ 1 - ε / 2) :
    (t * (1 - t))⁻¹ ≤ 4 / ε ^ 2 := by
  have ht1 : 0 ≤ 1 - t := by linarith
  have hp1 : ε / 2 * (1 - t) ≤ t * (1 - t) :=
    mul_le_mul_of_nonneg_right (by linarith : (ε / 2 : ℝ) ≤ t) ht1
  have hp2 : ε / 2 * (ε / 2) ≤ ε / 2 * (1 - t) :=
    mul_le_mul_of_nonneg_left (by linarith : (ε / 2 : ℝ) ≤ 1 - t) (by linarith : 0 ≤ ε / 2)
  have hprod : ε / 2 * (ε / 2) ≤ t * (1 - t) := le_trans hp2 hp1
  have hpos : 0 < ε / 2 * (ε / 2) := by positivity
  have hpos2 : 0 < t * (1 - t) := lt_of_lt_of_le hpos hprod
  have h1b : 1 / (t * (1 - t)) ≤ 1 / (ε / 2 * (ε / 2)) :=
    one_div_le_one_div_of_le hpos hprod
  have h2b : 1 / (ε / 2 * (ε / 2)) = 4 / ε ^ 2 := by
    field_simp
    ring
  rw [inv_eq_one_div, ← h2b]
  exact h1b

theorem mcount_w_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (t * (1 - t))⁻¹ :=
  inv_nonneg.mpr (mul_nonneg ht.1 (by linarith [ht.2]))

theorem mcount_w_ne {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hne : t ≠ 0) (hne' : t ≠ 1) :
    t * (1 - t) ≠ 0 := by
  have h1 : 1 - t ≠ 0 := by
    intro he
    apply hne'
    linarith
  exact mul_ne_zero hne h1

theorem mcount_prod_eq_one {t : ℝ} (h : t * (1 - t) ≠ 0) :
    t * (1 - t) * ((1:ℝ) * 1 * (t * (1 - t))⁻¹) = 1 := by
  rw [one_mul, one_mul]
  exact mul_inv_cancel₀ h

theorem mcount_prod_le_one {u v t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    t * (1 - t) * (u * v * (t * (1 - t))⁻¹) ≤ 1 := by
  by_cases h : t * (1 - t) = 0
  · rw [h]
    simp
  · have key : t * (1 - t) * (t * (1 - t))⁻¹ = 1 := mul_inv_cancel₀ h
    have heq : t * (1 - t) * (u * v * (t * (1 - t))⁻¹) = u * v := by
      rw [show t * (1 - t) * (u * v * (t * (1 - t))⁻¹)
          = u * v * (t * (1 - t) * (t * (1 - t))⁻¹) by ring, key]
      ring
    rw [heq]
    have h2 : u * v ≤ 1 * 1 := mul_le_mul hu' hv' hv (by norm_num)
    simpa using h2

theorem mcount_prod_eq_zero_left {u v t : ℝ} (hu : u = 0) :
    t * (1 - t) * (u * v * (t * (1 - t))⁻¹) = 0 := by
  simp [hu]

theorem mcount_prod_eq_zero_right {u v t : ℝ} (hv : v = 0) :
    t * (1 - t) * (u * v * (t * (1 - t))⁻¹) = 0 := by
  simp [hv]

theorem mcount_prod_nonneg {u v t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ t * (1 - t) * (u * v * (t * (1 - t))⁻¹) := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h2 : 0 ≤ (t * (1 - t))⁻¹ := inv_nonneg.mpr h1
  exact mul_nonneg h1 (mul_nonneg (mul_nonneg hu hv) h2)

theorem mcount_sandwich (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * (1 - t) * mcountLower ε γ t ≤ (if ε < t ∧ t < 1 - ε then (1 : ℝ) else 0) ∧
      (if ε < t ∧ t < 1 - ε then (1 : ℝ) else 0) ≤ t * (1 - t) * mcountUpper ε γ t := by
  have hz : (t * (1 - t) = 0) ↔ (t = 0 ∨ t = 1) := by
    constructor
    · intro h
      rcases eq_or_ne t 0 with h0 | h0
      · exact Or.inl h0
      · rcases eq_or_ne t 1 with h1 | h1
        · exact Or.inr h1
        · exact (mcount_w_ne ht h0 h1 h).elim
    · intro h
      rcases h with h | h <;> simp [h]
  constructor
  · by_cases hc : ε < t ∧ t < 1 - ε
    · rw [if_pos hc]
      change t * (1 - t) * (mcountUp ε γ t * mcountDown (1 - ε) γ t * (t * (1 - t))⁻¹) ≤ (1:ℝ)
      exact mcount_prod_le_one ht (mcount_ramp_nonneg _ _ _).1 (mcount_ramp_le_one _ _ _).1
        (mcount_ramp_nonneg _ _ _).2 (mcount_ramp_le_one _ _ _).2
    · rw [if_neg hc]
      have hn : ¬ (ε < t ∧ t < 1 - ε) := hc
      rw [not_and_or] at hn
      rcases hn with h | h
      · have hup : mcountUp ε γ t = 0 := mcount_ramp_up_eq_zero hγ (by linarith)
        exact le_of_eq (mcount_prod_eq_zero_left hup)
      · have hdown : mcountDown (1 - ε) γ t = 0 := mcount_ramp_down_eq_zero hγ (by linarith)
        exact le_of_eq (mcount_prod_eq_zero_right hdown)
  · by_cases hc : ε < t ∧ t < 1 - ε
    · rw [if_pos hc]
      have hne : t * (1 - t) ≠ 0 := by
        intro hh
        rcases hz.mp hh with h | h
        · linarith
        · linarith
      have hup : mcountUp (ε - γ) γ t = 1 := mcount_ramp_up_eq_one hγ (by linarith [hc.1])
      have hdown : mcountDown (1 - ε + γ) γ t = 1 :=
        mcount_ramp_down_eq_one hγ (by linarith [hc.2])
      have h := mcount_prod_eq_one hne
      change (1:ℝ) ≤ t * (1 - t) * (mcountUp (ε - γ) γ t * mcountDown (1 - ε + γ) γ t *
        (t * (1 - t))⁻¹)
      rw [hup, hdown]
      exact le_of_eq h.symm
    · rw [if_neg hc]
      exact mcount_prod_nonneg ht (mcount_ramp_nonneg _ _ _).1 (mcount_ramp_nonneg _ _ _).2

theorem mcount_w_integrable (a b : ℝ) (hab : a ≤ b) (ha : 0 < a) (hb : b < 1) :
    IntervalIntegrable (fun t : ℝ => (t * (1 - t))⁻¹) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  have hsub : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have h := Set.mem_uIcc.mp hx
    rcases h with h | h <;> constructor <;> linarith
  refine ContinuousOn.inv₀ ?_ ?_
  · exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mono hsub
  · intro x hx
    have hmem : x ∈ Set.Icc a b := by
      have h := Set.mem_uIcc.mp hx
      rcases h with h | h <;> constructor <;> linarith
    have hx0 : x ≠ 0 := by linarith [hmem.1]
    have hx1 : x ≠ 1 := by linarith [hmem.2]
    exact mcount_w_ne (hsub hx) hx0 hx1

theorem mcount_w_bound_int (ε a b : ℝ) (hε : 0 < ε) (hab : a ≤ b) (ha : 0 < a) (hb : b < 1)
    (ha' : ε / 2 ≤ a) (hb' : b ≤ 1 - ε / 2) :
    ∫ t in (a : ℝ)..b, (t * (1 - t))⁻¹ ≤ (b - a) * (4 / ε ^ 2) := by
  have h1 : ∫ t in (a : ℝ)..b, (t * (1 - t))⁻¹ ≤ ∫ t in (a : ℝ)..b, (4 / ε ^ 2) := by
    apply intervalIntegral.integral_mono_on hab (mcount_w_integrable a b hab ha hb)
      (continuous_const.intervalIntegrable a b)
    intro t ht
    have ht1 : ε / 2 ≤ t := by linarith [ht.1]
    have ht2 : t ≤ 1 - ε / 2 := by linarith [ht.2]
    exact mcount_w_le ε t hε ht1 ht2
  have h2 : ∫ t in (a : ℝ)..b, (4 / ε ^ 2) = (b - a) * (4 / ε ^ 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  linarith

theorem mcount_int_eq_zero {f : ℝ → ℝ} (a b : ℝ) (h : ∀ t ∈ Set.uIcc a b, f t = 0) :
    ∫ t in (a : ℝ)..b, f t = 0 := by
  have heq : Set.EqOn f (fun _ => (0 : ℝ)) (Set.uIcc a b) := fun t ht => h t ht
  have h1 : (∫ t in (a : ℝ)..b, f t) = (∫ t in (a : ℝ)..b, (fun _ => (0 : ℝ)) t) :=
    intervalIntegral.integral_congr heq
  rw [h1]
  exact intervalIntegral.integral_zero

theorem mcount_lower_nonneg {ε γ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ mcountLower ε γ t := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h2 : 0 ≤ (t * (1 - t))⁻¹ := inv_nonneg.mpr h1
  exact mul_nonneg (mul_nonneg (mcount_ramp_nonneg _ _ _).1 (mcount_ramp_nonneg _ _ _).2) h2

theorem mcount_upper_nonneg {ε γ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ mcountUpper ε γ t := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h2 : 0 ≤ (t * (1 - t))⁻¹ := inv_nonneg.mpr h1
  exact mul_nonneg (mul_nonneg (mcount_ramp_nonneg _ _ _).1 (mcount_ramp_nonneg _ _ _).2) h2

theorem mcount_lower_le_w {ε γ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mcountLower ε γ t ≤ (t * (1 - t))⁻¹ := by
  have h1 : 0 ≤ (t * (1 - t))⁻¹ := mcount_w_nonneg ht
  have h2 : mcountUp ε γ t * mcountDown (1 - ε) γ t ≤ 1 := by
    have h3 : mcountUp ε γ t * mcountDown (1 - ε) γ t ≤ (1:ℝ) * 1 :=
      mul_le_mul (mcount_ramp_le_one ε γ t).1 (mcount_ramp_le_one (1 - ε) γ t).2
        (mcount_ramp_nonneg (1 - ε) γ t).2 (by norm_num)
    simpa using h3
  have h4 := mul_le_mul_of_nonneg_right h2 h1
  simpa [mcountLower, one_mul] using h4

theorem mcount_upper_le_w {ε γ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mcountUpper ε γ t ≤ (t * (1 - t))⁻¹ := by
  have h1 : 0 ≤ (t * (1 - t))⁻¹ := mcount_w_nonneg ht
  have h2 : mcountUp (ε - γ) γ t * mcountDown (1 - ε + γ) γ t ≤ 1 := by
    have h3 : mcountUp (ε - γ) γ t * mcountDown (1 - ε + γ) γ t ≤ (1:ℝ) * 1 :=
      mul_le_mul (mcount_ramp_le_one (ε - γ) γ t).1 (mcount_ramp_le_one (1 - ε + γ) γ t).2
        (mcount_ramp_nonneg (1 - ε + γ) γ t).2 (by norm_num)
    simpa using h3
  have h4 := mul_le_mul_of_nonneg_right h2 h1
  simpa [mcountUpper, one_mul] using h4

theorem mcount_lower_eq_w {ε γ t : ℝ} (hγ : 0 < γ) (h1 : ε + γ ≤ t) (h2 : t ≤ 1 - ε - γ) :
    mcountLower ε γ t = (t * (1 - t))⁻¹ := by
  have hu : mcountUp ε γ t = 1 := mcount_ramp_up_eq_one hγ h1
  have hd : mcountDown (1 - ε) γ t = 1 := mcount_ramp_down_eq_one hγ (by linarith)
  simp [mcountLower, hu, hd]

theorem mcount_upper_eq_w {ε γ t : ℝ} (hγ : 0 < γ) (h1 : ε ≤ t) (h2 : t ≤ 1 - ε) :
    mcountUpper ε γ t = (t * (1 - t))⁻¹ := by
  have hu : mcountUp (ε - γ) γ t = 1 := mcount_ramp_up_eq_one hγ (by linarith)
  have hd : mcountDown (1 - ε + γ) γ t = 1 := mcount_ramp_down_eq_one hγ (by linarith)
  simp [mcountUpper, hu, hd]

theorem mcount_lower_zero_left {ε γ t : ℝ} (hγ : 0 < γ) (ht : t ≤ ε) :
    mcountLower ε γ t = 0 := by
  have hu : mcountUp ε γ t = 0 := mcount_ramp_up_eq_zero hγ ht
  simp [mcountLower, hu]

theorem mcount_lower_zero_right {ε γ t : ℝ} (hγ : 0 < γ) (ht : 1 - ε ≤ t) :
    mcountLower ε γ t = 0 := by
  have hd : mcountDown (1 - ε) γ t = 0 := mcount_ramp_down_eq_zero hγ ht
  simp [mcountLower, hd]

theorem mcount_upper_zero_left {ε γ t : ℝ} (hγ : 0 < γ) (ht : t ≤ ε - γ) :
    mcountUpper ε γ t = 0 := by
  have hu : mcountUp (ε - γ) γ t = 0 := mcount_ramp_up_eq_zero hγ ht
  simp [mcountUpper, hu]

theorem mcount_upper_zero_right {ε γ t : ℝ} (hγ : 0 < γ) (ht : 1 - ε + γ ≤ t) :
    mcountUpper ε γ t = 0 := by
  have hd : mcountDown (1 - ε + γ) γ t = 0 := mcount_ramp_down_eq_zero hγ ht
  simp [mcountUpper, hd]

theorem mcount_gap_lower (ε γ : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hγ : 0 < γ)
    (hγ1 : γ ≤ ε / 2) (hγ2 : γ ≤ (1 - 2 * ε) / 2) :
    |(∫ t in (0 : ℝ)..1, mcountLower ε γ t) - 2 * Real.log ((1 - ε) / ε)| ≤ 8 * γ / ε ^ 2 := by
  have hsub : ε ≤ 1 - ε := by linarith
  have hmid : ε + γ ≤ 1 - ε - γ := by linarith
  have hcont : Continuous (mcountLower ε γ) := mcount_cont_aux hε (by linarith) hγ
  have hfi : ∀ a b : ℝ, IntervalIntegrable (mcountLower ε γ) MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hconv1 : (ε + γ - ε) * (4 / ε ^ 2) = γ * (4 / ε ^ 2) := by ring
  have hconv2 : ((1 - ε) - (1 - ε - γ)) * (4 / ε ^ 2) = γ * (4 / ε ^ 2) := by ring
  have hcal : 2 * (γ * (4 / ε ^ 2)) = 8 * γ / ε ^ 2 := by ring
  have zL : ∫ t in (0:ℝ)..ε, mcountLower ε γ t = 0 :=
    mcount_int_eq_zero 0 ε (fun t ht => mcount_lower_zero_left hγ (by
      have h := Set.mem_uIcc.mp ht
      rcases h with h | h <;> linarith))
  have zR : ∫ t in (1 - ε)..1, mcountLower ε γ t = 0 :=
    mcount_int_eq_zero (1 - ε) 1 (fun t ht => mcount_lower_zero_right hγ (by
      have h := Set.mem_uIcc.mp ht
      rcases h with h | h <;> linarith))
  have sp1 : (∫ t in (0:ℝ)..ε, mcountLower ε γ t) + (∫ t in ε..1, mcountLower ε γ t)
      = ∫ t in (0:ℝ)..1, mcountLower ε γ t :=
    intervalIntegral.integral_add_adjacent_intervals (hfi 0 ε) (hfi ε 1)
  have sp2 : (∫ t in ε..(1 - ε), mcountLower ε γ t) + (∫ t in (1 - ε)..1, mcountLower ε γ t)
      = ∫ t in ε..1, mcountLower ε γ t :=
    intervalIntegral.integral_add_adjacent_intervals (hfi ε (1 - ε)) (hfi (1 - ε) 1)
  have hI : ∫ t in (0:ℝ)..1, mcountLower ε γ t = ∫ t in ε..(1 - ε), mcountLower ε γ t := by
    rw [← sp1, ← sp2, zL, zR]
    simp
  have hmono : ∫ t in (ε:ℝ)..(1 - ε), mcountLower ε γ t
      ≤ ∫ t in (ε:ℝ)..(1 - ε), (t * (1 - t))⁻¹ := by
    apply intervalIntegral.integral_mono_on hsub (hfi ε (1 - ε))
      (mcount_w_integrable ε (1 - ε) hsub (by linarith) (by linarith))
    intro t ht
    have hmem : t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mcount_lower_le_w hmem
  have hU : ∫ t in (ε:ℝ)..(1 - ε), mcountLower ε γ t ≤ 2 * Real.log ((1 - ε) / ε) :=
    le_trans hmono (le_of_eq (mcount_log_int ε hε hεhalf))
  have sp3 : (∫ t in (ε:ℝ)..(ε + γ), mcountLower ε γ t)
      + (∫ t in (ε + γ)..(1 - ε - γ), mcountLower ε γ t)
      = ∫ t in (ε:ℝ)..(1 - ε - γ), mcountLower ε γ t :=
    intervalIntegral.integral_add_adjacent_intervals (hfi ε (ε + γ)) (hfi (ε + γ) (1 - ε - γ))
  have sp4 : (∫ t in (ε:ℝ)..(1 - ε - γ), mcountLower ε γ t)
      + (∫ t in (1 - ε - γ)..(1 - ε), mcountLower ε γ t)
      = ∫ t in (ε:ℝ)..(1 - ε), mcountLower ε γ t :=
    intervalIntegral.integral_add_adjacent_intervals (hfi ε (1 - ε - γ)) (hfi (1 - ε - γ) (1 - ε))
  have nz1 : 0 ≤ ∫ t in (ε:ℝ)..(ε + γ), mcountLower ε γ t := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    exact mcount_lower_nonneg ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have nz2 : 0 ≤ ∫ t in (1 - ε - γ)..(1 - ε), mcountLower ε γ t := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    exact mcount_lower_nonneg ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmid1 : ∫ t in (ε + γ)..(1 - ε - γ), mcountLower ε γ t
      = ∫ t in (ε + γ)..(1 - ε - γ), (t * (1 - t))⁻¹ :=
    intervalIntegral.integral_congr (fun t ht => mcount_lower_eq_w hγ (by
      have h := Set.mem_uIcc.mp ht
      rcases h with h | h <;> linarith) (by
      have h := Set.mem_uIcc.mp ht
      rcases h with h | h <;> linarith))
  have wA : ∫ t in (ε:ℝ)..(ε + γ), (t * (1 - t))⁻¹ ≤ γ * (4 / ε ^ 2) := by
    have h := mcount_w_bound_int ε ε (ε + γ) hε (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith [h, hconv1]
  have wB : ∫ t in (1 - ε - γ)..(1 - ε), (t * (1 - t))⁻¹ ≤ γ * (4 / ε ^ 2) := by
    have h := mcount_w_bound_int ε (1 - ε - γ) (1 - ε) hε (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith [h, hconv2]
  have wsp1 : (∫ t in (ε:ℝ)..(ε + γ), (t * (1 - t))⁻¹)
      + (∫ t in (ε + γ)..(1 - ε - γ), (t * (1 - t))⁻¹)
      = ∫ t in (ε:ℝ)..(1 - ε - γ), (t * (1 - t))⁻¹ :=
    intervalIntegral.integral_add_adjacent_intervals
      (mcount_w_integrable ε (ε + γ) (by linarith) (by linarith) (by linarith))
      (mcount_w_integrable (ε + γ) (1 - ε - γ) (by linarith) (by linarith) (by linarith))
  have wsp2 : (∫ t in (ε:ℝ)..(1 - ε - γ), (t * (1 - t))⁻¹)
      + (∫ t in (1 - ε - γ)..(1 - ε), (t * (1 - t))⁻¹)
      = ∫ t in (ε:ℝ)..(1 - ε), (t * (1 - t))⁻¹ :=
    intervalIntegral.integral_add_adjacent_intervals
      (mcount_w_integrable ε (1 - ε - γ) (by linarith) (by linarith) (by linarith))
      (mcount_w_integrable (1 - ε - γ) (1 - ε) (by linarith) (by linarith) (by linarith))
  have hL : 2 * Real.log ((1 - ε) / ε) - 8 * γ / ε ^ 2
      ≤ ∫ t in (ε:ℝ)..(1 - ε), mcountLower ε γ t := by
    have hWJ : ∫ t in (ε:ℝ)..(1 - ε), (t * (1 - t))⁻¹ = 2 * Real.log ((1 - ε) / ε) :=
      mcount_log_int ε hε hεhalf
    linarith [sp3, sp4, nz1, nz2, hmid1, wA, wB, wsp1, wsp2, hWJ, hcal]
  have hIU : ∫ t in (0:ℝ)..1, mcountLower ε γ t ≤ 2 * Real.log ((1 - ε) / ε) := by
    linarith [hU, hI]
  have hIL : 2 * Real.log ((1 - ε) / ε) - 8 * γ / ε ^ 2
      ≤ ∫ t in (0:ℝ)..1, mcountLower ε γ t := by
    linarith [hL, hI]
  apply abs_le.mpr
  constructor <;> linarith

theorem mcount_gap_upper (ε γ : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hγ : 0 < γ)
    (hγ1 : γ ≤ ε / 2) (hγ2 : γ ≤ (1 - 2 * ε) / 2) :
    |(∫ t in (0 : ℝ)..1, mcountUpper ε γ t) - 2 * Real.log ((1 - ε) / ε)| ≤ 8 * γ / ε ^ 2 := by
  have hsub : ε ≤ 1 - ε := by linarith
  have hγlt : γ < ε := by linarith
  have hcont : Continuous (mcountUpper ε γ) :=
    mcount_cont_aux (by linarith : 0 < ε - γ) (by linarith : 1 - ε + γ < 1) hγ
  have hfi : ∀ a b : ℝ, IntervalIntegrable (mcountUpper ε γ) MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hconv1 : (ε - (ε - γ)) * (4 / ε ^ 2) = γ * (4 / ε ^ 2) := by ring
  have hconv2 : ((1 - ε + γ) - (1 - ε)) * (4 / ε ^ 2) = γ * (4 / ε ^ 2) := by ring
  have hcal : 2 * (γ * (4 / ε ^ 2)) = 8 * γ / ε ^ 2 := by ring
  have zL : ∫ t in (0:ℝ)..(ε - γ), mcountUpper ε γ t = 0 :=
    mcount_int_eq_zero 0 (ε - γ) (fun t ht => mcount_upper_zero_left hγ (by
      have h := Set.mem_uIcc.mp ht
      rcases h with h | h <;> linarith))
  have zR : ∫ t in (1 - ε + γ)..1, mcountUpper ε γ t = 0 :=
    mcount_int_eq_zero (1 - ε + γ) 1 (fun t ht => mcount_upper_zero_right hγ (by
      have h := Set.mem_uIcc.mp ht
      rcases h with h | h <;> linarith))
  have sp1 : (∫ t in (0:ℝ)..(ε - γ), mcountUpper ε γ t)
      + (∫ t in (ε - γ)..1, mcountUpper ε γ t) = ∫ t in (0:ℝ)..1, mcountUpper ε γ t :=
    intervalIntegral.integral_add_adjacent_intervals (hfi 0 (ε - γ)) (hfi (ε - γ) 1)
  have sp2 : (∫ t in (ε - γ)..(1 - ε + γ), mcountUpper ε γ t)
      + (∫ t in (1 - ε + γ)..1, mcountUpper ε γ t)
      = ∫ t in (ε - γ)..1, mcountUpper ε γ t :=
    intervalIntegral.integral_add_adjacent_intervals (hfi (ε - γ) (1 - ε + γ)) (hfi (1 - ε + γ) 1)
  have hI : ∫ t in (0:ℝ)..1, mcountUpper ε γ t
      = ∫ t in (ε - γ)..(1 - ε + γ), mcountUpper ε γ t := by
    rw [← sp1, ← sp2, zL, zR]
    simp
  -- upper bound for the integral
  have hmono : ∫ t in (ε - γ)..(1 - ε + γ), mcountUpper ε γ t
      ≤ ∫ t in (ε - γ)..(1 - ε + γ), (t * (1 - t))⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith) (hfi (ε - γ) (1 - ε + γ))
      (mcount_w_integrable (ε - γ) (1 - ε + γ) (by linarith) (by linarith) (by linarith))
    intro t ht
    have hmem : t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mcount_upper_le_w hmem
  have wA : ∫ t in (ε - γ)..ε, (t * (1 - t))⁻¹ ≤ γ * (4 / ε ^ 2) := by
    have h := mcount_w_bound_int ε (ε - γ) ε hε (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith [h, hconv1]
  have wB : ∫ t in (1 - ε)..(1 - ε + γ), (t * (1 - t))⁻¹ ≤ γ * (4 / ε ^ 2) := by
    have h := mcount_w_bound_int ε (1 - ε) (1 - ε + γ) hε (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith [h, hconv2]
  have wsp1 : (∫ t in (ε - γ)..ε, (t * (1 - t))⁻¹) + (∫ t in ε..(1 - ε), (t * (1 - t))⁻¹)
      = ∫ t in (ε - γ)..(1 - ε), (t * (1 - t))⁻¹ :=
    intervalIntegral.integral_add_adjacent_intervals
      (mcount_w_integrable (ε - γ) ε (by linarith) (by linarith) (by linarith))
      (mcount_w_integrable ε (1 - ε) (by linarith) (by linarith) (by linarith))
  have wsp2 : (∫ t in (ε - γ)..(1 - ε), (t * (1 - t))⁻¹)
      + (∫ t in (1 - ε)..(1 - ε + γ), (t * (1 - t))⁻¹)
      = ∫ t in (ε - γ)..(1 - ε + γ), (t * (1 - t))⁻¹ :=
    intervalIntegral.integral_add_adjacent_intervals
      (mcount_w_integrable (ε - γ) (1 - ε) (by linarith) (by linarith) (by linarith))
      (mcount_w_integrable (1 - ε) (1 - ε + γ) (by linarith) (by linarith) (by linarith))
  have hWJ : ∫ t in (ε:ℝ)..(1 - ε), (t * (1 - t))⁻¹ = 2 * Real.log ((1 - ε) / ε) :=
    mcount_log_int ε hε hεhalf
  have hU : ∫ t in (0:ℝ)..1, mcountUpper ε γ t
      ≤ 2 * Real.log ((1 - ε) / ε) + 8 * γ / ε ^ 2 := by
    linarith [hmono, wA, wB, wsp1, wsp2, hWJ, hI, hcal]
  -- lower bound: the integral dominates the middle piece
  have nz1 : 0 ≤ ∫ t in (ε - γ)..ε, mcountUpper ε γ t := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    exact mcount_upper_nonneg ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have nz2 : 0 ≤ ∫ t in (1 - ε)..(1 - ε + γ), mcountUpper ε γ t := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    exact mcount_upper_nonneg ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmid1 : ∫ t in ε..(1 - ε), mcountUpper ε γ t = ∫ t in ε..(1 - ε), (t * (1 - t))⁻¹ :=
    intervalIntegral.integral_congr (fun t ht => mcount_upper_eq_w hγ (by
      have h := Set.mem_uIcc.mp ht
      rcases h with h | h <;> linarith) (by
      have h := Set.mem_uIcc.mp ht
      rcases h with h | h <;> linarith))
  have sp3 : (∫ t in (ε - γ)..ε, mcountUpper ε γ t) + (∫ t in ε..(1 - ε), mcountUpper ε γ t)
      = ∫ t in (ε - γ)..(1 - ε), mcountUpper ε γ t :=
    intervalIntegral.integral_add_adjacent_intervals (hfi (ε - γ) ε) (hfi ε (1 - ε))
  have sp4 : (∫ t in (ε - γ)..(1 - ε), mcountUpper ε γ t)
      + (∫ t in (1 - ε)..(1 - ε + γ), mcountUpper ε γ t)
      = ∫ t in (ε - γ)..(1 - ε + γ), mcountUpper ε γ t :=
    intervalIntegral.integral_add_adjacent_intervals (hfi (ε - γ) (1 - ε)) (hfi (1 - ε) (1 - ε + γ))
  have hL : 2 * Real.log ((1 - ε) / ε) ≤ ∫ t in (0:ℝ)..1, mcountUpper ε γ t := by
    linarith [sp3, sp4, nz1, nz2, hmid1, hWJ, hI]
  apply abs_le.mpr
  constructor <;> linarith

theorem mcount_cutoffs (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∀ τ : ℝ, 0 < τ →
      ∃ f g : ℝ → ℝ,
        ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧
        ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          t * (1 - t) * f t ≤ (if ε < t ∧ t < 1 - ε then (1 : ℝ) else 0) ∧
          (if ε < t ∧ t < 1 - ε then (1 : ℝ) else 0) ≤ t * (1 - t) * g t) ∧
        |(∫ t in (0 : ℝ)..1, f t) - 2 * Real.log ((1 - ε) / ε)| ≤ τ ∧
        |(∫ t in (0 : ℝ)..1, g t) - 2 * Real.log ((1 - ε) / ε)| ≤ τ := by
  intro τ hτ
  set γ : ℝ := min (min (ε / 2) ((1 - 2 * ε) / 2)) (τ * ε ^ 2 / 32) with hγeq
  have hγ : 0 < γ := by
    rw [hγeq]
    have h1 : 0 < ε / 2 := by positivity
    have h2 : 0 < (1 - 2 * ε) / 2 := by linarith
    have h3 : 0 < τ * ε ^ 2 / 32 := by positivity
    exact lt_min (lt_min h1 h2) h3
  have hγ1 : γ ≤ ε / 2 := by
    rw [hγeq]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hγ2 : γ ≤ (1 - 2 * ε) / 2 := by
    rw [hγeq]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hγ3 : γ ≤ τ * ε ^ 2 / 32 := by
    rw [hγeq]
    exact min_le_right _ _
  have h8 : 8 * γ / ε ^ 2 ≤ τ := by
    have h1 : 8 * γ ≤ 8 * (τ * ε ^ 2 / 32) := by nlinarith [hγ3]
    have h2 : 0 < ε ^ 2 := by positivity
    have h3 : 8 * γ / ε ^ 2 ≤ 8 * (τ * ε ^ 2 / 32) / ε ^ 2 :=
      div_le_div_of_nonneg_right h1 (le_of_lt h2)
    have h4 : 8 * (τ * ε ^ 2 / 32) / ε ^ 2 = τ / 4 := by
      field_simp
      ring
    linarith
  refine ⟨mcountLower ε γ, mcountUpper ε γ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mcount_cont_aux hε (by linarith) hγ).continuousOn
  · exact (mcount_cont_aux (by linarith : 0 < ε - γ) (by linarith : 1 - ε + γ < 1) hγ).continuousOn
  · intro t ht
    exact mcount_sandwich ε γ hε hγ t ht
  · exact le_trans (mcount_gap_lower ε γ hε hεhalf hγ hγ1 hγ2) h8
  · exact le_trans (mcount_gap_upper ε γ hε hεhalf hγ hγ1 hγ2) h8

theorem mcount_cont_test (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
    (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ)
    (hbound : ∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1)
    (hpos : ∀ᶠ L : ℕ in Filter.atTop, 0 < s L)
    (hmom : ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
        |(∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) / s L -
          c / ((k : ℝ) + 1)| ≤ η) :
    ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc (0 : ℝ) 1) →
      ∀ η : ℝ, 0 < η →
        ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
          |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)) / s L -
            c * (∫ t in (0 : ℝ)..1, f t)| ≤ η := by
  intro f hf η hη
  have hδ : 0 < η / (3 * (|c| + 2)) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf (η / (3 * (|c| + 2))) hδ
  have hpoly := SphereLib.Analysis.Internal.MomentsToCount.PolynomialTests.Proof.main n lam P s c hbound hmom p (η / 3)
    (by positivity)
  have hmass : ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
      |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L - c| ≤ 1 := by
    have h := hmom 0 1 (by norm_num)
    filter_upwards [h] with L hL m hm
    simpa using hL m hm
  have hcal : (η / (3 * (|c| + 2))) * (|c| + 1) + η / 3
      + |c| * (η / (3 * (|c| + 2))) ≤ η := by
    have h1 : (η / (3 * (|c| + 2))) * (|c| + 1) + |c| * (η / (3 * (|c| + 2)))
        = η * ((2 * |c| + 1) / (3 * (|c| + 2))) := by
      field_simp
      ring
    have h2 : (2 * |c| + 1) / (3 * (|c| + 2)) ≤ 2 / 3 := by
      have hden : 0 < 3 * (|c| + 2) := by positivity
      exact (div_le_div_iff₀ hden (by norm_num)).2 (by nlinarith [abs_nonneg c])
    have h3 : η * ((2 * |c| + 1) / (3 * (|c| + 2))) ≤ η * (2 / 3) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hη)
    have h4 : η * (2 / 3) + η / 3 = η := by ring
    linarith [h1, h3, h4]
  filter_upwards [hpos, hpoly, hmass] with L hLpos hpolyL hmassL
  intro m hm
  have hpL : |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) / s L -
      c * (∫ t in (0 : ℝ)..1, p.eval t)| ≤ η / 3 := hpolyL m hm
  have hmL : |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L - c| ≤ 1 := hmassL m hm
  have hbs : (∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L ≤ |c| + 1 := by
    have h := (abs_le.mp hmL).2
    linarith [le_abs_self c]
  have heq : (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i))
      - (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i))
      = ∑ i : Fin (n L m),
          lam L m i * (1 - lam L m i) * (f (lam L m i) - p.eval (lam L m i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hterm : |∑ i : Fin (n L m),
        lam L m i * (1 - lam L m i) * (f (lam L m i) - p.eval (lam L m i))|
      ≤ (∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) * (η / (3 * (|c| + 2))) := by
    have h1 : |∑ i : Fin (n L m),
          lam L m i * (1 - lam L m i) * (f (lam L m i) - p.eval (lam L m i))|
        ≤ ∑ i : Fin (n L m),
          |lam L m i * (1 - lam L m i) * (f (lam L m i) - p.eval (lam L m i))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i : Fin (n L m),
          |lam L m i * (1 - lam L m i) * (f (lam L m i) - p.eval (lam L m i))|
        ≤ ∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * (η / (3 * (|c| + 2))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hbi := hbound L m i
      have hti : 0 ≤ lam L m i * (1 - lam L m i) := mul_nonneg hbi.1 (by linarith [hbi.2])
      have hfi : |p.eval (lam L m i) - f (lam L m i)| < η / (3 * (|c| + 2)) :=
        hp (lam L m i) ⟨hbi.1, hbi.2⟩
      have hfi' : |f (lam L m i) - p.eval (lam L m i)| < η / (3 * (|c| + 2)) := by
        rwa [abs_sub_comm]
      rw [abs_mul, abs_of_nonneg hti]
      exact mul_le_mul_of_nonneg_left hfi'.le hti
    have h3 : (∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) * (η / (3 * (|c| + 2)))
        = ∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * (η / (3 * (|c| + 2))) :=
      Finset.sum_mul _ _ _
    linarith
  have hterm1 : |((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i))
      - (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i))) / s L|
      ≤ (η / (3 * (|c| + 2))) * (|c| + 1) := by
    have hs : 0 < s L := hLpos
    rw [heq, abs_div, abs_of_pos hs]
    have h1 : |∑ i : Fin (n L m),
          lam L m i * (1 - lam L m i) * (f (lam L m i) - p.eval (lam L m i))| / s L
        ≤ ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) * (η / (3 * (|c| + 2)))) / s L :=
      div_le_div_of_nonneg_right hterm (le_of_lt hs)
    have h2 : ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) * (η / (3 * (|c| + 2)))) / s L
        = (η / (3 * (|c| + 2))) * ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L) := by
      field_simp
    have h3 : (η / (3 * (|c| + 2))) * ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L)
        ≤ (η / (3 * (|c| + 2))) * (|c| + 1) :=
      mul_le_mul_of_nonneg_left hbs (le_of_lt hδ)
    linarith
  have hintP : IntervalIntegrable (fun t : ℝ => p.eval t) MeasureTheory.volume 0 1 :=
    (Polynomial.continuous p).intervalIntegrable 0 1
  have hintF : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hf
  have hpf : |(∫ t in (0 : ℝ)..1, p.eval t) - (∫ t in (0 : ℝ)..1, f t)|
      ≤ η / (3 * (|c| + 2)) := by
    have hsubI : (∫ t in (0 : ℝ)..1, p.eval t) - (∫ t in (0 : ℝ)..1, f t)
        = ∫ t in (0 : ℝ)..1, (p.eval t - f t) :=
      (intervalIntegral.integral_sub hintP hintF).symm
    rw [hsubI]
    apply abs_le.mpr
    constructor
    · have h1 : ∫ t in (0 : ℝ)..1, (f t - p.eval t)
          ≤ ∫ t in (0 : ℝ)..1, (η / (3 * (|c| + 2))) := by
        apply intervalIntegral.integral_mono_on (by norm_num) (hintF.sub hintP)
          (continuous_const.intervalIntegrable _ _)
        intro t ht
        have hpt := hp t ⟨ht.1, ht.2⟩
        have hpt' := (abs_lt.mp hpt).1
        linarith
      have h2 : ∫ t in (0 : ℝ)..1, (f t - p.eval t)
          = -∫ t in (0 : ℝ)..1, (p.eval t - f t) := by
        rw [intervalIntegral.integral_sub hintF hintP,
          intervalIntegral.integral_sub hintP hintF]
        ring
      have h3 : ∫ t in (0 : ℝ)..1, (η / (3 * (|c| + 2))) = η / (3 * (|c| + 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith
    · have h1 : ∫ t in (0 : ℝ)..1, (p.eval t - f t)
          ≤ ∫ t in (0 : ℝ)..1, (η / (3 * (|c| + 2))) := by
        apply intervalIntegral.integral_mono_on (by norm_num) (hintP.sub hintF)
          (continuous_const.intervalIntegrable _ _)
        intro t ht
        have hpt := hp t ⟨ht.1, ht.2⟩
        have hpt' := (abs_lt.mp hpt).2
        linarith
      have h3 : ∫ t in (0 : ℝ)..1, (η / (3 * (|c| + 2))) = η / (3 * (|c| + 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith
  have hterm3 : |c * (∫ t in (0 : ℝ)..1, p.eval t) - c * (∫ t in (0 : ℝ)..1, f t)|
      ≤ |c| * (η / (3 * (|c| + 2))) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hpf (abs_nonneg c)
  have hsplit : (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)) / s L
        - c * (∫ t in (0 : ℝ)..1, f t)
      = ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i))
          - (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i))) / s L
        + ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) / s L
          - c * (∫ t in (0 : ℝ)..1, p.eval t))
        + (c * (∫ t in (0 : ℝ)..1, p.eval t) - c * (∫ t in (0 : ℝ)..1, f t)) := by
    have hs : s L ≠ 0 := ne_of_gt hLpos
    field_simp
    ring
  rw [hsplit]
  have e1 : |((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i))
        - (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i))) / s L
        + ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) / s L
          - c * (∫ t in (0 : ℝ)..1, p.eval t))|
      ≤ |((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i))
          - (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i))) / s L|
        + |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) / s L
          - c * (∫ t in (0 : ℝ)..1, p.eval t)| := abs_add_le _ _
  have e2 : |((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i))
        - (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i))) / s L
        + ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) / s L
          - c * (∫ t in (0 : ℝ)..1, p.eval t))
        + (c * (∫ t in (0 : ℝ)..1, p.eval t) - c * (∫ t in (0 : ℝ)..1, f t))|
      ≤ |((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i))
          - (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i))) / s L
        + ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) / s L
          - c * (∫ t in (0 : ℝ)..1, p.eval t))|
        + |c * (∫ t in (0 : ℝ)..1, p.eval t) - c * (∫ t in (0 : ℝ)..1, f t)| := abs_add_le _ _
  linarith [e1, e2, hterm1, hpL, hterm3, hcal]

theorem main : ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ) (P : ℕ → ℕ → Prop)
    (s : ℕ → ℝ) (c : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
  (∀ k : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |(∑ i, lam L m i ^ (k + 1) * (1 - lam L m i)) / s L - c / (k + 1)| ≤ η) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |((Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L
      - 2 * c * Real.log ((1 - ε) / ε)| ≤ η := by
  intro n lam P s c hbound hpos hmom ε hε hεhalf η hη
  refine SphereLib.Analysis.Internal.MomentsToCount.Squeeze.Proof.main n lam P s c hbound hpos ?_ ε hε hεhalf
    ?_ η hη
  · intro f hf η' hη'
    exact mcount_cont_test n lam P s c hbound hpos (fun k δ hδ => hmom k δ hδ) f hf η' hη'
  · exact mcount_cutoffs ε hε hεhalf


end SphereLib.Analysis.Internal.MomentsToCount.Proof
