import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
open Matrix

/-! leaf CAPFBOUND_whole of blueprint CAPFBOUND -/

namespace SphereLib.Internal.Crossing.CapStripIntegralBound

lemma cf_tan_bound (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ Real.pi / 4) :
    Real.tan v ≤ 4 * v / Real.pi := by
  let S := Set.Icc (0 : ℝ) (Real.pi / 4)
  have cp : ∀ x ∈ S, 0 < Real.cos x := by
    intro x hx
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  have dh : ∀ x ∈ S, HasDerivAt Real.tan (1 / Real.cos x ^ 2) x :=
    fun x hx => Real.hasDerivAt_tan (cp x hx).ne'
  have cv : ConvexOn ℝ S Real.tan := by
    have hsub : interior S ⊆ S := interior_subset
    apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    · exact fun x hx => (dh x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dh x (hsub hx)).differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy
      have hx' := hsub hx
      have hy' := hsub hy
      rw [(dh x hx').deriv, (dh y hy').deriv]
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hx'.1
        (by linarith [hy'.2, Real.pi_pos]) hxy
      exact one_div_le_one_div_of_le (sq_pos_of_pos (cp y hy'))
        (pow_le_pow_left₀ (cp y hy').le hcos 2)
  let b := 4 * v / Real.pi
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := (div_le_iff₀ Real.pi_pos).2 (by linarith)
  have he := cv.2 (show (0 : ℝ) ∈ S from ⟨le_rfl, by positivity⟩)
    (show Real.pi / 4 ∈ S from ⟨by positivity, le_rfl⟩)
    (sub_nonneg.mpr hb1) hb (sub_add_cancel 1 b)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.tan_zero, Real.tan_pi_div_four,
    mul_one] at he
  rwa [show b * (Real.pi / 4) = v by dsimp [b]; field_simp] at he

lemma cf_half (v : ℝ) (hv : 0 < v) (hv' : v ≤ Real.pi / 2) :
    (1 - Real.cos v) / Real.sin v ≤ 2 * v / Real.pi := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hv (by linarith [Real.pi_pos] : v < Real.pi)
  have hc : 0 < Real.cos (v / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos := Real.cos_two_mul_eq_one_sub (v / 2)
  have hsin := Real.sin_two_mul (v / 2)
  rw [show 2 * (v / 2) = v by ring] at hcos hsin
  have he : (1 - Real.cos v) / Real.sin v = Real.tan (v / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_eq_div_iff hs.ne' hc.ne').2
    rw [hcos, hsin]
    ring
  rw [he]
  convert cf_tan_bound (v / 2) (by linarith) (by linarith) using 1; ring

lemma cf_int_Ioo (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) = ∫ x in Set.Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma cf_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [cf_int_Ioo f hab, cf_int_Ioo g hab]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

lemma cf_bdd {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  let μ := MeasureTheory.volume.restrict (Set.uIoc a b)
  have : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, MeasureTheory.Measure.restrict_apply]⟩
  exact MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

noncomputable def cfBelow (c x : ℝ) : ℝ := if x < c then 1 else 0
noncomputable def cfAbove (c x : ℝ) : ℝ := if c < x then 1 else 0

lemma cf_below_meas (c : ℝ) : Measurable (cfBelow c) := by
  unfold cfBelow
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma cf_above_meas (c : ℝ) : Measurable (cfAbove c) := by
  unfold cfAbove
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma cf_below_norm (c x : ℝ) : ‖cfBelow c x‖ ≤ 1 := by
  unfold cfBelow
  split <;> simp

lemma cf_above_norm (c x : ℝ) : ‖cfAbove c x‖ ≤ 1 := by
  unfold cfAbove
  split <;> simp

lemma cf_cut_left {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    (∫ x in a..b, cfBelow c x * f x) = ∫ x in a..c, f x := by
  have hi (p q : ℝ) := cf_bdd (f := fun x => cfBelow c x * f x)
    ((cf_below_meas c).mul hf) (M := M)
    (fun x => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (cf_below_norm c x) (norm_nonneg (f x))).trans
        (by simpa using hM x)) p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c b)]
  rw [cf_congr hac (g := f) (fun x hx => by simp [cfBelow, hx.2]),
      cf_congr hcb (g := fun _ => 0) (fun x hx => by simp [cfBelow, not_lt_of_ge hx.1.le]),
      intervalIntegral.integral_zero, add_zero]

lemma cf_cut_right {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    (∫ x in a..b, cfAbove c x * f x) = ∫ x in c..b, f x := by
  have hi (p q : ℝ) := cf_bdd (f := fun x => cfAbove c x * f x) ((cf_above_meas c).mul hf) (M := M)
    (fun x => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (cf_above_norm c x) (norm_nonneg (f x))).trans
        (by simpa using hM x)) p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c b)]
  rw [cf_congr hac (g := fun _ => 0) (fun x hx => by simp [cfAbove, not_lt_of_ge hx.2.le]),
      cf_congr hcb (g := f) (fun x hx => by simp [cfAbove, hx.1]),
      intervalIntegral.integral_zero, zero_add]

lemma cf_angular_half (q : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) Real.pi) :
    cfBelow q (Real.cos t) = cfAbove (Real.arccos q) t ∧
    cfAbove q (Real.cos t) = cfBelow (Real.arccos q) t := by
  have hcos := Real.strictAntiOn_cos
  have ht' : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ht.1.le, ht.2.le⟩
  have hc1 : Real.cos t < 1 := by
    simpa using hcos (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩) ht' ht.1
  have hcm : -1 < Real.cos t := by
    simpa using hcos ht' (show Real.pi ∈ Set.Icc 0 Real.pi from ⟨Real.pi_pos.le, le_rfl⟩) ht.2
  by_cases hq : q ≤ -1
  · rw [Real.arccos_of_le_neg_one hq]
    simp [cfBelow, cfAbove, not_lt_of_ge (hq.trans hcm.le), hq.trans_lt hcm, ht.2, ht.2.not_gt]
  by_cases hp : 1 ≤ q
  · rw [Real.arccos_of_one_le hp]
    simp [cfBelow, cfAbove, hc1.trans_le hp, not_lt_of_ge (hc1.le.trans hp), ht.1, ht.1.not_gt]
  have hr : Real.arccos q ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have he := Real.cos_arccos (le_of_not_ge hq) (le_of_not_ge hp)
  have h1 := hcos.lt_iff_gt ht' hr
  have h2 := hcos.lt_iff_gt hr ht'
  rw [he] at h1 h2
  simp [cfBelow, cfAbove, h1, h2]

lemma cf_cos_full (f : ℝ → ℝ) (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), f (Real.cos t)) =
      2 * (∫ t in (0 : ℝ)..Real.pi, f (Real.cos t)) := by
  have hi (a b : ℝ) := cf_bdd (f := fun t => f (Real.cos t)) (hf.comp Real.continuous_cos.measurable) (fun t => hM (Real.cos t)) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi Real.pi (2 * Real.pi))]
  have h := intervalIntegral.integral_comp_sub_left (f := fun t => f (Real.cos t))
    (a := Real.pi) (b := 2 * Real.pi) (2 * Real.pi)
  simp only [Real.cos_two_pi_sub, sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at h
  rw [h, two_mul]

lemma cf_angular (q : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), cfBelow q (Real.cos t)) = 2 * Real.pi - 2 * Real.arccos q ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), cfAbove q (Real.cos t)) = 2 * Real.arccos q := by
  have hr0 := Real.arccos_nonneg q
  have hr1 := Real.arccos_le_pi q
  have h0 (x : ℝ) : ‖(1 : ℝ)‖ ≤ (1 : ℝ) := by simp
  constructor
  · rw [cf_cos_full _ (cf_below_meas q) (cf_below_norm q)]
    rw [cf_congr Real.pi_pos.le (g := fun t => cfAbove (Real.arccos q) t * 1)
      (fun t ht => by rw [(cf_angular_half q ht).1, mul_one])]
    rw [cf_cut_right hr0 hr1 measurable_const h0, intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  · rw [cf_cos_full _ (cf_above_meas q) (cf_above_norm q)]
    rw [cf_congr Real.pi_pos.le (g := fun t => cfBelow (Real.arccos q) t * 1)
      (fun t ht => by rw [(cf_angular_half q ht).2, mul_one])]
    rw [cf_cut_left hr0 hr1 measurable_const h0, intervalIntegral.integral_const]
    simp [smul_eq_mul]

noncomputable def cfRho (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)
noncomputable def cfQ (c d x : ℝ) : ℝ := (c - x * Real.cos d) / (cfRho x * Real.sin d)
noncomputable def cfWidth (c d x : ℝ) : ℝ := 2 * Real.pi - 2 * Real.arccos (cfQ c d x)

lemma cf_rho_cos {t : ℝ} (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) :
    cfRho (Real.cos t) = Real.sin t := by
  unfold cfRho
  rw [← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ)]

lemma cf_rho_pos {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < cfRho x := by
  apply Real.sqrt_pos.2
  nlinarith [mul_pos (by linarith [hx.1] : 0 < 1 + x) (by linarith [hx.2] : 0 < 1 - x)]

lemma cf_width_meas (c d : ℝ) : Measurable (cfWidth c d) := by
  unfold cfWidth cfQ cfRho
  fun_prop

lemma cf_width_norm (c d x : ℝ) : ‖cfWidth c d x‖ ≤ 2 * Real.pi := by
  have h0 := Real.arccos_nonneg (cfQ c d x)
  have hπ := Real.arccos_le_pi (cfQ c d x)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cfWidth c d x by unfold cfWidth; linarith)]
  unfold cfWidth
  linarith

lemma cf_cos_range {Θ : ℝ} (h0 : 0 < Θ) (hπ : Θ < Real.pi) :
    Real.cos Θ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h : Θ ∈ Set.Icc 0 Real.pi := ⟨h0.le, hπ.le⟩
  constructor
  · simpa using Real.strictAntiOn_cos h (show Real.pi ∈ Set.Icc 0 Real.pi from
      ⟨Real.pi_pos.le, le_rfl⟩) hπ
  · simpa using Real.strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from
      ⟨le_rfl, Real.pi_pos.le⟩) h h0

lemma cf_cos_subst (Θ d : ℝ) (h0 : 0 < Θ) (hπ : Θ < Real.pi) :
    (∫ t in (0 : ℝ)..Θ, Real.sin t *
      (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) /
        (Real.sin t * Real.sin d)))) = ∫ x in Real.cos Θ..1, cfWidth (Real.cos Θ) d x := by
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := cfWidth (Real.cos Θ) d) (a := 0) (b := Θ)
    Real.continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x) (by
      rw [min_eq_left h0.le, max_eq_right h0.le]
      intro x hx
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.trans hπ).le))
  rw [Real.cos_zero, intervalIntegral.integral_symm (b := (1 : ℝ))] at hs
  have he : (∫ t in (0 : ℝ)..Θ, cfWidth (Real.cos Θ) d (Real.cos t) * -Real.sin t) =
      -(∫ t in (0 : ℝ)..Θ, Real.sin t * (2 * Real.pi - 2 * Real.arccos
        ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))) := by
    rw [← intervalIntegral.integral_neg]
    refine cf_congr h0.le ?_
    intro t ht
    simp only [cfWidth, cfQ, cf_rho_cos ht.1.le (ht.2.trans hπ).le]
    ring
  simp only [Function.comp_apply] at hs
  rw [he] at hs
  exact neg_injective hs

lemma cf_small (Θ d : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2)
    (hd : 0 < d) (hd' : d < Real.pi) :
    (∫ x in Real.cos Θ..1, cfWidth (Real.cos Θ) d x) ≤ 4 * Real.sin Θ * d := by
  let c := Real.cos Θ
  let s := Real.sin Θ
  have hΘπ : Θ < Real.pi := by linarith [Real.pi_pos]
  have hc : c ∈ Set.Ioo (-1 : ℝ) 1 := cf_cos_range hΘ hΘπ
  have hc0 : 0 ≤ c := by
    dsimp [c]
    rw [← Real.cos_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hΘ.le (by linarith [Real.pi_pos]) hΘ'
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hΘ hΘπ
  have hi := cf_bdd (cf_width_meas c d) (cf_width_norm c d) c 1
  change (∫ x in c..1, cfWidth c d x) ≤ 4 * s * d
  by_cases h : Θ ≤ d
  · calc
      _ ≤ ∫ _ in c..(1 : ℝ), 2 * Real.pi :=
        intervalIntegral.integral_mono_on_of_le_Ioo hc.2.le hi
          (intervalIntegrable_const) (fun x _ => (le_abs_self _).trans (cf_width_norm c d x))
      _ = (1 - c) * (2 * Real.pi) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 4 * s * d := by
        have hb := (div_le_div_iff₀ hs Real.pi_pos).1 (cf_half Θ hΘ hΘ')
        change (1 - c) * Real.pi ≤ 2 * Θ * s at hb
        nlinarith [mul_le_mul_of_nonneg_left h hs.le]
  have hdΘ : d < Θ := lt_of_not_ge h
  have hdₕ : d < Real.pi / 2 := hdΘ.trans_le hΘ'
  let k := Real.cos d
  let u := Real.sin d
  let l := Real.cos (Θ - d)
  let r := c / k
  have hk : 0 < k := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdₕ⟩
  have hku : k ≤ 1 := Real.cos_le_one d
  have hu : 0 < u := Real.sin_pos_of_pos_of_lt_pi hd hd'
  have hus : u ≤ s := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) hΘ' hdΘ.le
  have hck : c ≤ k := Real.cos_le_cos_of_nonneg_of_le_pi hd.le hΘπ.le hdΘ.le
  have hcl : c ≤ l := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hΘπ.le (by linarith)
  have hl1 : l ≤ 1 := Real.cos_le_one _
  have hcr : c ≤ r := (le_div_iff₀ hk).2 (by nlinarith [mul_le_mul_of_nonneg_left hku hc0])
  have hr1 : r ≤ 1 := (div_le_iff₀ hk).2 (by simpa using hck)
  let g : ℝ → ℝ := fun x => cfBelow l x * Real.pi + cfBelow r x * Real.pi
  have gi : IntervalIntegrable g MeasureTheory.volume c 1 := by
    apply cf_bdd (M := 2 * Real.pi)
    · exact ((cf_below_meas l).mul measurable_const).add ((cf_below_meas r).mul measurable_const)
    · intro x
      simp only [g, cfBelow]
      split <;> split <;> simp [Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (add_nonneg Real.pi_pos.le Real.pi_pos.le)] <;>
        linarith [Real.pi_pos]
  have hp : ∀ x ∈ Set.Ioo c 1, cfWidth c d x ≤ g x := by
    intro x hx
    have hdens : 0 < cfRho x * u := mul_pos (cf_rho_pos ⟨hc.1.trans hx.1, hx.2⟩) hu
    by_cases hxL : l ≤ x
    · have ht0 := Real.arccos_nonneg x
      have htπ := Real.arccos_le_pi x
      have hcos := Real.cos_arccos (hc.1.trans hx.1).le hx.2.le
      have ht : Real.arccos x ≤ Θ - d := by
        apply (Real.strictAntiOn_cos.le_iff_ge (show Θ - d ∈ Set.Icc 0 Real.pi from
          ⟨by linarith, by linarith⟩) ⟨ht0, htπ⟩).mp
        rwa [hcos]
      have hs' := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ Real.arccos x + d)
        hΘπ.le (by linarith : Real.arccos x + d ≤ Θ)
      rw [Real.cos_add, hcos, ← cf_rho_cos ht0 htπ, hcos] at hs'
      have hq : cfQ c d x ≤ -1 := (div_le_iff₀ hdens).2 (by dsimp [c, u] at *; linarith)
      simp only [cfWidth, Real.arccos_of_le_neg_one hq, sub_self]
      dsimp [g, cfBelow]
      positivity
    · by_cases hxR : x < r
      · simpa [g, cfBelow, lt_of_not_ge hxL, hxR, two_mul] using
          (le_abs_self (cfWidth c d x)).trans (cf_width_norm c d x)
      · have hxc := (div_le_iff₀ hk).1 (le_of_not_gt hxR : r ≤ x)
        have hq : cfQ c d x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by dsimp [k] at hxc; linarith) hdens.le
        have hb := Real.antitone_arccos hq
        rw [Real.arccos_zero] at hb
        simp only [g, cfBelow, if_pos (lt_of_not_ge hxL), if_neg hxR, one_mul, zero_mul, add_zero, cfWidth]
        linarith
  have hG : (∫ x in c..1, g x) = Real.pi * (l - c + (r - c)) := by
    have hj (v : ℝ) := cf_bdd (f := fun x => cfBelow v x * Real.pi)
      ((cf_below_meas v).mul measurable_const) (M := |Real.pi|)
      (fun x => by
        simp only [norm_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (cf_below_norm v x) (abs_nonneg Real.pi)).trans_eq (one_mul _)) c 1
    dsimp [g]
    rw [intervalIntegral.integral_add (hj l) (hj r)]
    rw [cf_cut_left hcl hl1 measurable_const (M := |Real.pi|) (fun _ => Real.norm_eq_abs _ |>.le),
      cf_cut_left hcr hr1 measurable_const (M := |Real.pi|) (fun _ => Real.norm_eq_abs _ |>.le)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have he : l - c + (r - c) = s * u + (c / k) * (1 - k) ^ 2 := by
    dsimp [l, r, c, s, k, u]
    rw [Real.cos_sub]
    field_simp [show Real.cos d ≠ 0 from hk.ne']
    <;> ring
  have hsq : u ^ 2 + k ^ 2 = 1 := Real.sin_sq_add_cos_sq d
  have htr : s * u + (1 - k) ^ 2 ≤ s * (2 * ((1 - k) / u)) := by
    rw [show s * (2 * ((1 - k) / u)) = (s * (2 * (1 - k))) / u by ring]
    apply (le_div_iff₀ hu).2
    have hu2 : u ^ 2 + (1 - k) ^ 2 = 2 * (1 - k) := by nlinarith only [hsq]
    rw [← hu2]
    nlinarith only [mul_le_mul_of_nonneg_right hus (sq_nonneg (1 - k))]
  have hb : (1 - k) / u ≤ 2 * d / Real.pi := cf_half d hd hdₕ.le
  calc
    _ ≤ ∫ x in c..1, g x := intervalIntegral.integral_mono_on_of_le_Ioo hc.2.le hi gi hp
    _ = Real.pi * (s * u + (c / k) * (1 - k) ^ 2) := by rw [hG, he]
    _ ≤ Real.pi * (s * u + (1 - k) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      exact add_le_add_right (by simpa using mul_le_mul_of_nonneg_right hr1 (sq_nonneg (1-k))) _
    _ ≤ Real.pi * (s * (2 * ((1 - k) / u))) := mul_le_mul_of_nonneg_left htr Real.pi_pos.le
    _ ≤ 4 * s * d := by
      have h'' := (le_div_iff₀ Real.pi_pos).1 hb
      calc
        _ = (2 * s) * (((1 - k) / u) * Real.pi) := by ring
        _ ≤ (2 * s) * (2 * d) := mul_le_mul_of_nonneg_left h'' (by positivity)
        _ = _ := by ring

lemma cf_affine_angular (c a b : ℝ) (hb : 0 < b) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), cfBelow c (a + b * Real.cos φ)) =
      2 * Real.pi - 2 * Real.arccos ((c - a) / b) ∧
    (∫ φ in (0 : ℝ)..(2 * Real.pi), cfAbove c (a + b * Real.cos φ)) =
      2 * Real.arccos ((c - a) / b) := by
  have hl : ∀ φ, cfBelow c (a + b * Real.cos φ) = cfBelow ((c - a) / b) (Real.cos φ) := by
    intro φ
    have he : a + b * Real.cos φ < c ↔ Real.cos φ < (c - a) / b := by
      rw [lt_div_iff₀ hb]
      constructor <;> intro hh <;> linarith only [hh, show a + b * Real.cos φ = Real.cos φ * b + a by ring]
    simp only [cfBelow, he]
  have hr : ∀ φ, cfAbove c (a + b * Real.cos φ) = cfAbove ((c - a) / b) (Real.cos φ) := by
    intro φ
    have he : c < a + b * Real.cos φ ↔ (c - a) / b < Real.cos φ := by
      rw [div_lt_iff₀ hb]
      constructor <;> intro hh <;> linarith only [hh, show a + b * Real.cos φ = Real.cos φ * b + a by ring]
    simp only [cfAbove, he]
  simp_rw [hl, hr]
  exact cf_angular ((c - a) / b)

lemma cf_q_neg (c d x : ℝ) : cfQ (-c) d (-x) = -cfQ c d x := by
  unfold cfQ cfRho
  rw [neg_sq, ← neg_div]
  congr 1
  ring

lemma cf_dot_eq (x d φ : ℝ) (hd : 0 ≤ d) (hd' : d ≤ Real.pi) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot (Real.cos d) x φ =
      x * Real.cos d + (cfRho x * Real.sin d) * Real.cos φ := by
  change Real.cos d * x + cfRho (Real.cos d) * cfRho x * Real.cos φ = _
  rw [cf_rho_cos hd hd']
  ring

lemma cf_reflect (c d : ℝ) (hc : c ∈ Set.Ioo (-1 : ℝ) 1)
    (hd : 0 < d) (hd' : d < Real.pi) :
    (∫ x in c..1, cfWidth c d x) = ∫ x in -c..1, cfWidth (-c) d x := by
  let D := SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot (Real.cos d)
  have hs := SphereLib.Slepian.Internal.TotalVariance.t2_slice_swap
    SphereLib.Slepian.Internal.TotalVariance.t2_arcsine (Real.cos d) (cfAbove c) (cfBelow c)
    (cf_cos_range hd hd') (cf_above_meas c) (cf_below_meas c)
    ⟨1, fun x => ⟨by simpa using cf_above_norm c x, by simpa using cf_below_norm c x⟩⟩
  change (∫ x in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    cfAbove c x * cfBelow c (D x φ)) =
      ∫ x in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        cfAbove c (D x φ) * cfBelow c x at hs
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at hs
  have hM : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), cfBelow c (D x φ)) = cfWidth c d x ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi), cfAbove c (D x φ)) = cfWidth (-c) d (-x) := by
    intro x hx
    simp_rw [D, cf_dot_eq x d _ hd.le hd'.le]
    have h := cf_affine_angular c (x * Real.cos d) (cfRho x * Real.sin d)
      (mul_pos (cf_rho_pos hx) (Real.sin_pos_of_pos_of_lt_pi hd hd'))
    refine ⟨h.1, h.2.trans ?_⟩
    change 2 * Real.arccos (cfQ c d x) = cfWidth (-c) d (-x)
    rw [cfWidth, cf_q_neg, Real.arccos_neg]
    ring
  calc
    _ = ∫ x in (-1 : ℝ)..1, cfAbove c x * cfWidth c d x :=
      (cf_cut_right hc.1.le hc.2.le (cf_width_meas c d) (cf_width_norm c d)).symm
    _ = ∫ x in (-1 : ℝ)..1, cfAbove c x *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), cfBelow c (D x φ)) := by
      refine cf_congr (by norm_num) fun x hx => ?_
      rw [(hM x hx).1]
    _ = ∫ x in (-1 : ℝ)..1, (∫ φ in (0 : ℝ)..(2 * Real.pi), cfAbove c (D x φ)) *
        cfBelow c x := hs
    _ = ∫ x in (-1 : ℝ)..1, cfBelow c x * cfWidth (-c) d (-x) := by
      refine cf_congr (by norm_num) fun x hx => ?_
      rw [(hM x hx).2, mul_comm]
    _ = ∫ x in (-1 : ℝ)..c, cfWidth (-c) d (-x) :=
      cf_cut_left hc.1.le hc.2.le ((cf_width_meas (-c) d).comp continuous_neg.measurable)
        (fun x => cf_width_norm (-c) d (-x))
    _ = _ := by
      have h := intervalIntegral.integral_comp_sub_left (a := (-1 : ℝ)) (b := c)
        (f := cfWidth (-c) d) 0
      simpa only [zero_sub, neg_neg] using h

theorem main : ∀ (Θ d : ℝ), 0 < Θ → Θ < Real.pi → 0 < d → d < Real.pi →
  let A : ℝ → ℝ → ℝ := fun t d =>
    2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))
  2 * Real.pi * ∫ t in (0 : ℝ)..Θ, Real.sin t * A t d ≤ 4 * (2 * Real.pi * Real.sin Θ) * d := by
  intro Θ d hΘ hΘ' hd hd'
  dsimp only
  rw [cf_cos_subst Θ d hΘ hΘ']
  have h : (∫ x in Real.cos Θ..1, cfWidth (Real.cos Θ) d x) ≤ 4 * Real.sin Θ * d := by
    by_cases hh : Θ ≤ Real.pi / 2
    · exact cf_small Θ d hΘ hh hd hd'
    · have he := cf_small (Real.pi - Θ) d (sub_pos.mpr hΘ') (by linarith) hd hd'
      rw [Real.cos_pi_sub, Real.sin_pi_sub] at he
      exact (cf_reflect (Real.cos Θ) d (cf_cos_range hΘ hΘ') hd hd').trans_le he
  calc
    _ ≤ (2 * Real.pi) * (4 * Real.sin Θ * d) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring


end SphereLib.Internal.Crossing.CapStripIntegralBound
