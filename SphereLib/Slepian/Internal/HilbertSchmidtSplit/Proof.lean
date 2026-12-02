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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance
import SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble

/-! The proof of `HilbertSchmidtSplit`. -/

namespace SphereLib.Slepian.Internal.HilbertSchmidtSplit.Proof

-- helper lemmas for HSSPLIT_whole (development file)

lemma int_t_sub (a b γ : ℝ) :
    (∫ t in a..b, (t - γ)) = ((b - γ) ^ 2 - (a - γ) ^ 2) / 2 := by
  have hsub : (∫ t in a..b, (t - γ)) = (∫ t in a..b, t) - ∫ t in a..b, γ :=
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b)
  have h1 : (∫ t in a..b, t) = (b ^ 2 - a ^ 2) / 2 := _root_.integral_id
  have h2 : (∫ t in a..b, γ) = (b - a) * γ := by
    rw [intervalIntegral.integral_const]
    simp
  rw [hsub, h1, h2]
  ring

lemma ite_one_integrable (σ a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ => if s < σ then (1:ℝ) else 0) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine MeasureTheory.Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) ?_ (M := 1) ?_
  · exact (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with s
    by_cases h : s < σ <;> simp [h, Real.norm_eq_abs]

lemma inner_ite_eq (Θ d t k : ℝ) (hd : 0 ≤ d) :
    (∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0)) = min d (max 0 (t + 1 / k - Θ)) := by
  set σ : ℝ := t + 1 / k with hσ
  have hI : IntervalIntegrable (fun s : ℝ => if s < σ then (1:ℝ) else 0)
      MeasureTheory.volume Θ (Θ + d) :=
    ite_one_integrable σ Θ (Θ + d) (by linarith)
  rcases le_or_gt σ Θ with hσΘ | hΘσ
  · have hz : Set.EqOn (fun s : ℝ => if s < σ then (1:ℝ) else 0) (fun _ => (0:ℝ))
        (Set.Ioo Θ (Θ + d)) := by
      intro s hs
      show (if s < σ then (1:ℝ) else 0) = 0
      have hs1 : Θ < s := (Set.mem_Ioo.mp hs).1
      rw [if_neg (not_lt.mpr (le_trans hσΘ (le_of_lt hs1)))]
    rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith : Θ ≤ Θ + d) hz,
      intervalIntegral.integral_zero]
    rw [max_eq_left (by linarith : σ - Θ ≤ 0), min_eq_right hd]
  · have hm1 : Θ ≤ min σ (Θ + d) := le_min (le_of_lt hΘσ) (by linarith)
    have hm2 : min σ (Θ + d) ≤ Θ + d := min_le_right _ _
    have hI1 : IntervalIntegrable (fun s : ℝ => if s < σ then (1:ℝ) else 0)
        MeasureTheory.volume Θ (min σ (Θ + d)) :=
      ite_one_integrable σ Θ (min σ (Θ + d)) hm1
    have hI2 : IntervalIntegrable (fun s : ℝ => if s < σ then (1:ℝ) else 0)
        MeasureTheory.volume (min σ (Θ + d)) (Θ + d) :=
      ite_one_integrable σ (min σ (Θ + d)) (Θ + d) hm2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := Θ) (b := min σ (Θ + d)) (c := Θ + d) hI1 hI2
    have h1 : (∫ s in Θ..min σ (Θ + d), (if s < σ then (1:ℝ) else 0))
        = min σ (Θ + d) - Θ := by
      have he : Set.EqOn (fun s : ℝ => if s < σ then (1:ℝ) else 0) (fun _ => (1:ℝ))
          (Set.Ioo Θ (min σ (Θ + d))) := by
        intro s hs
        show (if s < σ then (1:ℝ) else 0) = 1
        have hs1 : s < min σ (Θ + d) := (Set.mem_Ioo.mp hs).2
        rw [if_pos (lt_of_lt_of_le hs1 (min_le_left _ _))]
      rw [intervalIntegral.integral_congr_Ioo_of_le hm1 he, intervalIntegral.integral_const]
      simp
    have h2 : (∫ s in min σ (Θ + d)..(Θ + d), (if s < σ then (1:ℝ) else 0)) = 0 := by
      have he : Set.EqOn (fun s : ℝ => if s < σ then (1:ℝ) else 0) (fun _ => (0:ℝ))
          (Set.Ioo (min σ (Θ + d)) (Θ + d)) := by
        intro s hs
        show (if s < σ then (1:ℝ) else 0) = 0
        have hs1 : min σ (Θ + d) < s := (Set.mem_Ioo.mp hs).1
        have hs2 : s < Θ + d := (Set.mem_Ioo.mp hs).2
        have hmin : σ ≤ s := by
          rcases le_or_gt σ (Θ + d) with h | h
          · rw [min_eq_left h] at hs1
            exact le_of_lt hs1
          · rw [min_eq_right (le_of_lt h)] at hs1
            linarith
        rw [if_neg (not_lt.mpr hmin)]
      rw [intervalIntegral.integral_congr_Ioo_of_le hm2 he, intervalIntegral.integral_zero]
    rw [← hsplit, h1, h2, add_zero]
    have h3 : min σ (Θ + d) - Θ = min d (σ - Θ) := by
      rcases le_or_gt σ (Θ + d) with h | h
      · rw [min_eq_left h, min_eq_right (by linarith)]
      · rw [min_eq_right (le_of_lt h), min_eq_left (by linarith)]
        ring
    rw [h3, max_eq_right (by linarith : 0 ≤ σ - Θ)]

lemma pos_part_int_le (Θ d k : ℝ) (hd : 0 < d) (hk : 0 < k) :
    (∫ t in (Θ - d)..Θ, max 0 (t + 1 / k - Θ)) ≤ 1 / (2 * k ^ 2) := by
  have hshift : (fun t : ℝ => t + 1 / k - Θ) = (fun t : ℝ => t - (Θ - 1 / k)) := by
    funext t
    ring
  have hsq : ((1 / k : ℝ) ^ 2) / 2 = 1 / (2 * k ^ 2) := by
    field_simp [hk.ne']
  rcases le_or_gt d (1 / k) with hd_le | hd_gt
  · have he : Set.EqOn (fun t : ℝ => max 0 (t + 1 / k - Θ)) (fun t : ℝ => t + 1 / k - Θ)
        (Set.Ioo (Θ - d) Θ) := by
      intro t ht
      show max 0 (t + 1 / k - Θ) = t + 1 / k - Θ
      have ht1 : Θ - d < t := (Set.mem_Ioo.mp ht).1
      have h2 : 0 ≤ t + 1 / k - Θ := by linarith
      rw [max_eq_right h2]
    have h1 : (∫ t in (Θ - d)..Θ, max 0 (t + 1 / k - Θ)) = (∫ t in (Θ - d)..Θ, t + 1 / k - Θ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by linarith : Θ - d ≤ Θ) he
    rw [h1, hshift, int_t_sub (Θ - d) Θ (Θ - 1 / k)]
    have h4 : Θ - (Θ - 1 / k) = 1 / k := by ring
    have h5 : Θ - d - (Θ - 1 / k) = 1 / k - d := by ring
    rw [h4, h5]
    calc ((1 / k : ℝ) ^ 2 - (1 / k - d) ^ 2) / 2 ≤ ((1 / k : ℝ) ^ 2 - 0) / 2 := by
          nlinarith [sq_nonneg (1 / k - d)]
        _ = (1 / k : ℝ) ^ 2 / 2 := by ring
        _ = 1 / (2 * k ^ 2) := hsq
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := Θ - d) (b := Θ - 1 / k) (c := Θ)
      (f := fun t : ℝ => max 0 (t + 1 / k - Θ))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1 : (∫ t in (Θ - d)..(Θ - 1 / k), max 0 (t + 1 / k - Θ)) = 0 := by
      have he : Set.EqOn (fun t : ℝ => max 0 (t + 1 / k - Θ)) (fun _ => (0:ℝ))
          (Set.Ioo (Θ - d) (Θ - 1 / k)) := by
        intro t ht
        show max 0 (t + 1 / k - Θ) = 0
        have ht1 : t < Θ - 1 / k := (Set.mem_Ioo.mp ht).2
        have h2 : t + 1 / k - Θ < 0 := by linarith
        rw [max_eq_left (le_of_lt h2)]
      rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) he,
        intervalIntegral.integral_zero]
    have h2 : (∫ t in (Θ - 1 / k)..Θ, max 0 (t + 1 / k - Θ)) = (1 / k) ^ 2 / 2 := by
      have he : Set.EqOn (fun t : ℝ => max 0 (t + 1 / k - Θ)) (fun t : ℝ => t + 1 / k - Θ)
          (Set.Ioo (Θ - 1 / k) Θ) := by
        intro t ht
        show max 0 (t + 1 / k - Θ) = t + 1 / k - Θ
        have ht1 : Θ - 1 / k < t := (Set.mem_Ioo.mp ht).1
        have h2 : 0 ≤ t + 1 / k - Θ := by linarith
        rw [max_eq_right h2]
      have h3 : (∫ t in (Θ - 1 / k)..Θ, max 0 (t + 1 / k - Θ))
          = (∫ t in (Θ - 1 / k)..Θ, t + 1 / k - Θ) :=
        intervalIntegral.integral_congr_Ioo_of_le (by
          have hpos : 0 ≤ 1 / k := by positivity
          linarith) he
      rw [h3, hshift, int_t_sub (Θ - 1 / k) Θ (Θ - 1 / k)]
      have h5 : Θ - (Θ - 1 / k) = 1 / k := by ring
      have h6 : Θ - 1 / k - (Θ - 1 / k) = (0:ℝ) := by ring
      rw [h5, h6]
      ring
    rw [← hsplit, h1, h2, zero_add, hsq]

lemma strip_le (Θ d k : ℝ) (hd : 0 < d) (hk : 0 < k) :
    (∫ t in (Θ - d)..Θ, ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0)) ≤ 1 / (2 * k ^ 2) := by
  have hinner : ∀ t : ℝ, (∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0))
      = min d (max 0 (t + 1 / k - Θ)) := fun t => inner_ite_eq Θ d t k (le_of_lt hd)
  have hL : IntervalIntegrable
      (fun t : ℝ => ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0))
      MeasureTheory.volume (Θ - d) Θ := by
    have heq : (fun t : ℝ => ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0))
        = fun t : ℝ => min d (max 0 (t + 1 / k - Θ)) := by
      funext t
      exact hinner t
    rw [heq]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hR : IntervalIntegrable (fun t : ℝ => max 0 (t + 1 / k - Θ))
      MeasureTheory.volume (Θ - d) Θ :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono : (∫ t in (Θ - d)..Θ, ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0))
      ≤ ∫ t in (Θ - d)..Θ, max 0 (t + 1 / k - Θ) := by
    refine intervalIntegral.integral_mono_on (by linarith : Θ - d ≤ Θ) hL hR ?_
    intro t _ht
    rw [hinner t]
    exact min_le_right _ _
  exact le_trans hmono (pos_part_int_le Θ d k hd hk)

lemma bridge_gen (f : ℝ → ℝ → ℝ) (s t : Set ℝ) (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hs : s =ᵐ[MeasureTheory.volume] Set.Ioc a b)
    (ht : t =ᵐ[MeasureTheory.volume] Set.Ioc c d)
    (hf : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (s ×ˢ t)
      MeasureTheory.volume) :
    ∫ p in s ×ˢ t, f p.1 p.2 = ∫ x in a..b, ∫ y in c..d, f x y := by
  have hFub : (∫ p in s ×ˢ t, f p.1 p.2) = ∫ x in s, ∫ y in t, f x y :=
    MeasureTheory.setIntegral_prod (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
      (fun p : ℝ × ℝ => f p.1 p.2) hf
  rw [hFub]
  have hin : ∀ x : ℝ, (∫ y in t, f x y) = ∫ y in c..d, f x y := by
    intro x
    have e : (∫ y in t, f x y) = ∫ y in Set.Ioc c d, f x y := by
      rw [MeasureTheory.Measure.restrict_congr_set ht]
    rw [e]
    exact (intervalIntegral.integral_of_le hcd).symm
  simp_rw [hin]
  have e : (∫ x in s, ∫ y in c..d, f x y) = ∫ x in Set.Ioc a b, ∫ y in c..d, f x y := by
    rw [MeasureTheory.Measure.restrict_congr_set hs]
  rw [e]
  exact (intervalIntegral.integral_of_le hab).symm

lemma abs_sinc_le (x : ℝ) : |Real.sinc x| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    simp [Real.sinc]
  · have hs : Real.sinc x = Real.sin x / x := by
      simp [Real.sinc, hx]
    rw [hs]
    have h1 : |Real.sin x / x| = |Real.sin x| / |x| := abs_div _ _
    rw [h1]
    have h2 : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
    have h3 : |x| ≠ 0 := abs_ne_zero.mpr hx
    have h4 : |x| / |x| = 1 := div_self h3
    have h5 : |Real.sin x| / |x| ≤ |x| / |x| :=
      div_le_div_of_nonneg_right h2 (abs_nonneg x)
    rw [h4] at h5
    exact h5
lemma model_abs_le (k Bq : ℝ) (q : ℝ → ℝ) (t s : ℝ) (hk : 0 ≤ k) (hBq : 0 < Bq)
    (hqt1 : 1 / Bq ≤ q t) (hqt2 : q t ≤ Bq) (hqs1 : 1 / Bq ≤ q s) (hqs2 : q s ≤ Bq) :
    |SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s| ≤ Bq * k / Real.pi := by
  have hqt0 : 0 ≤ q t := le_of_lt (lt_of_lt_of_le (one_div_pos.mpr hBq) hqt1)
  have hqs0 : 0 ≤ q s := le_of_lt (lt_of_lt_of_le (one_div_pos.mpr hBq) hqs1)
  have hsq : Real.sqrt (q t * q s) ≤ Bq := by
    have h : q t * q s ≤ Bq * Bq := mul_le_mul hqt2 hqs2 hqs0 (le_of_lt hBq)
    have h2 : Real.sqrt (q t * q s) ≤ Real.sqrt (Bq * Bq) := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_mul_self (le_of_lt hBq)] at h2
  have hsinc : |Real.sinc (k * ∫ w in t..s, q w)| ≤ 1 := abs_sinc_le _
  have hkk : 0 ≤ k / Real.pi := div_nonneg hk (le_of_lt Real.pi_pos)
  show |Real.sqrt (q t * q s) * (k / Real.pi) * Real.sinc (k * ∫ w in t..s, q w)|
      ≤ Bq * k / Real.pi
  have habs : |Real.sqrt (q t * q s) * (k / Real.pi) * Real.sinc (k * ∫ w in t..s, q w)|
      = Real.sqrt (q t * q s) * (k / Real.pi) * |Real.sinc (k * ∫ w in t..s, q w)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (q t * q s)), abs_of_nonneg hkk]
  rw [habs]
  calc Real.sqrt (q t * q s) * (k / Real.pi) * |Real.sinc (k * ∫ w in t..s, q w)|
      ≤ Real.sqrt (q t * q s) * (k / Real.pi) * 1 :=
        mul_le_mul_of_nonneg_left hsinc (mul_nonneg (Real.sqrt_nonneg (q t * q s)) hkk)
    _ = Real.sqrt (q t * q s) * (k / Real.pi) := by ring
    _ ≤ Bq * (k / Real.pi) := mul_le_mul_of_nonneg_right hsq hkk
    _ = Bq * k / Real.pi := by ring

lemma box_vol (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    MeasureTheory.volume.real ((Set.Ico a b) ×ˢ (Set.Ioc c d)) = (b - a) * (d - c) := by
  show (MeasureTheory.volume ((Set.Ico a b) ×ˢ (Set.Ioc c d))).toReal = (b - a) * (d - c)
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

lemma ite_pair_integrable (κ : ℝ) (S : Set (ℝ × ℝ)) (hS : MeasureTheory.volume S ≠ ⊤) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => if p.2 < p.1 + 1 / κ then (1:ℝ) else 0) S MeasureTheory.volume := by
  refine MeasureTheory.Measure.integrableOn_of_bounded hS ?_ (M := 1) ?_
  · exact (Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))
      measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with p
    split_ifs <;> simp [Real.norm_eq_abs]

lemma ite_pair_bdd_integrable (κ c : ℝ) (S : Set (ℝ × ℝ)) (hS : MeasureTheory.volume S ≠ ⊤) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => c * (if p.2 < p.1 + 1 / κ then (1:ℝ) else 0)) S MeasureTheory.volume := by
  refine MeasureTheory.Measure.integrableOn_of_bounded hS ?_ (M := |c|) ?_
  · exact (measurable_const.mul
      (Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))
      measurable_const measurable_const)).aestronglyMeasurable
  · filter_upwards with p
    split_ifs <;> simp [Real.norm_eq_abs, abs_mul]

theorem hssplit_setup (Θ δ : ℝ) (hΘ : 0 < Θ) (hΘpi : Θ ≤ Real.pi / 2)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ d : ℝ, 0 < d ∧ d < Θ ∧ Θ + d < Real.pi ∧
      ∃ Bq : ℝ, 1 ≤ Bq ∧
        (∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
          ∀ t ∈ Set.Icc (Θ - d) (Θ + d),
            1 / Bq ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t ∧
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t ≤ Bq) ∧
        ∃ Bf : ℝ, 0 < Bf ∧
          (∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
            |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
                (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) 0 Θ Θ Real.pi -
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
                (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) (Θ - d) Θ Θ (Θ + d)| ≤ Bf) ∧
          ∃ Bc : ℝ, 0 < Bc ∧ SphereLib.Slepian.Internal.BulkVariance.Defs.t3core Θ δ d Bc ∧
            ∃ Bs : ℝ, 0 < Bs ∧ SphereLib.Slepian.Internal.BulkVariance.Defs.t3shell Θ δ d Bs := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'p : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'l : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨d, hdgood⟩ := SphereLib.Slepian.Internal.BulkVariance.t3_choose_collar Θ δ' hΘ hΘpi hδ'p hδ'l
  have hreg := SphereLib.Slepian.Internal.BulkVariance.t3_collar_regularity Θ δ' d hΘ hΘpi hδ'p hδ'l hdgood
  have hinit := SphereLib.Slepian.Internal.BulkVariance.t3_equator_stirling
    SphereLib.Slepian.Internal.BulkVariance.t3_equator_values
    SphereLib.Slepian.Internal.BulkVariance.t3_binomial_rate Θ δ' hΘ hΘpi hδ'p hδ'l
  have hresid := SphereLib.Slepian.Internal.BulkVariance.t3_wkb_residual Θ δ' d hΘpi hdgood.1 hreg
  have hwkb := SphereLib.Slepian.Internal.BulkVariance.t3_wkb_energy
    (SphereLib.Slepian.Internal.BulkVariance.t3_angular_equation
      (SphereLib.Slepian.Internal.BulkVariance.t3_differentiate_ode
        SphereLib.Slepian.Internal.BulkVariance.t3_polynomial_ode))
    Θ δ' d hΘ hΘpi hδ'p hδ'l hdgood hreg hinit hresid
  have hgap := SphereLib.Slepian.Internal.BulkVariance.t3_adjacent_phase Θ δ' d hΘ hΘpi hδ'p hδ'l hdgood hreg
  have hcd := SphereLib.Slepian.Internal.BulkVariance.t3_cd_telescope
    (SphereLib.Slepian.Internal.BulkVariance.t3_three_term
      SphereLib.Slepian.Internal.BulkVariance.t3_orthogonality)
  have hcore := SphereLib.Slepian.Internal.BulkVariance.t3_kernel_core hcd
    SphereLib.Slepian.Internal.BulkVariance.t3_kernel_continuous Θ δ' d hΘ hΘpi hδ'p hδ'l hdgood hwkb
  have hshell := SphereLib.Slepian.Internal.BulkVariance.t3_kernel_shell hcd Θ δ' d hΘ hΘpi hδ'p hδ'l hdgood hreg hwkb hgap
  obtain ⟨Breg, hBreg, hregBulk⟩ := hreg
  obtain ⟨Bcore, hBcore, hcoreBulk⟩ := hcore
  obtain ⟨Bs, hBs, hshellBulk⟩ := hshell
  obtain ⟨Bf, hBf, hfar⟩ := SphereLib.Slepian.Internal.BulkVariance.t3_kernel_far hcd
    SphereLib.Slepian.Internal.BulkVariance.t3_orthogonality
    SphereLib.Slepian.Internal.BulkVariance.t3_kernel_continuous Θ δ' d hΘ hΘpi hδ'p hδ'l hdgood
  have hdpos : 0 < d := hdgood.1
  have hdtheta : d < Θ := by linarith [hdgood.2.1]
  have hdpi : Θ + d < Real.pi := by linarith [hdgood.2.2.1, hΘpi]
  have hbulk00 : SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ' 0 0 := by
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk]
    rw [Nat.cast_zero, mul_zero]
  have hThetaJ : Θ ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    change Θ - d ≤ Θ ∧ Θ ≤ Real.pi / 2 + d
    constructor <;> linarith
  have hreg00 := hregBulk 0 0 0 hbulk00 (Or.inl rfl) Θ hThetaJ
  have hq00 : SphereLib.Slepian.Internal.BulkVariance.Defs.t3q 0 0 Θ = 1 := by
    simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3q, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
  have hBreg1 : 1 ≤ Breg := by
    have h2 := hreg00.2.2.1
    rw [hq00] at h2
    exact h2
  have hsin : 0 < Real.sin Θ := by
    apply Real.sin_pos_of_pos_of_lt_pi hΘ
    linarith [Real.pi_pos, hΘpi]
  have hbulk_mono {L m : ℕ} (hbulk : SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m) :
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ' L m := by
    change (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) at hbulk
    change (m : ℝ) ≤ (1 - δ') * Real.sin Θ * (L : ℝ)
    have hcoeff : 1 - δ ≤ 1 - δ' := by
      dsimp [δ']
      exact sub_le_sub_left (min_le_left δ (1 / 2)) 1
    calc
      (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) := hbulk
      _ ≤ (1 - δ') * Real.sin Θ * (L : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (L : ℝ))
        exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt hsin)
  have hqbounds : ∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
      ∀ t ∈ Set.Icc (Θ - d) (Θ + d),
        1 / Breg ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t ∧
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t ≤ Breg := by
    intro L m hbulk t ht
    have hbulk' := hbulk_mono hbulk
    have htJ : t ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d
      exact ⟨ht.1, le_trans ht.2 (by linarith [hΘpi])⟩
    have hr := hregBulk L m L hbulk' (Or.inl rfl) t htJ
    exact ⟨hr.2.1, hr.2.2.1⟩
  refine ⟨d, hdpos, hdtheta, hdpi, Breg, hBreg1, hqbounds, Bf, hBf, ?_, Bcore, hBcore, ?_, Bs, hBs, ?_⟩
  · intro L m hbulk
    exact hfar L m (hbulk_mono hbulk)
  · intro L m hbulk
    exact hcoreBulk L m (hbulk_mono hbulk)
  · intro L m hbulk t ht s hs hsep
    exact hshellBulk L m (hbulk_mono hbulk) t ht s hs hsep

lemma hssplit_bound (Θ δ d Bq Bf Bc Bs : ℝ)
    (hd : 0 < d) (hdΘ : d < Θ) (hdpi : Θ + d < Real.pi)
    (hBq : 1 ≤ Bq)
    (hq : ∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
      ∀ t ∈ Set.Icc (Θ - d) (Θ + d),
        1 / Bq ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t ∧
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t ≤ Bq)
    (hfar : ∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) 0 Θ Θ Real.pi -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) (Θ - d) Θ Θ (Θ + d)| ≤ Bf)
    (hcore : SphereLib.Slepian.Internal.BulkVariance.Defs.t3core Θ δ d Bc)
    (hshell : SphereLib.Slepian.Internal.BulkVariance.Defs.t3shell Θ δ d Bs) :
    ∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
      SphereLib.Analysis.hsNormSq (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi)
        (fun t s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s -
          if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3model (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) t s
          else 0) ≤
      Bf + Bs ^ 2 * d ^ 2 + (Bc + Bq / Real.pi) ^ 2 / 2 := by
  intro L m hbulk
  set k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L with hk
  set MOD : ℝ → ℝ → ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3model
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) with hMODdef
  set K : ℝ → ℝ → ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m with hKdef
  set GF : ℝ → ℝ → ℝ := fun t s => K t s -
      (if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then MOD t s else 0) with hGFdef
  set R : Set (ℝ × ℝ) := Set.Ioo 0 Θ ×ˢ Set.Ioo Θ Real.pi with hRdef
  set T : Set (ℝ × ℝ) := Set.Ico (Θ - d) Θ ×ˢ Set.Ioc Θ (Θ + d) with hTdef
  have hkpos : 0 < k := by
    rw [hk]
    show (0:ℝ) < (L : ℝ) + 1 / 2
    positivity
  have hkne : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L ≠ 0 := by
    rw [← hk]
    exact ne_of_gt hkpos
  have hKcont : Continuous (Function.uncurry K) := by
    rw [hKdef]
    exact SphereLib.Slepian.Internal.BulkVariance.t3_kernel_continuous L m
  have bK : ∀ t s : ℝ, t ∈ Set.Icc (Θ - d) Θ → s ∈ Set.Icc Θ (Θ + d) → |K t s| ≤ Bc * k := by
    intro t s ht hs
    rw [hKdef, hk]
    exact hcore L m hbulk t ht s hs
  have bM : ∀ t s : ℝ, t ∈ Set.Icc (Θ - d) Θ → s ∈ Set.Icc Θ (Θ + d) →
      |MOD t s| ≤ Bq * k / Real.pi := by
    intro t s ht hs
    have hts : t ∈ Set.Icc (Θ - d) (Θ + d) := ⟨ht.1, by linarith [ht.2]⟩
    have hss : s ∈ Set.Icc (Θ - d) (Θ + d) := ⟨by linarith [hs.1], hs.2⟩
    have e := model_abs_le (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) Bq
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) t s
      (by rw [← hk]; exact le_of_lt hkpos) (by linarith [hBq])
      (hq L m hbulk t hts).1 (hq L m hbulk t hts).2
      (hq L m hbulk s hss).1 (hq L m hbulk s hss).2
    rw [hMODdef, hk]
    exact e
  have bKM : ∀ t s : ℝ, t ∈ Set.Icc (Θ - d) Θ → s ∈ Set.Icc Θ (Θ + d) →
      |K t s - MOD t s| ≤ (Bc + Bq / Real.pi) * k := by
    intro t s ht hs
    have e1 := bK t s ht hs
    have e2 := bM t s ht hs
    calc |K t s - MOD t s| ≤ |K t s - 0| + |0 - MOD t s| := abs_sub_le _ 0 _
      _ = |K t s| + |MOD t s| := by rw [sub_zero, zero_sub, abs_neg]
      _ ≤ Bc * k + Bq * k / Real.pi := add_le_add e1 e2
      _ = (Bc + Bq / Real.pi) * k := by ring
  have bS : ∀ t s : ℝ, t ∈ Set.Icc (Θ - d) Θ → s ∈ Set.Icc Θ (Θ + d) → 1 / k ≤ s - t →
      |K t s - MOD t s| ≤ Bs := by
    intro t s ht hs hsep
    rw [hk] at hsep
    rw [hKdef, hMODdef]
    exact hshell L m hbulk t ht s hs hsep
  have hqcont : ContinuousOn (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)
      (Set.Icc (Θ - d) (Θ + d)) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have hsint : Real.sin t ≠ 0 := by
      have h1 : (0:ℝ) < t := lt_of_lt_of_le (by linarith : (0:ℝ) < Θ - d) (Set.mem_Icc.mp ht).1
      have h2 : t < Real.pi := lt_of_le_of_lt (Set.mem_Icc.mp ht).2 hdpi
      exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    have hden : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * Real.sin t ≠ 0 :=
      mul_ne_zero hkne hsint
    have h1 : ContinuousAt (fun t : ℝ => Real.sin t) t := Real.continuous_sin.continuousAt
    have h2 : ContinuousAt (fun t : ℝ =>
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * Real.sin t) t :=
      ContinuousAt.mul continuousAt_const h1
    have h3 : ContinuousAt (fun t : ℝ =>
        ((m : ℝ) / (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * Real.sin t))) t :=
      ContinuousAt.div continuousAt_const h2 hden
    have h4 : ContinuousAt (fun t : ℝ =>
        (((m : ℝ) / (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * Real.sin t)) ^ 2)) t :=
      h3.pow 2
    have h5 : ContinuousAt (fun t : ℝ =>
        1 - ((m : ℝ) / (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * Real.sin t)) ^ 2) t :=
      continuousAt_const.sub h4
    exact Real.continuous_sqrt.continuousAt.comp h5
  obtain ⟨Mext, hMext, hMeq⟩ :=
    SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble.ce_model_continuous_extension
      (a := Θ - d) (b := Θ + d)
      (k := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)
      (q := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)
      (by linarith) hqcont
  set GF2 : ℝ → ℝ → ℝ := fun t s => K t s -
      (if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then Mext t s else 0) with hGF2def
  have hGFeq : ∀ t s : ℝ, GF t s = GF2 t s := by
    intro t s
    show (K t s - (if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then MOD t s else 0))
        = (K t s - (if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then Mext t s else 0))
    by_cases h : t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d)
    · rw [if_pos h, if_pos h]
      have hts : t ≤ s := by linarith [h.1.2, h.2.1]
      have hm : Mext t s = MOD t s := by
        rw [hMODdef]
        refine hMeq t s ?_ ?_ hts
        · exact ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
        · exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
      rw [hm]
    · rw [if_neg h, if_neg h]
  have hRmeas : MeasurableSet R := by
    rw [hRdef]
    exact MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo
  have hTmeas : MeasurableSet T := by
    rw [hTdef]
    exact MeasurableSet.prod measurableSet_Ico measurableSet_Ioc
  have hGF2meas : Measurable (Function.uncurry GF2) := by
    rw [hGF2def]
    show Measurable (fun p : ℝ × ℝ => K p.1 p.2 -
      (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d) then Mext p.1 p.2 else 0))
    have hs : MeasurableSet
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)} := by
      show MeasurableSet (Set.Icc (Θ - d) Θ ×ˢ Set.Icc Θ (Θ + d))
      exact MeasurableSet.prod measurableSet_Icc measurableSet_Icc
    exact Measurable.sub hKcont.measurable
      (Measurable.ite hs hMext.measurable measurable_const)
  have hKbd : ∃ B : ℝ, ∀ p : ℝ × ℝ, p ∈ Set.Icc 0 Θ ×ˢ Set.Icc Θ Real.pi → |K p.1 p.2| ≤ B := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc 0 Θ ×ˢ Set.Icc Θ Real.pi) :=
      hKcont.continuousOn
    have hcp : IsCompact (Set.Icc 0 Θ ×ˢ Set.Icc Θ Real.pi) :=
      IsCompact.prod isCompact_Icc isCompact_Icc
    obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn hcp hc
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    rwa [Real.norm_eq_abs] at h1
  have hMbd : ∃ B : ℝ, ∀ p : ℝ × ℝ, p ∈ Set.Icc 0 Θ ×ˢ Set.Icc Θ Real.pi → |Mext p.1 p.2| ≤ B := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => Mext p.1 p.2) (Set.Icc 0 Θ ×ˢ Set.Icc Θ Real.pi) :=
      hMext.continuousOn
    have hcp : IsCompact (Set.Icc 0 Θ ×ˢ Set.Icc Θ Real.pi) :=
      IsCompact.prod isCompact_Icc isCompact_Icc
    obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn hcp hc
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    rwa [Real.norm_eq_abs] at h1
  have hRfin : MeasureTheory.volume R ≠ ⊤ := by
    rw [hRdef, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hTR : T ⊆ R := by
    intro p hp
    have hp1 : p.1 ∈ Set.Ico (Θ - d) Θ := (Set.mem_prod.mp hp).1
    have hp2 : p.2 ∈ Set.Ioc Θ (Θ + d) := (Set.mem_prod.mp hp).2
    refine Set.mem_prod.mpr ⟨?_, ?_⟩
    · exact Set.mem_Ioo.mpr ⟨by linarith [hp1.1], hp1.2⟩
    · exact Set.mem_Ioo.mpr ⟨hp2.1, by linarith [hp2.2]⟩
  have hTfin : MeasureTheory.volume T ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hTR) hRfin.lt_top)
  have hbox : ∀ p : ℝ × ℝ, p ∈ R → p ∈ Set.Icc 0 Θ ×ˢ Set.Icc Θ Real.pi := by
    intro p hp
    rw [hRdef] at hp
    refine Set.mem_prod.mpr ⟨?_, ?_⟩
    · exact Set.mem_Icc.mpr ⟨le_of_lt (Set.mem_prod.mp hp).1.1, le_of_lt (Set.mem_prod.mp hp).1.2⟩
    · exact Set.mem_Icc.mpr ⟨le_of_lt (Set.mem_prod.mp hp).2.1, le_of_lt (Set.mem_prod.mp hp).2.2⟩
  set BK : ℝ := Classical.choose hKbd with hBK
  set BM : ℝ := Classical.choose hMbd with hBM
  have hGF2bd : ∀ p : ℝ × ℝ, p ∈ R → |GF2 p.1 p.2| ≤ BK + BM := by
    intro p hp
    have hpbox := hbox p hp
    have hk1 : |K p.1 p.2| ≤ BK := by rw [hBK]; exact Classical.choose_spec hKbd p hpbox
    have hm1 : |Mext p.1 p.2| ≤ BM := by rw [hBM]; exact Classical.choose_spec hMbd p hpbox
    show |K p.1 p.2 - (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d) then Mext p.1 p.2 else 0)|
        ≤ BK + BM
    by_cases h : p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)
    · rw [if_pos h]
      calc |K p.1 p.2 - Mext p.1 p.2| ≤ |K p.1 p.2 - 0| + |0 - Mext p.1 p.2| := abs_sub_le _ 0 _
        _ = |K p.1 p.2| + |Mext p.1 p.2| := by rw [sub_zero, zero_sub, abs_neg]
        _ ≤ BK + BM := add_le_add hk1 hm1
    · rw [if_neg h, sub_zero]
      exact le_trans hk1 (by linarith [hm1, abs_nonneg (Mext p.1 p.2)])
  have hGF2sqbd : ∀ p : ℝ × ℝ, p ∈ R → |GF2 p.1 p.2 ^ 2| ≤ (BK + BM) ^ 2 := by
    intro p hp
    have h1 := hGF2bd p hp
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have intGF2 : ∀ (S : Set (ℝ × ℝ)) (hS : S ⊆ R) (hSmeas : MeasurableSet S),
      MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => GF2 p.1 p.2 ^ 2) S MeasureTheory.volume := by
    intro S hS hSmeas
    have hfin : MeasureTheory.volume S ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hS) hRfin.lt_top)
    refine MeasureTheory.Measure.integrableOn_of_bounded hfin ?_ (M := (BK + BM) ^ 2) ?_
    · exact (hGF2meas.pow_const 2).aestronglyMeasurable
    · refine MeasureTheory.ae_restrict_of_forall_mem hSmeas ?_
      intro p hp
      exact hGF2sqbd p (hS hp)
  have intKR : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) R
      MeasureTheory.volume := by
    refine MeasureTheory.Measure.integrableOn_of_bounded hRfin ?_ (M := BK ^ 2) ?_
    · exact (hKcont.measurable.pow_const 2).aestronglyMeasurable
    · refine MeasureTheory.ae_restrict_of_forall_mem hRmeas ?_
      intro p hp
      have h1 : |K p.1 p.2| ≤ BK := by
        rw [hBK]
        exact Classical.choose_spec hKbd p (hbox p hp)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have intKT : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) T
      MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.mono_set intKR hTR
  have hRdiff : MeasurableSet (R \ T) := hRmeas.diff hTmeas
  have houtEq : Set.EqOn (fun p : ℝ × ℝ => GF2 p.1 p.2 ^ 2)
      (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (R \ T) := by
    intro p hp
    have hpR : p ∈ R := ((Set.mem_sdiff p).mp hp).1
    have hpT : p ∉ T := ((Set.mem_sdiff p).mp hp).2
    have hnot : ¬(p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)) := by
      rintro ⟨h1, h2⟩
      apply hpT
      have h1' : p.1 ∈ Set.Ico (Θ - d) Θ := ⟨h1.1, by
        rw [hRdef] at hpR
        exact (Set.mem_prod.mp hpR).1.2⟩
      have h2' : p.2 ∈ Set.Ioc Θ (Θ + d) := ⟨by
        rw [hRdef] at hpR
        exact (Set.mem_prod.mp hpR).2.1, h2.2⟩
      rw [hTdef]
      exact Set.mem_prod.mpr ⟨h1', h2'⟩
    show (K p.1 p.2 - (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d) then Mext p.1 p.2 else 0)) ^ 2
        = K p.1 p.2 ^ 2
    rw [if_neg hnot, sub_zero]
  have hinEq : Set.EqOn (fun p : ℝ × ℝ => GF2 p.1 p.2 ^ 2)
      (fun p : ℝ × ℝ => (K p.1 p.2 - MOD p.1 p.2) ^ 2) T := by
    intro p hp
    have h1 : p.1 ∈ Set.Icc (Θ - d) Θ := ⟨(Set.mem_prod.mp hp).1.1, le_of_lt (Set.mem_prod.mp hp).1.2⟩
    have h2 : p.2 ∈ Set.Icc Θ (Θ + d) := ⟨le_of_lt (Set.mem_prod.mp hp).2.1, (Set.mem_prod.mp hp).2.2⟩
    show (K p.1 p.2 - (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d) then Mext p.1 p.2 else 0)) ^ 2
        = (K p.1 p.2 - MOD p.1 p.2) ^ 2
    rw [if_pos ⟨h1, h2⟩]
    have hm : Mext p.1 p.2 = MOD p.1 p.2 := by
      rw [hMODdef]
      refine hMeq p.1 p.2 ?_ ?_ ?_
      · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · linarith [h1.2, h2.1]
    rw [hm]
  have houtint : (∫ p in R \ T, GF2 p.1 p.2 ^ 2) = ∫ p in R \ T, K p.1 p.2 ^ 2 :=
    MeasureTheory.setIntegral_congr_fun hRdiff houtEq
  have hinint : (∫ p in T, GF2 p.1 p.2 ^ 2) = ∫ p in T, (K p.1 p.2 - MOD p.1 p.2) ^ 2 :=
    MeasureTheory.setIntegral_congr_fun hTmeas hinEq
  have hmassR : (∫ p in R, K p.1 p.2 ^ 2)
      = SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) 0 Θ Θ Real.pi := by
    rw [hRdef, hKdef]
    have h1 : (∫ p in (Set.Ioo 0 Θ ×ˢ Set.Ioo Θ Real.pi),
        (fun t s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) p.1 p.2 ^ 2)
        = ∫ x in (0:ℝ)..Θ, ∫ y in Θ..Real.pi,
            (fun t s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) x y ^ 2 :=
      bridge_gen (fun t s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2)
        (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) 0 Θ Θ Real.pi
        (by linarith) (by linarith)
        MeasureTheory.Ioo_ae_eq_Ioc MeasureTheory.Ioo_ae_eq_Ioc
        (by
          have := intKR
          rw [hRdef] at this
          exact this)
    rw [h1]
    rfl
  have hmassT : (∫ p in T, K p.1 p.2 ^ 2)
      = SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) (Θ - d) Θ Θ (Θ + d) := by
    rw [hTdef, hKdef]
    have h1 : (∫ p in (Set.Ico (Θ - d) Θ ×ˢ Set.Ioc Θ (Θ + d)),
        (fun t s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) p.1 p.2 ^ 2)
        = ∫ x in (Θ - d)..Θ, ∫ y in Θ..(Θ + d),
            (fun t s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) x y ^ 2 :=
      bridge_gen (fun t s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2)
        (Set.Ico (Θ - d) Θ) (Set.Ioc Θ (Θ + d)) (Θ - d) Θ Θ (Θ + d)
        (by linarith) (by linarith)
        MeasureTheory.Ico_ae_eq_Ioc (Filter.Eventually.of_forall (fun _ => rfl))
        (by
          have := intKT
          rw [hTdef] at this
          exact this)
    rw [h1]
    rfl
  have hsdiff : (∫ p in R \ T, K p.1 p.2 ^ 2)
      = (∫ p in R, K p.1 p.2 ^ 2) - ∫ p in T, K p.1 p.2 ^ 2 :=
    MeasureTheory.setIntegral_sdiff hTmeas intKR hTR
  have hfarle : (∫ p in R \ T, K p.1 p.2 ^ 2) ≤ Bf := by
    rw [hsdiff, hmassR, hmassT]
    exact le_trans (le_abs_self _) (hfar L m hbulk)
  have hcorePt : ∀ p : ℝ × ℝ, p ∈ T →
      (GF2 p.1 p.2) ^ 2
        ≤ (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0) + Bs ^ 2 := by
    intro p hp
    have h1 : p.1 ∈ Set.Icc (Θ - d) Θ := ⟨(Set.mem_prod.mp hp).1.1, le_of_lt (Set.mem_prod.mp hp).1.2⟩
    have h2 : p.2 ∈ Set.Icc Θ (Θ + d) := ⟨le_of_lt (Set.mem_prod.mp hp).2.1, (Set.mem_prod.mp hp).2.2⟩
    show (K p.1 p.2 - (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d) then Mext p.1 p.2 else 0)) ^ 2
        ≤ (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0) + Bs ^ 2
    rw [if_pos ⟨h1, h2⟩]
    have hm : Mext p.1 p.2 = MOD p.1 p.2 := by
      rw [hMODdef]
      refine hMeq p.1 p.2 ?_ ?_ ?_
      · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · linarith [h1.2, h2.1]
    rw [hm]
    by_cases h : p.2 < p.1 + 1 / k
    · rw [if_pos h, mul_one]
      have hkm := bKM p.1 p.2 h1 h2
      have h3 : (K p.1 p.2 - MOD p.1 p.2) ^ 2 ≤ ((Bc + Bq / Real.pi) * k) ^ 2 :=
        sq_le_sq.mpr (le_trans hkm (le_abs_self _))
      have h4 : ((Bc + Bq / Real.pi) * k) ^ 2 = (Bc + Bq / Real.pi) ^ 2 * k ^ 2 := by ring
      rw [h4] at h3
      linarith [sq_nonneg Bs]
    · rw [if_neg h, mul_zero, zero_add]
      have hsep : 1 / k ≤ p.2 - p.1 := by linarith
      have hks := bS p.1 p.2 h1 h2 hsep
      exact sq_le_sq.mpr (le_trans hks (le_abs_self _))
  have intSum : MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0)
        + Bs ^ 2) T MeasureTheory.volume := by
    refine MeasureTheory.IntegrableOn.add ?_ ?_
    · exact ite_pair_bdd_integrable k ((Bc + Bq / Real.pi) ^ 2 * k ^ 2) T hTfin
    · refine MeasureTheory.Measure.integrableOn_of_bounded hTfin
        (measurable_const.aestronglyMeasurable) (M := Bs ^ 2) ?_
      filter_upwards with p
      simp [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Bs)]
  have hmono : (∫ p in T, (GF2 p.1 p.2) ^ 2)
      ≤ ∫ p in T, ((Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0)
        + Bs ^ 2) :=
    MeasureTheory.setIntegral_mono_on (intGF2 T hTR hTmeas) intSum hTmeas hcorePt
  have hstriple : (∫ p in T, (if p.2 < p.1 + 1 / k then (1:ℝ) else 0)) ≤ 1 / (2 * k ^ 2) := by
    rw [hTdef]
    have h1 : (∫ p in (Set.Ico (Θ - d) Θ ×ˢ Set.Ioc Θ (Θ + d)),
        (if p.2 < p.1 + 1 / k then (1:ℝ) else 0))
        = ∫ t in (Θ - d)..Θ, ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0) :=
      bridge_gen (fun t s => if s < t + 1 / k then (1:ℝ) else 0)
        (Set.Ico (Θ - d) Θ) (Set.Ioc Θ (Θ + d)) (Θ - d) Θ Θ (Θ + d)
        (by linarith) (by linarith)
        MeasureTheory.Ico_ae_eq_Ioc (Filter.Eventually.of_forall (fun _ => rfl))
        (ite_pair_integrable k (Set.Ico (Θ - d) Θ ×ˢ Set.Ioc Θ (Θ + d)) (by
          rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    rw [h1]
    exact strip_le Θ d k hd hkpos
  have hvolT : MeasureTheory.volume.real T = d * d := by
    rw [hTdef]
    rw [box_vol (Θ - d) Θ Θ (Θ + d) (by linarith) (by linarith)]
    ring
  have hsum : (∫ p in T,
      ((Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0) + Bs ^ 2))
      = (∫ p in T, (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0))
        + ∫ p in T, (Bs ^ 2) :=
    MeasureTheory.integral_add
      (ite_pair_bdd_integrable k ((Bc + Bq / Real.pi) ^ 2 * k ^ 2) T hTfin)
      (MeasureTheory.Measure.integrableOn_of_bounded hTfin
        (measurable_const.aestronglyMeasurable) (M := Bs ^ 2) (by
          filter_upwards with p
          simp [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Bs)]))
  have hmul : (∫ p in T, (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0))
      = (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * ∫ p in T, (if p.2 < p.1 + 1 / k then (1:ℝ) else 0) :=
    MeasureTheory.integral_const_mul _ _
  have hconst : (∫ p in T, (Bs ^ 2)) = MeasureTheory.volume.real T * Bs ^ 2 := by
    rw [MeasureTheory.setIntegral_const]
    simp
  have hfinal : (∫ p in T, (GF2 p.1 p.2) ^ 2)
      ≤ (Bc + Bq / Real.pi) ^ 2 / 2 + Bs ^ 2 * d ^ 2 := by
    refine le_trans hmono ?_
    rw [hsum, hmul, hconst, hvolT]
    have h1 : (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (∫ p in T, (if p.2 < p.1 + 1 / k then (1:ℝ) else 0))
        ≤ (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (1 / (2 * k ^ 2)) :=
      mul_le_mul_of_nonneg_left hstriple (by positivity)
    have h2 : (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (1 / (2 * k ^ 2)) = (Bc + Bq / Real.pi) ^ 2 / 2 := by
      field_simp [hkpos.ne']
      try ring
    have h3 : d * d * Bs ^ 2 = Bs ^ 2 * d ^ 2 := by ring
    rw [h3]
    linarith
  change (∫ p in R, GF p.1 p.2 ^ 2) ≤ Bf + Bs ^ 2 * d ^ 2 + (Bc + Bq / Real.pi) ^ 2 / 2
  have hGF2eq : (∫ p in R, GF p.1 p.2 ^ 2) = (∫ p in R, GF2 p.1 p.2 ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun hRmeas ?_
    intro p hp
    show GF p.1 p.2 ^ 2 = GF2 p.1 p.2 ^ 2
    rw [hGFeq p.1 p.2]
  have hsplit : (∫ p in R, GF2 p.1 p.2 ^ 2)
      = (∫ p in R \ T, GF2 p.1 p.2 ^ 2) + ∫ p in T, GF2 p.1 p.2 ^ 2 := by
    have h2 := MeasureTheory.setIntegral_union disjoint_sdiff_self_left hTmeas
      (intGF2 _ (Set.sdiff_subset (s := R) (t := T)) hRdiff) (intGF2 _ hTR hTmeas)
    rw [Set.sdiff_union_of_subset hTR] at h2
    exact h2
  rw [hGF2eq, hsplit, houtint, hinint]
  have hA : (∫ p in R \ T, K p.1 p.2 ^ 2) ≤ Bf := hfarle
  have hB : (∫ p in T, (K p.1 p.2 - MOD p.1 p.2) ^ 2)
      ≤ (Bc + Bq / Real.pi) ^ 2 / 2 + Bs ^ 2 * d ^ 2 := by
    rw [← hinint]
    exact hfinal
  linarith

theorem main : ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
  ∃ d : ℝ, 0 < d ∧ d < Θ ∧ Θ + d < Real.pi ∧ ∃ B : ℝ, 1 ≤ B ∧ ∃ C : ℝ,
    (∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
      ∀ t ∈ Set.Icc (Θ - d) (Θ + d),
        1 / B ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t ∧
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t ≤ B) ∧
    (∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
      SphereLib.Analysis.hsNormSq (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi)
        (fun t s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s -
          if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3model (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) t s
          else 0) ≤ C) := by
  intro Θ δ hΘ hΘpi hδ hδ1
  obtain ⟨d, hdpos, hdtheta, hdpi, Bq, hBq, hq, Bf, hBf, hfar, Bc, hBc, hcore, Bs, hBs, hshell⟩ :=
    hssplit_setup Θ δ hΘ hΘpi hδ hδ1
  exact ⟨d, hdpos, hdtheta, hdpi, Bq, hBq,
    Bf + Bs ^ 2 * d ^ 2 + (Bc + Bq / Real.pi) ^ 2 / 2, hq,
    hssplit_bound Θ δ d Bq Bf Bc Bs hdpos hdtheta hdpi hBq hq hfar hcore hshell⟩


end SphereLib.Slepian.Internal.HilbertSchmidtSplit.Proof
