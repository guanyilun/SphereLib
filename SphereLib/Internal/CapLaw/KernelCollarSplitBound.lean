import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkVarianceLaw
import SphereLib.Internal.CapLaw.KernelCollarMassComparison.CollarMassComparison

/-! leaf HSSPLIT_whole of blueprint HSSPLIT -/

namespace SphereLib.Internal.CapLaw.KernelCollarSplitBound


/-!
# Hilbert–Schmidt splitting of the T3 kernel around the equator

For `0 < Θ ≤ π/2` and `0 < δ < 1` we exhibit a collar `[Θ-d, Θ+d]` on which `t3q L m` is
bounded above and below, and split `t3K L m` into `1_coll · t3model` plus an error of
controlled squared Hilbert–Schmidt norm over `R = (0,Θ) × (Θ,π)`: on `R \ T` (with the
collar rectangle `T = [Θ-d,Θ) × (Θ,Θ+d]`) the error is the kernel, of mass `≤ Bf` by
`t3_kernel_far`; on `T` it is `≤ (Bc + Bq/π)·k` in the strip `s < t + 1/k` (area
`≤ 1/(2k^2)`) and `≤ Bs` outside it (area `d^2`).  Total error `Bf + Bs²·d² + (Bc + Bq/π)²/2`.
All analytic input comes from the T3 chain `SphereLib.Internal.CapLaw.BulkVarianceLaw`.
-/

-- One-dimensional integral bounds

/-- The integral of a linear function in Riemann form, as a square difference. -/
lemma interval_t_sub (a b γ : ℝ) :
    (∫ t in a..b, (t - γ)) = ((b - γ) ^ 2 - (a - γ) ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b), _root_.integral_id]
  rw [show (∫ t in a..b, γ) = (b - a) * γ by rw [intervalIntegral.integral_const]; simp]
  ring

lemma ite_one_intervalIntegrable (σ a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ => if s < σ then (1:ℝ) else 0) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine MeasureTheory.Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) ?_ (M := 1) ?_
  · exact (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with s
    by_cases h : s < σ <;> simp [h]

/-- The area of `{(t,s) : Θ < s < Θ+d, s < σ}` seen from the `s` side: `min d (σ - Θ)⁺`. -/
lemma inner_strip_measure (Θ d t k : ℝ) (hd : 0 ≤ d) :
    (∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0)) = min d (max 0 (t + 1 / k - Θ)) := by
  set σ : ℝ := t + 1 / k with hσ
  rcases le_or_gt σ Θ with hσΘ | hΘσ
  · have hz : Set.EqOn (fun s : ℝ => if s < σ then (1:ℝ) else 0) (fun _ => (0:ℝ))
      (Set.Ioo Θ (Θ + d)) :=
      fun s hs => if_neg (not_lt.mpr (le_trans hσΘ (le_of_lt (Set.mem_Ioo.mp hs).1)))
    rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith : Θ ≤ Θ + d) hz,
      intervalIntegral.integral_zero, max_eq_left (by linarith : σ - Θ ≤ 0), min_eq_right hd]
  · -- below `min σ (Θ+d)` the integrand is 1, above it is 0
    have hm : Θ ≤ min σ (Θ + d) := le_min (le_of_lt hΘσ) (by linarith)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := Θ) (b := min σ (Θ + d)) (c := Θ + d)
      (ite_one_intervalIntegrable σ Θ (min σ (Θ + d)) hm)
      (ite_one_intervalIntegrable σ (min σ (Θ + d)) (Θ + d) (min_le_right _ _))
    have h1 : (∫ s in Θ..min σ (Θ + d), (if s < σ then (1:ℝ) else 0)) = min σ (Θ + d) - Θ := by
      have he : Set.EqOn (fun s : ℝ => if s < σ then (1:ℝ) else 0) (fun _ => (1:ℝ))
          (Set.Ioo Θ (min σ (Θ + d))) :=
        fun s hs => if_pos (lt_of_lt_of_le (Set.mem_Ioo.mp hs).2 (min_le_left _ _))
      rw [intervalIntegral.integral_congr_Ioo_of_le hm he, intervalIntegral.integral_const]
      simp
    have h2 : (∫ s in min σ (Θ + d)..(Θ + d), (if s < σ then (1:ℝ) else 0)) = 0 := by
      have he : Set.EqOn (fun s : ℝ => if s < σ then (1:ℝ) else 0) (fun _ => (0:ℝ))
          (Set.Ioo (min σ (Θ + d)) (Θ + d)) :=
        fun s hs => if_neg fun hs' =>
          lt_irrefl _ (lt_trans (Set.mem_Ioo.mp hs).1 (lt_min hs' (Set.mem_Ioo.mp hs).2))
      rw [intervalIntegral.integral_congr_Ioo_of_le (min_le_right _ _) he,
        intervalIntegral.integral_zero]
    rw [← hsplit, h1, h2, add_zero,
      (min_sub_sub_right σ (Θ + d) Θ).symm, show Θ + d - Θ = d from by ring, min_comm,
      max_eq_right (by linarith : 0 ≤ σ - Θ)]

/-- The positive part of `t + 1/k - Θ` integrates to at most `1/(2k^2)` on `[Θ-d, Θ]`. -/
lemma pos_part_int_le (Θ d k : ℝ) (hd : 0 < d) (hk : 0 < k) :
    (∫ t in (Θ - d)..Θ, max 0 (t + 1 / k - Θ)) ≤ 1 / (2 * k ^ 2) := by
  have hshift : (fun t : ℝ => t + 1 / k - Θ) = (fun t : ℝ => t - (Θ - 1 / k)) := by funext t; ring
  have hsq : ((1 / k : ℝ) ^ 2) / 2 = 1 / (2 * k ^ 2) := by field_simp [hk.ne']
  rcases le_or_gt d (1 / k) with hd_le | hd_gt
  · have he : Set.EqOn (fun t : ℝ => max 0 (t + 1 / k - Θ)) (fun t : ℝ => t + 1 / k - Θ)
        (Set.Ioo (Θ - d) Θ) := fun t ht => max_eq_right (by linarith [Set.mem_Ioo.mp ht])
    have h1 : (∫ t in (Θ - d)..Θ, max 0 (t + 1 / k - Θ)) = (∫ t in (Θ - d)..Θ, t + 1 / k - Θ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by linarith : Θ - d ≤ Θ) he
    rw [h1, hshift, interval_t_sub (Θ - d) Θ (Θ - 1 / k),
      show Θ - (Θ - 1 / k) = 1 / k from by ring,
      show Θ - d - (Θ - 1 / k) = 1 / k - d from by ring]
    calc ((1 / k : ℝ) ^ 2 - (1 / k - d) ^ 2) / 2 ≤ ((1 / k : ℝ) ^ 2 - 0) / 2 :=
          by nlinarith [sq_nonneg (1 / k - d)]
      _ = 1 / (2 * k ^ 2) := by rw [sub_zero]; exact hsq
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := Θ - d) (b := Θ - 1 / k) (c := Θ) (f := fun t : ℝ => max 0 (t + 1 / k - Θ))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1 : (∫ t in (Θ - d)..(Θ - 1 / k), max 0 (t + 1 / k - Θ)) = 0 := by
      have he : Set.EqOn (fun t : ℝ => max 0 (t + 1 / k - Θ)) (fun _ => (0:ℝ))
          (Set.Ioo (Θ - d) (Θ - 1 / k)) :=
        fun t ht => max_eq_left (le_of_lt (by linarith [Set.mem_Ioo.mp ht]))
      rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) he,
        intervalIntegral.integral_zero]
    have h2 : (∫ t in (Θ - 1 / k)..Θ, max 0 (t + 1 / k - Θ)) = (1 / k) ^ 2 / 2 := by
      have he : Set.EqOn (fun t : ℝ => max 0 (t + 1 / k - Θ)) (fun t : ℝ => t + 1 / k - Θ)
          (Set.Ioo (Θ - 1 / k) Θ) := fun t ht => max_eq_right (by linarith [Set.mem_Ioo.mp ht])
      have h3 : (∫ t in (Θ - 1 / k)..Θ, max 0 (t + 1 / k - Θ))
          = (∫ t in (Θ - 1 / k)..Θ, t + 1 / k - Θ) :=
        intervalIntegral.integral_congr_Ioo_of_le
          (by have := ((one_div_pos.mpr hk) : 0 < 1 / k).le; linarith) he
      rw [h3, hshift, interval_t_sub (Θ - 1 / k) Θ (Θ - 1 / k)]
      ring
    rw [← hsplit, h1, h2, zero_add]
    exact le_of_eq hsq

/-- The diagonal strip `s < t + 1/k` inside `[Θ-d,Θ] × [Θ,Θ+d]` has area at most `1/(2k^2)`. -/
lemma strip_measure_le (Θ d k : ℝ) (hd : 0 < d) (hk : 0 < k) :
    (∫ t in (Θ - d)..Θ, ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0)) ≤ 1 / (2 * k ^ 2) := by
  have hinner : ∀ t : ℝ, (∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0))
      = min d (max 0 (t + 1 / k - Θ)) := fun t => inner_strip_measure Θ d t k (le_of_lt hd)
  have hL : IntervalIntegrable
      (fun t : ℝ => ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0))
      MeasureTheory.volume (Θ - d) Θ := by
    rw [show (fun t : ℝ => ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0))
        = fun t : ℝ => min d (max 0 (t + 1 / k - Θ)) from funext hinner]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono : (∫ t in (Θ - d)..Θ, ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0))
      ≤ ∫ t in (Θ - d)..Θ, max 0 (t + 1 / k - Θ) :=
    intervalIntegral.integral_mono_on (by linarith : Θ - d ≤ Θ) hL
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => by
        rw [hinner t]; exact min_le_right _ _)
  exact le_trans hmono (pos_part_int_le Θ d k hd hk)

-- Product integrals and masses

/-- Fubini on a product of intervals written as Riemann integrals. -/
lemma setIntegral_prod_eq_iterated (f : ℝ → ℝ → ℝ) (s t : Set ℝ) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hs : s =ᵐ[MeasureTheory.volume] Set.Ioc a b)
    (ht : t =ᵐ[MeasureTheory.volume] Set.Ioc c d)
    (hf : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (s ×ˢ t) MeasureTheory.volume) :
    ∫ p in s ×ˢ t, f p.1 p.2 = ∫ x in a..b, ∫ y in c..d, f x y := by
  have hFub : (∫ p in s ×ˢ t, f p.1 p.2) = ∫ x in s, ∫ y in t, f x y :=
    MeasureTheory.setIntegral_prod (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
      (fun p : ℝ × ℝ => f p.1 p.2) hf
  rw [hFub]
  have hin : ∀ x : ℝ, (∫ y in t, f x y) = ∫ y in c..d, f x y := fun x => by
    rw [MeasureTheory.Measure.restrict_congr_set ht]
    exact (intervalIntegral.integral_of_le hcd).symm
  simp_rw [hin]
  rw [MeasureTheory.Measure.restrict_congr_set hs]
  exact (intervalIntegral.integral_of_le hab).symm

lemma t3mass_eq_setIntegral (K : ℝ → ℝ → ℝ) (s t : Set ℝ) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hs : s =ᵐ[MeasureTheory.volume] Set.Ioc a b)
    (ht : t =ᵐ[MeasureTheory.volume] Set.Ioc c d)
    (hf : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (s ×ˢ t)
      MeasureTheory.volume) :
    ∫ p in s ×ˢ t, K p.1 p.2 ^ 2 = SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3mass K a b c d :=
  setIntegral_prod_eq_iterated (fun x y => K x y ^ 2) s t a b c d hab hcd hs ht hf

lemma box_measure (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    MeasureTheory.volume.real ((Set.Ico a b) ×ˢ (Set.Ioc c d)) = (b - a) * (d - c) := by
  show (MeasureTheory.volume ((Set.Ico a b) ×ˢ (Set.Ioc c d))).toReal = (b - a) * (d - c)
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ico,
    Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]


/-- The local model is bounded by `Bq·k/π` when `q` takes values in `[1/Bq, Bq]`. -/
lemma model_abs_le (k Bq : ℝ) (q : ℝ → ℝ) (t s : ℝ)
    (hk : 0 ≤ k) (hBq : 0 < Bq) (hqt : q t ≤ Bq) (hqs1 : 1 / Bq ≤ q s) (hqs2 : q s ≤ Bq) :
    |SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3model k q t s| ≤ Bq * k / Real.pi := by
  have hsq : Real.sqrt (q t * q s) ≤ Bq := by
    have h : q t * q s ≤ Bq * Bq := mul_le_mul hqt hqs2
      (le_of_lt (lt_of_lt_of_le (one_div_pos.mpr hBq) hqs1)) (le_of_lt hBq)
    have h2 : Real.sqrt (q t * q s) ≤ Real.sqrt (Bq * Bq) := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_mul_self (le_of_lt hBq)] at h2
  have hsinc : |Real.sinc (k * ∫ w in t..s, q w)| ≤ 1 := Real.abs_sinc_le_one _
  have hkk : 0 ≤ k / Real.pi := div_nonneg hk (le_of_lt Real.pi_pos)
  show |Real.sqrt (q t * q s) * (k / Real.pi) * Real.sinc (k * ∫ w in t..s, q w)|
      ≤ Bq * k / Real.pi
  calc |Real.sqrt (q t * q s) * (k / Real.pi) * Real.sinc (k * ∫ w in t..s, q w)|
      = Real.sqrt (q t * q s) * (k / Real.pi) * |Real.sinc (k * ∫ w in t..s, q w)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (q t * q s)), abs_of_nonneg hkk]
    _ ≤ Real.sqrt (q t * q s) * (k / Real.pi) * 1 :=
        mul_le_mul_of_nonneg_left hsinc (mul_nonneg (Real.sqrt_nonneg (q t * q s)) hkk)
    _ ≤ Bq * (k / Real.pi) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hsq hkk
    _ = Bq * k / Real.pi := (mul_div_assoc Bq k Real.pi).symm

lemma strip_ite_integrable {κ c : ℝ} {S : Set (ℝ × ℝ)} (hS : MeasureTheory.volume S ≠ ⊤) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => c * (if p.2 < p.1 + 1 / κ then (1:ℝ) else 0)) S MeasureTheory.volume := by
  refine MeasureTheory.Measure.integrableOn_of_bounded hS ?_ (M := |c|) ?_
  · exact (measurable_const.mul
      (Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))
      measurable_const measurable_const)).aestronglyMeasurable
  · filter_upwards with p
    split_ifs <;> simp [Real.norm_eq_abs]

-- The T3 chain: collar and constants

theorem collar_parameters (Θ δ : ℝ) (hΘ : 0 < Θ) (hΘpi : Θ ≤ Real.pi / 2)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ d : ℝ, 0 < d ∧ d < Θ ∧ Θ + d < Real.pi ∧
      ∃ Bq : ℝ, 1 ≤ Bq ∧
        (∀ L m : ℕ, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3bulk Θ δ L m →
          ∀ t ∈ Set.Icc (Θ - d) (Θ + d),
            1 / Bq ≤ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m t ∧
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m t ≤ Bq) ∧
        ∃ Bf : ℝ, 0 < Bf ∧
          (∀ L m : ℕ, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3bulk Θ δ L m →
            |SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3mass
                (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m) 0 Θ Θ Real.pi -
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3mass
                (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m) (Θ - d) Θ Θ (Θ + d)| ≤ Bf) ∧
          ∃ Bc : ℝ, 0 < Bc ∧ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3core Θ δ d Bc ∧
            ∃ Bs : ℝ, 0 < Bs ∧ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3shell Θ δ d Bs := by
  obtain ⟨d, hdgood⟩ := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_choose_collar Θ δ hΘ hΘpi hδ hδ1
  have hreg := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_collar_regularity Θ δ d hΘ hΘpi hδ hδ1 hdgood
  have hinit := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_equator_stirling
    SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_equator_values
    SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_binomial_rate Θ δ hΘ hΘpi hδ hδ1
  have hresid := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_wkb_residual Θ δ d hΘpi hdgood.1 hreg
  have hwkb := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_wkb_energy
    (SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_angular_equation
      (SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_differentiate_ode
        SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_polynomial_ode))
    Θ δ d hΘ hΘpi hδ hδ1 hdgood hreg hinit hresid
  have hgap := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_adjacent_phase Θ δ d hΘ hΘpi hδ hδ1 hdgood hreg
  have hcd := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_cd_telescope
    (SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_three_term
      SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_orthogonality)
  have hcore := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_kernel_core hcd
    SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_kernel_continuous Θ δ d hΘ hΘpi hδ hδ1 hdgood hwkb
  have hshell := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_kernel_shell hcd Θ δ d hΘ hΘpi hδ hδ1
    hdgood hreg hwkb hgap
  have hfar := SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_kernel_far hcd
    SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_orthogonality
    SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_kernel_continuous Θ δ d hΘ hΘpi hδ hδ1 hdgood
  obtain ⟨Breg, hBreg, hregBulk⟩ := hreg
  obtain ⟨Bcore, hBcore, hcoreBulk⟩ := hcore
  obtain ⟨Bs, hBs, hshellBulk⟩ := hshell
  obtain ⟨Bf, hBf, hfarBulk⟩ := hfar
  have hdpos : 0 < d := hdgood.1
  have hdtheta : d < Θ := by linarith [hdgood.2.1]
  have hdpi : Θ + d < Real.pi := by linarith [hdgood.2.2.1, hΘpi]
  -- `Breg ≥ 1` because `t3q 0 0 Θ = 1` and `Θ` lies in the collar set
  have hThetaJ : Θ ∈ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3J Θ d := by
    change Θ - d ≤ Θ ∧ Θ ≤ Real.pi / 2 + d; constructor <;> linarith
  have hbulk00 : SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3bulk Θ δ 0 0 := by
    change ((0:ℕ) : ℝ) ≤ (1 - δ) * Real.sin Θ * ((0:ℕ) : ℝ)
    rw [Nat.cast_zero, mul_zero]; try exact le_rfl
  have hreg00 := hregBulk 0 0 0 hbulk00 (Or.inl rfl) Θ hThetaJ
  have hq00 : SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q 0 0 Θ = 1 := by
    simp [SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k]
  have hBreg1 : 1 ≤ Breg := by have h2 := hreg00.2.2.1; rwa [hq00] at h2
  have hqbounds : ∀ L m : ℕ, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3bulk Θ δ L m →
      ∀ t ∈ Set.Icc (Θ - d) (Θ + d),
        1 / Breg ≤ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m t ∧
          SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m t ≤ Breg := by
    intro L m hbulk t ht
    have htJ : t ∈ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3J Θ d := by
      change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d
      exact ⟨ht.1, le_trans ht.2 (by linarith [hΘpi])⟩
    have hr := hregBulk L m L hbulk (Or.inl rfl) t htJ
    exact ⟨hr.2.1, hr.2.2.1⟩
  exact ⟨d, hdpos, hdtheta, hdpi, Breg, hBreg1, hqbounds, Bf, hBf, hfarBulk, Bcore, hBcore,
    hcoreBulk, Bs, hBs, hshellBulk⟩

-- The Hilbert–Schmidt estimate

lemma hs_bound (Θ δ d Bq Bf Bc Bs : ℝ)
    (hd : 0 < d) (hdΘ : d < Θ) (hdpi : Θ + d < Real.pi)
    (hBq : 1 ≤ Bq)
    (hq : ∀ L m : ℕ, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3bulk Θ δ L m →
      ∀ t ∈ Set.Icc (Θ - d) (Θ + d),
        1 / Bq ≤ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m t ∧
          SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m t ≤ Bq)
    (hfar : ∀ L m : ℕ, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3bulk Θ δ L m →
      |SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3mass
          (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m) 0 Θ Θ Real.pi -
        SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3mass
          (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m) (Θ - d) Θ Θ (Θ + d)| ≤ Bf)
    (hcore : SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3core Θ δ d Bc)
    (hshell : SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3shell Θ δ d Bs) :
    ∀ L m : ℕ, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3bulk Θ δ L m →
      SphereLib.Analysis.hsNormSq (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi)
        (fun t s => SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m t s -
          if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then
            SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3model (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L)
              (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m) t s
          else 0) ≤
      Bf + Bs ^ 2 * d ^ 2 + (Bc + Bq / Real.pi) ^ 2 / 2 := by
  intro L m hbulk
  set k : ℝ := SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L with hk
  set MOD : ℝ → ℝ → ℝ := SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3model
      (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L) (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m)
      with hMODdef
  set K : ℝ → ℝ → ℝ := SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m with hKdef
  set GF : ℝ → ℝ → ℝ := fun t s => K t s -
      (if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then MOD t s else 0) with hGFdef
  set R : Set (ℝ × ℝ) := Set.Ioo 0 Θ ×ˢ Set.Ioo Θ Real.pi with hRdef
  set T : Set (ℝ × ℝ) := Set.Ico (Θ - d) Θ ×ˢ Set.Ioc Θ (Θ + d) with hTdef
  have hkpos : 0 < k := by rw [hk]; show (0:ℝ) < (L : ℝ) + 1 / 2; positivity
  have hKcont : Continuous (Function.uncurry K) := by
    rw [hKdef]; exact SphereLib.Internal.CapLaw.BulkVarianceLaw.t3_kernel_continuous L m
  -- pointwise bounds on the rectangle: core, model, their sum, and shell
  have bK : ∀ t s : ℝ, t ∈ Set.Icc (Θ - d) Θ → s ∈ Set.Icc Θ (Θ + d) → |K t s| ≤ Bc * k := by
    intro t s ht hs; rw [hKdef, hk]; exact hcore L m hbulk t ht s hs
  have bM : ∀ t s : ℝ, t ∈ Set.Icc (Θ - d) Θ → s ∈ Set.Icc Θ (Θ + d) →
      |MOD t s| ≤ Bq * k / Real.pi := by
    intro t s ht hs
    have hts : t ∈ Set.Icc (Θ - d) (Θ + d) := ⟨ht.1, by linarith [ht.2]⟩
    have hss : s ∈ Set.Icc (Θ - d) (Θ + d) := ⟨by linarith [hs.1], hs.2⟩
    have e := model_abs_le (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L) Bq
      (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m) t s
      (by rw [← hk]; exact le_of_lt hkpos) (by linarith [hBq]) (hq L m hbulk t hts).2
      (hq L m hbulk s hss).1 (hq L m hbulk s hss).2
    rw [hMODdef, hk]; exact e
  have bKM : ∀ t s : ℝ, t ∈ Set.Icc (Θ - d) Θ → s ∈ Set.Icc Θ (Θ + d) →
      |K t s - MOD t s| ≤ (Bc + Bq / Real.pi) * k := by
    intro t s ht hs
    calc |K t s - MOD t s| ≤ |K t s - 0| + |0 - MOD t s| := abs_sub_le _ 0 _
      _ = |K t s| + |MOD t s| := by rw [sub_zero, zero_sub, abs_neg]
      _ ≤ Bc * k + Bq * k / Real.pi := add_le_add (bK t s ht hs) (bM t s ht hs)
      _ = (Bc + Bq / Real.pi) * k := by ring
  have bS : ∀ t s : ℝ, t ∈ Set.Icc (Θ - d) Θ → s ∈ Set.Icc Θ (Θ + d) → 1 / k ≤ s - t →
      |K t s - MOD t s| ≤ Bs := by
    intro t s ht hs hsep; rw [hk] at hsep; rw [hKdef, hMODdef]
    exact hshell L m hbulk t ht s hs hsep
  -- `t3model` is discontinuous off the triangle `t ≤ s`; extend it continuously to use Fubini
  have hqcont : ContinuousOn (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m)
      (Set.Icc (Θ - d) (Θ + d)) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have hsint : Real.sin t ≠ 0 := by
      have h1 : (0:ℝ) < t := lt_of_lt_of_le (by linarith : (0:ℝ) < Θ - d) (Set.mem_Icc.mp ht).1
      have h2 : t < Real.pi := lt_of_le_of_lt (Set.mem_Icc.mp ht).2 hdpi
      exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    have hden : SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L * Real.sin t ≠ 0 :=
      mul_ne_zero (by rw [← hk]; exact ne_of_gt hkpos) hsint
    have h1 : ContinuousAt (fun t : ℝ =>
        (((m : ℝ) / (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L * Real.sin t)) ^ 2)) t :=
      (ContinuousAt.div continuousAt_const
        (continuousAt_const.mul Real.continuous_sin.continuousAt) hden).pow 2
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub h1)
  obtain ⟨Mext, hMext, hMeq⟩ :=
    SphereLib.Internal.CapLaw.KernelCollarMassComparison.CollarMassComparison.ce_model_continuous_extension
      (a := Θ - d) (b := Θ + d) (k := SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L)
      (q := SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m) (by linarith) hqcont
  set GF2 : ℝ → ℝ → ℝ := fun t s => K t s -
      (if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then Mext t s else 0) with hGF2def
  -- on the indicator rectangle `t ≤ Θ ≤ s`, so `Mext` agrees with the model
  have hMeq' : ∀ t s : ℝ, t ∈ Set.Icc (Θ - d) Θ → s ∈ Set.Icc Θ (Θ + d) → Mext t s = MOD t s := by
    intro t s ht hs
    rw [hMODdef]; refine hMeq t s ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [ht.2, hs.1])
  have hGFeq : ∀ t s : ℝ, GF t s = GF2 t s := by
    intro t s
    show (K t s - (if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then MOD t s else 0))
        = (K t s - (if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then Mext t s else 0))
    by_cases h : t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d)
    · rw [if_pos h, if_pos h, hMeq' t s h.1 h.2]
    · rw [if_neg h, if_neg h]
  have hZMOD : ∀ p : ℝ × ℝ, p ∈ T → GF2 p.1 p.2 = K p.1 p.2 - MOD p.1 p.2 := by
    intro p hp
    have h1 : p.1 ∈ Set.Icc (Θ - d) Θ := ⟨(Set.mem_prod.mp hp).1.1, le_of_lt (Set.mem_prod.mp hp).1.2⟩
    have h2 : p.2 ∈ Set.Icc Θ (Θ + d) := ⟨le_of_lt (Set.mem_prod.mp hp).2.1, (Set.mem_prod.mp hp).2.2⟩
    show K p.1 p.2 - (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d) then Mext p.1 p.2 else 0)
      = K p.1 p.2 - MOD p.1 p.2
    rw [if_pos ⟨h1, h2⟩, hMeq' p.1 p.2 h1 h2]
  have hZK : ∀ p : ℝ × ℝ, p ∈ R → p ∉ T → GF2 p.1 p.2 = K p.1 p.2 := by
    intro p hpR hpT
    have hpR' : p.1 ∈ Set.Ioo 0 Θ ∧ p.2 ∈ Set.Ioo Θ Real.pi := by
      rw [hRdef] at hpR; exact Set.mem_prod.mp hpR
    have hnot : ¬(p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)) := by
      rintro ⟨h1, h2⟩; apply hpT
      exact Set.mem_prod.mpr ⟨⟨h1.1, hpR'.1.2⟩, ⟨hpR'.2.1, h2.2⟩⟩
    show K p.1 p.2 - (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d) then Mext p.1 p.2 else 0)
      = K p.1 p.2
    rw [if_neg hnot, sub_zero]
  -- measurability and a uniform bound for `GF2` and `K` on `R`
  have hRmeas : MeasurableSet R := by
    rw [hRdef]; exact MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo
  have hTmeas : MeasurableSet T := by
    rw [hTdef]; exact MeasurableSet.prod measurableSet_Ico measurableSet_Ioc
  have hGF2meas : Measurable (fun p : ℝ × ℝ => GF2 p.1 p.2) := by
    show Measurable (fun p : ℝ × ℝ => K p.1 p.2 -
      (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d) then Mext p.1 p.2 else 0))
    have hs : MeasurableSet
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)} := by
      show MeasurableSet (Set.Icc (Θ - d) Θ ×ˢ Set.Icc Θ (Θ + d))
      exact MeasurableSet.prod measurableSet_Icc measurableSet_Icc
    exact Measurable.sub hKcont.measurable
      (Measurable.ite hs hMext.measurable measurable_const)
  have hbox : ∀ p : ℝ × ℝ, p ∈ R → p ∈ Set.Icc 0 Θ ×ˢ Set.Icc Θ Real.pi := by
    intro p hp
    rw [hRdef] at hp
    exact Set.mem_prod.mpr
      ⟨Set.mem_Icc.mpr ⟨le_of_lt (Set.mem_prod.mp hp).1.1, le_of_lt (Set.mem_prod.mp hp).1.2⟩,
        Set.mem_Icc.mpr ⟨le_of_lt (Set.mem_prod.mp hp).2.1, le_of_lt (Set.mem_prod.mp hp).2.2⟩⟩
  obtain ⟨B0, hB0⟩ := IsCompact.exists_bound_of_continuousOn
    (IsCompact.prod isCompact_Icc isCompact_Icc)
    ((hKcont.continuousOn.abs).add (hMext.continuousOn.abs))
  have hKMbd : ∀ p : ℝ × ℝ, p ∈ Set.Icc 0 Θ ×ˢ Set.Icc Θ Real.pi →
      |K p.1 p.2| + |Mext p.1 p.2| ≤ B0 := by
    intro p hp
    have := hB0 p hp
    rwa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at this
  have hkbd : ∀ p : ℝ × ℝ, p ∈ R → |K p.1 p.2| ≤ B0 := fun p hp =>
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hKMbd p (hbox p hp))
  have hGF2bd : ∀ p : ℝ × ℝ, p ∈ R → |GF2 p.1 p.2| ≤ B0 := by
    intro p hp
    show |K p.1 p.2 - (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d) then Mext p.1 p.2 else 0)|
        ≤ B0
    by_cases h : p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)
    · rw [if_pos h]
      exact le_trans (abs_sub_le _ 0 _)
        (by rw [sub_zero, zero_sub, abs_neg]; exact hKMbd p (hbox p hp))
    · rw [if_neg h, sub_zero]; exact hkbd p hp
  have hRfin : MeasureTheory.volume R ≠ ⊤ := by
    rw [hRdef, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hTR : T ⊆ R := by
    intro p hp
    have hp1 : p.1 ∈ Set.Ico (Θ - d) Θ := (Set.mem_prod.mp hp).1
    have hp2 : p.2 ∈ Set.Ioc Θ (Θ + d) := (Set.mem_prod.mp hp).2
    exact Set.mem_prod.mpr ⟨Set.mem_Ioo.mpr ⟨by linarith [hp1.1], hp1.2⟩,
      Set.mem_Ioo.mpr ⟨hp2.1, by linarith [hp2.2]⟩⟩
  have hTfin : MeasureTheory.volume T ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hTR) hRfin.lt_top)
  -- squares of bounded measurable functions are integrable on `R`
  have intSQ : ∀ (g : ℝ × ℝ → ℝ), Measurable (fun p => g p) → (∀ p ∈ R, |g p| ≤ B0) →
      MeasureTheory.IntegrableOn (fun p => g p ^ 2) R MeasureTheory.volume := by
    intro g hg hgb
    refine MeasureTheory.Measure.integrableOn_of_bounded hRfin
      ((hg.pow_const 2).aestronglyMeasurable) (M := B0 ^ 2)
      (MeasureTheory.ae_restrict_of_forall_mem hRmeas fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgb p hp) 2
  have intK : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) R MeasureTheory.volume :=
    intSQ (fun p => K p.1 p.2) hKcont.measurable hkbd
  have intGF2 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => GF2 p.1 p.2 ^ 2) R
      MeasureTheory.volume := intSQ (fun p => GF2 p.1 p.2) hGF2meas hGF2bd
  -- on `R \ T` the error is the kernel itself; its mass is the far-field difference
  have hsdiff : (∫ p in R \ T, K p.1 p.2 ^ 2)
      = (∫ p in R, K p.1 p.2 ^ 2) - ∫ p in T, K p.1 p.2 ^ 2 :=
    MeasureTheory.setIntegral_sdiff hTmeas intK hTR
  have hmassR : (∫ p in R, K p.1 p.2 ^ 2)
      = SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3mass
          (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m) 0 Θ Θ Real.pi :=
    t3mass_eq_setIntegral (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m)
      (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) 0 Θ Θ Real.pi (by linarith) (by linarith)
      MeasureTheory.Ioo_ae_eq_Ioc MeasureTheory.Ioo_ae_eq_Ioc
      (by rw [← hRdef, ← hKdef]; exact intK)
  have hmassT : (∫ p in T, K p.1 p.2 ^ 2)
      = SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3mass
          (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m) (Θ - d) Θ Θ (Θ + d) :=
    t3mass_eq_setIntegral (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m)
      (Set.Ico (Θ - d) Θ) (Set.Ioc Θ (Θ + d)) (Θ - d) Θ Θ (Θ + d) (by linarith) (by linarith)
      MeasureTheory.Ico_ae_eq_Ioc (Filter.Eventually.of_forall (fun _ => rfl))
      (by rw [← hTdef, ← hKdef]; exact intK.mono_set hTR)
  have hfarle : (∫ p in R \ T, K p.1 p.2 ^ 2) ≤ Bf := by
    rw [hsdiff, hmassR, hmassT]
    exact le_trans (le_abs_self _) (hfar L m hbulk)
  -- on `T`, pointwise, the error squared is dominated by the strip indicator plus `Bs^2`
  have hpt : ∀ p : ℝ × ℝ, p ∈ T →
      GF2 p.1 p.2 ^ 2 ≤
        (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0) + Bs ^ 2 := by
    intro p hp
    have h1 : p.1 ∈ Set.Icc (Θ - d) Θ := ⟨(Set.mem_prod.mp hp).1.1, le_of_lt (Set.mem_prod.mp hp).1.2⟩
    have h2 : p.2 ∈ Set.Icc Θ (Θ + d) := ⟨le_of_lt (Set.mem_prod.mp hp).2.1, (Set.mem_prod.mp hp).2.2⟩
    rw [hZMOD p hp]
    by_cases h : p.2 < p.1 + 1 / k
    · rw [if_pos h, mul_one]
      have h3 : (K p.1 p.2 - MOD p.1 p.2) ^ 2 ≤ ((Bc + Bq / Real.pi) * k) ^ 2 :=
        sq_le_sq.mpr (le_trans (bKM p.1 p.2 h1 h2) (le_abs_self _))
      have h4 : ((Bc + Bq / Real.pi) * k) ^ 2 = (Bc + Bq / Real.pi) ^ 2 * k ^ 2 := by ring
      rw [h4] at h3
      linarith [sq_nonneg Bs]
    · rw [if_neg h, mul_zero, zero_add]
      have hsep : 1 / k ≤ p.2 - p.1 := by linarith
      exact sq_le_sq.mpr (le_trans (bS p.1 p.2 h1 h2 hsep) (le_abs_self _))
  -- integrate the majorant over `T`
  have intConst : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => (Bs ^ 2)) T MeasureTheory.volume :=
    MeasureTheory.Measure.integrableOn_of_bounded hTfin measurable_const.aestronglyMeasurable
      (M := Bs ^ 2) (by filter_upwards with p; simp [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Bs)])
  have hmono : (∫ p in T, GF2 p.1 p.2 ^ 2)
      ≤ ∫ p in T, ((Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0)
        + Bs ^ 2) :=
    MeasureTheory.setIntegral_mono_on (intGF2.mono_set hTR)
      ((strip_ite_integrable hTfin).add intConst) hTmeas hpt
  have hstriple : (∫ p in T, (if p.2 < p.1 + 1 / k then (1:ℝ) else 0)) ≤ 1 / (2 * k ^ 2) := by
    rw [hTdef]
    have h1 : (∫ p in (Set.Ico (Θ - d) Θ ×ˢ Set.Ioc Θ (Θ + d)),
        (if p.2 < p.1 + 1 / k then (1:ℝ) else 0))
        = ∫ t in (Θ - d)..Θ, ∫ s in Θ..(Θ + d), (if s < t + 1 / k then (1:ℝ) else 0) :=
      setIntegral_prod_eq_iterated (fun t s => if s < t + 1 / k then (1:ℝ) else 0)
        (Set.Ico (Θ - d) Θ) (Set.Ioc Θ (Θ + d)) (Θ - d) Θ Θ (Θ + d)
        (by linarith) (by linarith)
        MeasureTheory.Ico_ae_eq_Ioc (Filter.Eventually.of_forall (fun _ => rfl))
        (by simpa using strip_ite_integrable (κ := k) (c := 1) hTfin)
    rw [h1]
    exact strip_measure_le Θ d k hd hkpos
  have hvolT : MeasureTheory.volume.real T = d * d := by
    rw [hTdef, box_measure (Θ - d) Θ Θ (Θ + d) (by linarith) (by linarith)]; ring
  have hsum : (∫ p in T,
      ((Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0) + Bs ^ 2))
      = (∫ p in T, (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0))
        + ∫ p in T, (Bs ^ 2) :=
    MeasureTheory.integral_add (strip_ite_integrable hTfin) intConst
  have hmul : (∫ p in T, (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (if p.2 < p.1 + 1 / k then (1:ℝ) else 0))
      = (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * ∫ p in T, (if p.2 < p.1 + 1 / k then (1:ℝ) else 0) :=
    MeasureTheory.integral_const_mul _ _
  have hconst : (∫ p in T, (Bs ^ 2)) = MeasureTheory.volume.real T * Bs ^ 2 := by
    simp [MeasureTheory.setIntegral_const]
  have hTbound : (∫ p in T, GF2 p.1 p.2 ^ 2) ≤ (Bc + Bq / Real.pi) ^ 2 / 2 + Bs ^ 2 * d ^ 2 := by
    refine le_trans hmono ?_
    rw [hsum, hmul, hconst, hvolT]
    have h1 : (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (∫ p in T, (if p.2 < p.1 + 1 / k then (1:ℝ) else 0))
        ≤ (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (1 / (2 * k ^ 2)) :=
      mul_le_mul_of_nonneg_left hstriple (by positivity)
    have h2 : (Bc + Bq / Real.pi) ^ 2 * k ^ 2 * (1 / (2 * k ^ 2)) = (Bc + Bq / Real.pi) ^ 2 / 2 := by
      field_simp [hkpos.ne']; try ring
    have h3 : d * d * Bs ^ 2 = Bs ^ 2 * d ^ 2 := by ring
    rw [h3]
    linarith
  -- recombine `R = (R \ T) ⊔ T` and the change of model to `Mext`
  have hGF2eq : (∫ p in R, GF p.1 p.2 ^ 2) = (∫ p in R, GF2 p.1 p.2 ^ 2) :=
    MeasureTheory.setIntegral_congr_fun hRmeas (fun p _ => congrArg (· ^ 2) (hGFeq p.1 p.2))
  have hsplit : (∫ p in R, GF2 p.1 p.2 ^ 2)
      = (∫ p in R \ T, GF2 p.1 p.2 ^ 2) + ∫ p in T, GF2 p.1 p.2 ^ 2 := by
    have h2 := MeasureTheory.setIntegral_union disjoint_sdiff_self_left hTmeas
      (intGF2.mono_set (Set.sdiff_subset (s := R) (t := T))) (intGF2.mono_set hTR)
    rwa [Set.sdiff_union_of_subset hTR] at h2
  have houtint : (∫ p in R \ T, GF2 p.1 p.2 ^ 2) = ∫ p in R \ T, K p.1 p.2 ^ 2 :=
    MeasureTheory.setIntegral_congr_fun (hRmeas.diff hTmeas) (fun p hp =>
      congrArg (· ^ 2) (hZK p ((Set.mem_sdiff p).mp hp).1 ((Set.mem_sdiff p).mp hp).2))
  change (∫ p in R, GF p.1 p.2 ^ 2) ≤ Bf + Bs ^ 2 * d ^ 2 + (Bc + Bq / Real.pi) ^ 2 / 2
  rw [hGF2eq, hsplit, houtint]
  linarith

theorem main : ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
  ∃ d : ℝ, 0 < d ∧ d < Θ ∧ Θ + d < Real.pi ∧ ∃ B : ℝ, 1 ≤ B ∧ ∃ C : ℝ,
    (∀ L m : ℕ, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3bulk Θ δ L m →
      ∀ t ∈ Set.Icc (Θ - d) (Θ + d),
        1 / B ≤ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m t ∧
          SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m t ≤ B) ∧
    (∀ L m : ℕ, SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3bulk Θ δ L m →
      SphereLib.Analysis.hsNormSq (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi)
        (fun t s => SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m t s -
          if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d) then
            SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3model (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L)
              (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3q L m) t s
          else 0) ≤ C) := by
  intro Θ δ hΘ hΘpi hδ hδ1
  obtain ⟨d, hdpos, hdtheta, hdpi, Bq, hBq, hq, Bf, hBf, hfar, Bc, hBc, hcore, Bs, hBs, hshell⟩ :=
    collar_parameters Θ δ hΘ hΘpi hδ hδ1
  exact ⟨d, hdpos, hdtheta, hdpi, Bq, hBq,
    Bf + Bs ^ 2 * d ^ 2 + (Bc + Bq / Real.pi) ^ 2 / 2, hq,
    hs_bound Θ δ d Bq Bf Bc Bs hdpos hdtheta hdpi hBq hq hfar hcore hshell⟩

end SphereLib.Internal.CapLaw.KernelCollarSplitBound
