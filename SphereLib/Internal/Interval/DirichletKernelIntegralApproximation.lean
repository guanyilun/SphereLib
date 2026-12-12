import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude

/-! leaf DIRICHLET_whole of blueprint DIRICHLET -/

namespace SphereLib.Internal.Interval.DirichletKernelIntegralApproximation


-- scale factor a = 2 * pi * i * delta
noncomputable def mya (δ : ℝ) : ℂ := 2 * Real.pi * Complex.I * (δ : ℂ)

-- z = exp a
noncomputable def myz (δ : ℝ) : ℂ := Complex.exp (mya δ)

-- f(delta) = (z - 1)^(-1) - a^(-1)
noncomputable def myf (δ : ℝ) : ℂ := (myz δ - 1)⁻¹ - (mya δ)⁻¹

lemma mya_eq (δ : ℝ) : mya δ = ((2 * Real.pi * δ : ℝ) : ℂ) * Complex.I := by
  rw [mya]
  push_cast
  ring

lemma mya_ne_zero (δ : ℝ) (h : δ ≠ 0) : mya δ ≠ 0 := by
  rw [mya_eq]
  intro hh
  have h1 : ((2 * Real.pi * δ : ℝ) : ℂ) = 0 ∨ (Complex.I : ℂ) = 0 := mul_eq_zero.mp hh
  cases h1 with
  | inl h1 =>
    have h2 : (2 * Real.pi * δ : ℝ) = 0 := by exact_mod_cast h1
    have h3 : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    exact h (Or.resolve_left (mul_eq_zero.mp h2) h3)
  | inr h1 => exact Complex.I_ne_zero h1

lemma myz_norm (δ : ℝ) : ‖myz δ‖ = 1 := by
  rw [myz, mya_eq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma myz_ne_one (δ : ℝ) (h1 : δ ≠ 0) (h2 : |δ| < 1) : myz δ ≠ 1 := by
  intro hz
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hnn : ((2 * Real.pi * Complex.I : ℂ) * (δ : ℂ))
      = (2 * Real.pi * Complex.I : ℂ) * ((n : ℤ) : ℂ) := by
    have h := hn
    rw [mya] at h
    have hR : (2 * Real.pi * Complex.I : ℂ) * ((n : ℤ) : ℂ)
        = ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
    exact h.trans hR.symm
  have key : (δ : ℂ) = ((n : ℤ) : ℂ) := mul_left_cancel₀ hI hnn
  have h3 : (δ : ℝ) = ((n : ℤ) : ℝ) := by
    apply Complex.ofReal_inj.mp
    exact_mod_cast key
  rcases eq_or_ne n 0 with rfl | hn0
  · exact h1 (by exact_mod_cast h3)
  · have h4 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    have h5 : (1 : ℝ) ≤ |δ| := by
      rw [h3]
      exact_mod_cast h4
    linarith

lemma myz_pow (δ : ℝ) (n : ℕ) : myz δ ^ n = Complex.exp (mya δ * (n : ℂ)) := by
  rw [myz, ← Complex.exp_nat_mul, mul_comm]

lemma my_term (δ : ℝ) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)) = myz δ ^ n := by
  have h : (2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)) = mya δ * (n : ℂ) := by
    rw [mya]
    ring
  rw [h, ← myz_pow]

lemma my_sum (δ : ℝ) (R : ℕ) (hz : myz δ ≠ 1) :
    (∑ n ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))
      = (myz δ ^ R - 1) / (myz δ - 1) := by
  have h : (∑ n ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))
      = ∑ n ∈ Finset.range R, myz δ ^ n :=
    Finset.sum_congr rfl (fun n _ => my_term δ n)
  rw [h, geom_sum_eq hz R]

lemma my_integrand (δ t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (δ : ℂ))
      = Complex.exp (mya δ * (t : ℂ)) := by
  congr 1
  rw [mya]
  ring

lemma my_integral (δ : ℝ) (R : ℕ) (ha : mya δ ≠ 0) :
    (∫ t in (0 : ℝ)..(R : ℝ), Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (δ : ℂ)))
      = (myz δ ^ R - 1) / mya δ := by
  have hre : (∫ t in (0 : ℝ)..(R : ℝ), Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (δ : ℂ)))
      = ∫ t in (0 : ℝ)..(R : ℝ), Complex.exp (mya δ * (t : ℂ)) :=
    intervalIntegral.integral_congr (fun t _ => my_integrand δ t)
  rw [hre]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) ((R : ℝ)),
      HasDerivAt (fun t : ℝ => Complex.exp (mya δ * (t : ℂ)) / mya δ)
        (Complex.exp (mya δ * (x : ℂ))) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (mya δ * z) / mya δ)
        (Complex.exp (mya δ * (x : ℂ))) (x : ℂ) := by
      convert (((hasDerivAt_id' (x : ℂ)).const_mul (mya δ)).cexp).div_const (mya δ) using 1
      rw [mul_one, mul_div_cancel_right₀ _ ha]
    exact h1.comp_ofReal
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (mya δ * (t : ℂ)))
      MeasureTheory.volume 0 (R : ℝ) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hftc : ∫ t in (0 : ℝ)..(R : ℝ), Complex.exp (mya δ * (t : ℂ))
      = Complex.exp (mya δ * (R : ℂ)) / mya δ - Complex.exp (mya δ * ((0 : ℝ) : ℂ)) / mya δ :=
    hftc0
  rw [hftc]
  have hz : Complex.exp (mya δ * (R : ℂ)) = myz δ ^ R := (myz_pow δ R).symm
  have hz0 : Complex.exp (mya δ * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [hz, hz0, sub_div]

lemma my_f_small (a : ℂ) (ha : a ≠ 0) (h : ‖a‖ ≤ 1 / 2) :
    ‖((Complex.exp a - 1)⁻¹ - a⁻¹ : ℂ)‖ ≤ 2 := by
  have h1 : ‖Complex.exp a - 1 - a‖ ≤ ‖a‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le (le_trans h (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have ha2 : ‖a‖ ^ 2 ≤ ‖a‖ / 2 := by nlinarith [norm_nonneg a]
  have h2 : ‖a‖ / 2 ≤ ‖Complex.exp a - 1‖ := by
    have tri : ‖a‖ ≤ ‖Complex.exp a - 1‖ + ‖Complex.exp a - 1 - a‖ := by
      have hadd := norm_add_le (Complex.exp a - 1) (- (Complex.exp a - 1 - a))
      have key : (Complex.exp a - 1) + - (Complex.exp a - 1 - a) = a := by ring
      rw [key, norm_neg] at hadd
      exact hadd
    linarith
  have hz : Complex.exp a - 1 ≠ 0 := by
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have h2' : 0 < ‖Complex.exp a - 1‖ := by linarith
    intro hh
    rw [hh, norm_zero] at h2'
    linarith
  have alg : (Complex.exp a - 1)⁻¹ - a⁻¹
      = (a - (Complex.exp a - 1)) / ((Complex.exp a - 1) * a) := by
    field_simp [hz, ha]
  rw [alg]
  have hden : 0 < ‖(Complex.exp a - 1) * a‖ := by
    have hpos1 : 0 < ‖Complex.exp a - 1‖ := norm_pos_iff.mpr hz
    have hpos2 : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have : 0 < ‖Complex.exp a - 1‖ * ‖a‖ := mul_pos hpos1 hpos2
    rwa [norm_mul]
  rw [Complex.norm_div, div_le_iff₀ hden]
  have hnum : ‖a - (Complex.exp a - 1)‖ ≤ ‖a‖ ^ 2 := by
    have : a - (Complex.exp a - 1) = - (Complex.exp a - 1 - a) := by ring
    rw [this, norm_neg]
    exact h1
  rw [norm_mul]
  nlinarith [hnum, ha2, h2, norm_nonneg a]

lemma my_f_cont (a b : ℝ) (hlo : ∀ δ, δ ∈ Set.Icc a b → δ ≠ 0)
    (hhi : ∀ δ, δ ∈ Set.Icc a b → |δ| < 1) : ContinuousOn myf (Set.Icc a b) := by
  have hz : ∀ δ ∈ Set.Icc a b, myz δ - 1 ≠ 0 := fun δ hd =>
    sub_ne_zero.mpr (myz_ne_one δ (hlo δ hd) (hhi δ hd))
  have ha : ∀ δ ∈ Set.Icc a b, mya δ ≠ 0 := fun δ hd => mya_ne_zero δ (hlo δ hd)
  have c0 : ContinuousOn (fun δ : ℝ => mya δ) (Set.Icc a b) :=
    (continuous_const.mul Complex.continuous_ofReal).continuousOn
  have c1 : ContinuousOn (fun δ : ℝ => myz δ) (Set.Icc a b) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have c2 : ContinuousOn (fun δ : ℝ => myz δ - 1) (Set.Icc a b) :=
    ContinuousOn.sub c1 continuousOn_const
  have c3 : ContinuousOn (fun δ : ℝ => (myz δ - 1)⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ c2 hz
  have c4 : ContinuousOn (fun δ : ℝ => (mya δ)⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ c0 ha
  exact ContinuousOn.sub c3 c4

lemma my_compact_bound (g : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ B : ℝ, ∀ δ, δ ∈ Set.Icc a b → ‖g δ‖ ≤ B := by
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hcn : ContinuousOn (fun x => ‖g x‖) (Set.Icc a b) := ContinuousOn.norm hg
  obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne hcn
  exact ⟨‖g x₀‖, fun δ hδ => hmax hδ⟩

lemma my_f_bound (W : ℝ) (_hW0 : 0 < W) (hW1 : W < 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, |δ| ≤ 2 * W → ‖myf δ‖ ≤ B := by
  set c : ℝ := 1 / 16 with hc
  have hc0 : 0 < c := by
    rw [hc]
    norm_num
  have hsmall : ∀ δ : ℝ, |δ| ≤ c → ‖myf δ‖ ≤ 2 := by
    intro δ hδ
    by_cases h0 : δ = 0
    · subst h0
      have : myf 0 = 0 := by simp [myf, myz, mya]
      rw [this]
      norm_num
    · have ha : mya δ ≠ 0 := mya_ne_zero δ h0
      have hnorm : ‖mya δ‖ ≤ 1 / 2 := by
        have e1 : mya δ = ((2 * Real.pi * δ : ℝ) : ℂ) * Complex.I := mya_eq δ
        rw [e1, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        have e2 : |(2 * Real.pi * δ : ℝ)| = 2 * Real.pi * |δ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
            abs_of_nonneg (le_of_lt Real.pi_pos)]
        rw [e2]
        have hδ' : |δ| ≤ 1 / 16 := by rwa [hc] at hδ
        nlinarith [Real.pi_pos, abs_nonneg δ, Real.pi_le_four]
      exact my_f_small (mya δ) ha hnorm
  by_cases hle : c ≤ 2 * W
  · have hcontp : ContinuousOn myf (Set.Icc c (2 * W)) :=
      my_f_cont c (2 * W)
        (fun δ hd => ne_of_gt (lt_of_lt_of_le hc0 hd.1))
        (fun δ hd => by
          have hge : 0 ≤ δ := le_of_lt (lt_of_lt_of_le hc0 hd.1)
          have hW1' : 2 * W < 1 := by linarith
          have h2 : δ ≤ 2 * W := hd.2
          rw [abs_of_nonneg hge]
          linarith)
    have hcontn : ContinuousOn myf (Set.Icc (-2 * W) (-c)) :=
      my_f_cont (-2 * W) (-c)
        (fun δ hd => by
          have hlt : δ < 0 := by linarith [hd.2, hc0]
          exact ne_of_lt hlt)
        (fun δ hd => by
          have hlt : δ < 0 := by linarith [hd.2, hc0]
          have hW1' : 2 * W < 1 := by linarith
          have h1 : -2 * W ≤ δ := hd.1
          rw [abs_of_neg hlt]
          linarith)
    obtain ⟨Bp, hBp⟩ := my_compact_bound myf c (2 * W) hle hcontp
    obtain ⟨Bn, hBn⟩ := my_compact_bound myf (-2 * W) (-c) (by linarith) hcontn
    refine ⟨max 2 (max Bp Bn), by positivity, fun δ hδ => ?_⟩
    by_cases hs : |δ| ≤ c
    · exact le_trans (hsmall δ hs) (le_max_left 2 (max Bp Bn))
    · have h1 : c < |δ| := lt_of_not_ge hs
      by_cases hp : 0 < δ
      · have h2 : |δ| = δ := abs_of_pos hp
        rw [h2] at h1
        have hmem : δ ∈ Set.Icc c (2 * W) := ⟨le_of_lt h1, le_trans (le_abs_self δ) hδ⟩
        exact le_trans (hBp δ hmem) (le_trans (le_max_left Bp Bn) (le_max_right 2 (max Bp Bn)))
      · have hneg : δ < 0 := by
          rcases lt_or_eq_of_le (le_of_not_gt hp) with h | h
          · exact h
          · exfalso
            rw [h, abs_zero] at hs
            exact hs hc0.le
        have h2 : |δ| = -δ := abs_of_neg hneg
        rw [h2] at h1
        have hmem : δ ∈ Set.Icc (-2 * W) (-c) :=
          ⟨by linarith [neg_le_of_abs_le hδ], by linarith [h1]⟩
        exact le_trans (hBn δ hmem) (le_trans (le_max_right Bp Bn) (le_max_right 2 (max Bp Bn)))
  · refine ⟨2, by norm_num, fun δ hδ => ?_⟩
    have hs : |δ| ≤ c := by
      by_contra hh
      have hlt : c < |δ| := lt_of_not_ge hh
      exact hle (le_trans hlt.le hδ)
    exact hsmall δ hs

theorem main : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∃ C : ℝ, ∀ (R : ℕ) (δ : ℝ), |δ| ≤ 2 * W →
    ‖(∑ n ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ))) -
        ∫ t in (0 : ℝ)..(R : ℝ), Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (δ : ℂ))‖ ≤ C := by
  intro W hW0 hW1
  obtain ⟨B, hB0, hB⟩ := my_f_bound W hW0 hW1
  refine ⟨2 * B, ?_⟩
  intro R δ hδ
  by_cases h0 : δ = 0
  · subst h0
    have hsum : (∑ n ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (0 : ℝ)))
        = (R : ℂ) := by
      simp
    have hint : (∫ t in (0 : ℝ)..(R : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (0 : ℝ))) = (R : ℂ) := by
      simp
    rw [hsum, hint]
    simp
    positivity
  · have hW1' : 2 * W < 1 := by linarith
    have hz : myz δ ≠ 1 := myz_ne_one δ h0 (lt_of_le_of_lt hδ hW1')
    have ha : mya δ ≠ 0 := mya_ne_zero δ h0
    have hsum := my_sum δ R hz
    have hint := my_integral δ R ha
    rw [hsum, hint]
    have alg : (myz δ ^ R - 1) / (myz δ - 1) - (myz δ ^ R - 1) / mya δ
        = (myz δ ^ R - 1) * myf δ := by
      rw [myf]
      simp only [div_eq_mul_inv]
      ring
    rw [alg, norm_mul]
    have hf := hB δ hδ
    have hzn : ‖myz δ ^ R - 1‖ ≤ 2 := by
      have h1 : ‖myz δ ^ R‖ = 1 := by rw [norm_pow, myz_norm, one_pow]
      have h2 := norm_sub_le (myz δ ^ R) 1
      rw [h1, norm_one] at h2
      linarith
    have := mul_le_mul hzn hf (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith


end SphereLib.Internal.Interval.DirichletKernelIntegralApproximation
