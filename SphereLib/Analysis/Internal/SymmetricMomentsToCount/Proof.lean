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
import SphereLib.Analysis.Internal.MomentsToCount.PolynomialTests.Proof
import SphereLib.Analysis.Internal.MomentsToCount.Proof

/-! The proof of `SymmetricMomentsToCount`. -/

namespace SphereLib.Analysis.Internal.SymmetricMomentsToCount.Proof

theorem msym_poly_sum_identity
    (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
    (p : Polynomial ℝ) (L m : ℕ) :
    (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
        p.eval (lam L m i * (1 - lam L m i))) =
      ∑ k ∈ p.support, p.coeff k *
        (∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (k + 1)) := by
  calc
    (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
        p.eval (lam L m i * (1 - lam L m i))) =
      ∑ i : Fin (n L m), ∑ k ∈ p.support,
        p.coeff k * (lam L m i * (1 - lam L m i)) ^ (k + 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [SphereLib.Analysis.Internal.MomentsToCount.PolynomialTests.Proof.polynomialTests_eval_support]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ = ∑ k ∈ p.support, ∑ i : Fin (n L m),
          p.coeff k * (lam L m i * (1 - lam L m i)) ^ (k + 1) := by
          rw [Finset.sum_comm]
    _ = ∑ k ∈ p.support, p.coeff k *
          (∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (k + 1)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]

theorem msym_poly_integral_identity (p : Polynomial ℝ) :
    (∫ t in (0 : ℝ)..1, p.eval (t * (1 - t))) =
      ∑ k ∈ p.support, p.coeff k *
        (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ k) := by
  have heval : (fun t : ℝ => p.eval (t * (1 - t))) =
      (fun t => ∑ k ∈ p.support, p.coeff k * (t * (1 - t)) ^ k) := by
    funext t
    exact SphereLib.Analysis.Internal.MomentsToCount.PolynomialTests.Proof.polynomialTests_eval_support p (t * (1 - t))
  rw [heval, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul]
  · intro k hk
    have hc : Continuous (fun t : ℝ => p.coeff k * (t * (1 - t)) ^ k) := by
      fun_prop
    exact hc.intervalIntegrable 0 1

theorem msym_poly_error_identity
    (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
    (s : ℕ → ℝ) (c : ℝ) (p : Polynomial ℝ) (L m : ℕ) :
    (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
        p.eval (lam L m i * (1 - lam L m i))) / s L -
        c * (∫ t in (0 : ℝ)..1, p.eval (t * (1 - t))) =
      ∑ k ∈ p.support, p.coeff k *
        ((∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (k + 1)) / s L -
          c * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ k)) := by
  rw [msym_poly_sum_identity, msym_poly_integral_identity]
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem msym_poly_test
    (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
    (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ)
    (hmom : ∀ j : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
        |(∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (j + 1)) / s L -
          c * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j)| ≤ η)
    (p : Polynomial ℝ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
      |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
          p.eval (lam L m i * (1 - lam L m i))) / s L -
        c * (∫ t in (0 : ℝ)..1, p.eval (t * (1 - t)))| ≤ η := by
  classical
  let A : ℝ := ∑ k ∈ p.support, |p.coeff k|
  let δ : ℝ := η / (A + 1)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg fun k hk => abs_nonneg (p.coeff k)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hη (by linarith)
  have hR : ∀ k : ℕ, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
      |(∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (k + 1)) / s L -
        c * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ k)| ≤ δ := by
    intro k
    exact hmom k δ hδ
  have hsimul := SphereLib.Analysis.Internal.MomentsToCount.PolynomialTests.Proof.polynomialTests_eventually_finset P
    (fun L m k =>
      |(∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (k + 1)) / s L -
        c * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ k)| ≤ δ)
    p.support hR
  have hAδ : A * δ ≤ η := by
    have hδ0 : 0 ≤ δ := le_of_lt hδ
    calc
      A * δ ≤ (A + 1) * δ := by
        apply mul_le_mul_of_nonneg_right
        · linarith
        · exact hδ0
      _ = η := by
        dsimp [δ]
        field_simp
  filter_upwards [hsimul] with L hL
  intro m hm
  have hterms :
      |∑ k ∈ p.support, p.coeff k *
          ((∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (k + 1)) / s L -
            c * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ k))| ≤ A * δ := by
    calc
      |∑ k ∈ p.support, p.coeff k *
          ((∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (k + 1)) / s L -
            c * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ k))|
        ≤ ∑ k ∈ p.support, |p.coeff k *
          ((∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (k + 1)) / s L -
            c * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ p.support, |p.coeff k| * δ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hL m hm k hk) (abs_nonneg _)
      _ = A * δ := by
        dsimp [A]
        rw [Finset.sum_mul]
  rw [msym_poly_error_identity]
  exact le_trans hterms hAδ

noncomputable def msymRhoFun (x : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * x)) / 2

theorem msym_rho (t : ℝ) :
    (1 - Real.sqrt (1 - 4 * (t * (1 - t)))) / 2 = min t (1 - t) := by
  have hs : 1 - 4 * (t * (1 - t)) = (1 - 2 * t) ^ 2 := by ring
  rw [hs, Real.sqrt_sq_eq_abs]
  by_cases ht : t ≤ 1 / 2
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * t), min_eq_left (by linarith : t ≤ 1 - t)]
    ring
  · have ht' : 1 / 2 < t := lt_of_not_ge ht
    rw [abs_of_neg (by linarith : 1 - 2 * t < 0), min_eq_right (by linarith : 1 - t ≤ t)]
    ring

theorem msym_test
    (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
    (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ)
    (hbound : ∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1)
    (hpos : ∀ᶠ L : ℕ in Filter.atTop, 0 < s L)
    (hmom : ∀ j : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
        |(∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (j + 1)) / s L -
          c * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j)| ≤ η)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsym : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (1 - t) = f t)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
      |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)) / s L -
        c * (∫ t in (0 : ℝ)..1, f t)| ≤ η := by
  have δpos : 0 < η / (3 * (|c| + 2)) := by positivity
  let δ : ℝ := η / (3 * (|c| + 2))
  let h : ℝ → ℝ := fun x => f (msymRhoFun x)
  have hmsymRho : Continuous msymRhoFun := by fun_prop [msymRhoFun]
  have hmsymRhomaps : Set.MapsTo msymRhoFun (Set.Icc (0 : ℝ) (1 / 4)) (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    have hxarg : 0 ≤ 1 - 4 * x ∧ 1 - 4 * x ≤ 1 := by constructor <;> nlinarith [hx.1, hx.2]
    have hroot0 : 0 ≤ Real.sqrt (1 - 4 * x) := Real.sqrt_nonneg _
    have hroot2 : Real.sqrt (1 - 4 * x) ^ 2 = 1 - 4 * x := Real.sq_sqrt hxarg.1
    have hroot1 : Real.sqrt (1 - 4 * x) ≤ 1 := by nlinarith
    constructor <;> dsimp [msymRhoFun] <;> nlinarith
  have hhcont : ContinuousOn h (Set.Icc (0 : ℝ) (1 / 4)) := by
    dsimp [h]
    exact hf.comp hmsymRho.continuousOn hmsymRhomaps
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (1 / 4) h hhcont δ δpos
  have hpoly := msym_poly_test n lam P s c hmom p (η / 3) (by positivity)
  have hmass : ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
      |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L - c| ≤ 1 := by
    have h := hmom 0 1 (by norm_num)
    filter_upwards [h] with L hL m hm
    simpa using hL m hm
  have hcal : δ * (|c| + 1) + η / 3 + |c| * δ ≤ η := by
    dsimp [δ]
    have h1 : (η / (3 * (|c| + 2))) * (|c| + 1) +
        |c| * (η / (3 * (|c| + 2))) =
        η * ((2 * |c| + 1) / (3 * (|c| + 2))) := by
      field_simp
      ring
    have h2 : (2 * |c| + 1) / (3 * (|c| + 2)) ≤ 2 / 3 := by
      have hden : 0 < 3 * (|c| + 2) := by positivity
      exact (div_le_div_iff₀ hden (by norm_num)).2 (by nlinarith [abs_nonneg c])
    have h3 : η * ((2 * |c| + 1) / (3 * (|c| + 2))) ≤ η * (2 / 3) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hη)
    have h4 : η * (2 / 3) + η / 3 = η := by ring
    linarith
  filter_upwards [hpos, hpoly, hmass] with L hLpos hpolyL hmassL
  intro m hm
  have hpL : |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
        p.eval (lam L m i * (1 - lam L m i))) / s L -
      c * (∫ t in (0 : ℝ)..1, p.eval (t * (1 - t)))| ≤ η / 3 := hpolyL m hm
  have hmL : |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L - c| ≤ 1 := hmassL m hm
  have hbs : (∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L ≤ |c| + 1 := by
    have h := (abs_le.mp hmL).2
    linarith [le_abs_self c]
  have hsig (i : Fin (n L m)) :
      0 ≤ lam L m i * (1 - lam L m i) ∧ lam L m i * (1 - lam L m i) ≤ 1 / 4 := by
    have hb := hbound L m i
    constructor <;> nlinarith [sq_nonneg (lam L m i - 1 / 2)]
  have hq (i : Fin (n L m)) :
      msymRhoFun (lam L m i * (1 - lam L m i)) = min (lam L m i) (1 - lam L m i) := by
    simpa [msymRhoFun] using msym_rho (lam L m i)
  have hsymmin (i : Fin (n L m)) :
      f (min (lam L m i) (1 - lam L m i)) = f (lam L m i) := by
    by_cases hi : lam L m i ≤ 1 / 2
    · rw [min_eq_left (by linarith : lam L m i ≤ 1 - lam L m i)]
    · have hi' : 1 / 2 < lam L m i := lt_of_not_ge hi
      rw [min_eq_right (by linarith : 1 - lam L m i ≤ lam L m i)]
      have hmem : 1 - lam L m i ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [(hbound L m i).1, (hbound L m i).2]
      have hsymv := hsym (1 - lam L m i) hmem
      have hid : 1 - (1 - lam L m i) = lam L m i := by ring
      rw [hid] at hsymv
      exact hsymv.symm
  have heq :
      (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)) -
        (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
          p.eval (lam L m i * (1 - lam L m i))) =
      ∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
        (f (lam L m i) - p.eval (lam L m i * (1 - lam L m i))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hterm :
      |∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
          (f (lam L m i) - p.eval (lam L m i * (1 - lam L m i)))| ≤
        (∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) * δ := by
    have h1 := Finset.abs_sum_le_sum_abs
      (fun i : Fin (n L m) => lam L m i * (1 - lam L m i) *
        (f (lam L m i) - p.eval (lam L m i * (1 - lam L m i)))) Finset.univ
    calc
      |∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
          (f (lam L m i) - p.eval (lam L m i * (1 - lam L m i)))|
        ≤ ∑ i : Fin (n L m), |lam L m i * (1 - lam L m i) *
          (f (lam L m i) - p.eval (lam L m i * (1 - lam L m i)))| := by
            simpa using h1
      _ ≤ ∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * δ := by
            apply Finset.sum_le_sum
            intro i hi
            have hfi' : |f (lam L m i) - p.eval (lam L m i * (1 - lam L m i))| < δ := by
              have htemp := hp (lam L m i * (1 - lam L m i)) ⟨(hsig i).1, (hsig i).2⟩
              have htemp' : |p.eval (lam L m i * (1 - lam L m i)) - f (lam L m i)| < δ := by
                simpa [h, hq i, hsymmin i, δ] using htemp
              simpa only [abs_sub_comm] using htemp' 
            rw [abs_mul, abs_of_nonneg (hsig i).1]
            exact mul_le_mul_of_nonneg_left hfi'.le (hsig i).1
      _ = (∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) * δ :=
            (Finset.sum_mul _ _ _).symm
  have hterm1 :
      |((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)) -
        (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
          p.eval (lam L m i * (1 - lam L m i)))) / s L| ≤ δ * (|c| + 1) := by
    have hs : 0 < s L := hLpos
    rw [heq, abs_div, abs_of_pos hs]
    have h1 :
        |∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
          (f (lam L m i) - p.eval (lam L m i * (1 - lam L m i)))| / s L ≤
        ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) * δ) / s L :=
      div_le_div_of_nonneg_right hterm (le_of_lt hs)
    have h2 :
        ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) * δ) / s L =
          δ * ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L) := by
      field_simp
    have h3 : δ * ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i)) / s L) ≤
        δ * (|c| + 1) := mul_le_mul_of_nonneg_left hbs (le_of_lt δpos)
    linarith
  have hintP : IntervalIntegrable (fun t : ℝ => p.eval (t * (1 - t))) MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun t : ℝ => p.eval (t * (1 - t))) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hintF : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hf
  have hpoint : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ‖p.eval (t * (1 - t)) - f t‖ ≤ δ := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    have hsig' : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 := by
      constructor <;> nlinarith [sq_nonneg (t - 1 / 2), ht'.1, ht'.2]
    have hq' : msymRhoFun (t * (1 - t)) = min t (1 - t) := msym_rho t
    have hsym' : f (min t (1 - t)) = f t := by
      by_cases ht2 : t ≤ 1 / 2
      · rw [min_eq_left (by linarith : t ≤ 1 - t)]
      · have ht3 : 1 / 2 < t := lt_of_not_ge ht2
        rw [min_eq_right (by linarith : 1 - t ≤ t)]
        have hmem : 1 - t ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [ht'.1, ht'.2]
        have hsymv := hsym (1 - t) hmem
        have hid : 1 - (1 - t) = t := by ring
        rw [hid] at hsymv
        exact hsymv.symm
    have h0 := hp (t * (1 - t)) ⟨hsig'.1, hsig'.2⟩
    have h' : |p.eval (t * (1 - t)) - f t| < δ := by
      change |p.eval (t * (1 - t)) - f (msymRhoFun (t * (1 - t)))| < δ at h0
      rw [hq'] at h0
      rw [hsym'] at h0
      exact h0
    simpa [Real.norm_eq_abs] using h'.le
  have hpf : |(∫ t in (0 : ℝ)..1, p.eval (t * (1 - t))) -
      (∫ t in (0 : ℝ)..1, f t)| ≤ δ := by
    have hdiff :
        (∫ t in (0 : ℝ)..1, p.eval (t * (1 - t))) -
          (∫ t in (0 : ℝ)..1, f t) =
        ∫ t in (0 : ℝ)..1, p.eval (t * (1 - t)) - f t :=
      (intervalIntegral.integral_sub hintP hintF).symm
    rw [hdiff, ← Real.norm_eq_abs]
    have hpointIoc : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖p.eval (t * (1 - t)) - f t‖ ≤ δ := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
      exact hpoint t (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht')
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := δ) hpointIoc
    simpa using hnorm
  have hterm3 :
      |c * (∫ t in (0 : ℝ)..1, p.eval (t * (1 - t))) -
        c * (∫ t in (0 : ℝ)..1, f t)| ≤ |c| * δ := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hpf (abs_nonneg c)
  let u : ℝ := ((∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)) -
      (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
        p.eval (lam L m i * (1 - lam L m i)))) / s L
  let v : ℝ := (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) *
        p.eval (lam L m i * (1 - lam L m i))) / s L -
      c * (∫ t in (0 : ℝ)..1, p.eval (t * (1 - t)))
  let w : ℝ := c * (∫ t in (0 : ℝ)..1, p.eval (t * (1 - t))) -
      c * (∫ t in (0 : ℝ)..1, f t)
  have hsplit :
      (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)) / s L -
        c * (∫ t in (0 : ℝ)..1, f t) = u + v + w := by
    dsimp [u, v, w]
    have hs : s L ≠ 0 := ne_of_gt hLpos
    field_simp
    ring
  rw [hsplit]
  change |u + v + w| ≤ η
  have huv : |u + v| ≤ |u| + |v| := abs_add_le _ _
  have huvW : |u + v + w| ≤ |u + v| + |w| := abs_add_le _ _
  have hu : |u| ≤ δ * (|c| + 1) := by simpa [u] using hterm1
  have hv : |v| ≤ η / 3 := by simpa [v] using hpL
  have hw : |w| ≤ |c| * δ := by simpa [w] using hterm3
  linarith [huv, huvW, hu, hv, hw, hcal]


theorem msym_mcountUp_reflect (a γ t : ℝ) :
    SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountUp a γ (1 - t) =
      SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountDown (1 - a) γ t := by
  unfold SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountUp
    SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountDown
  rw [show (1 - t - a) / γ = ((1 - a) - t) / γ by ring]

theorem msym_mcountDown_reflect (a γ t : ℝ) :
    SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountDown a γ (1 - t) =
      SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountUp (1 - a) γ t := by
  unfold SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountUp
    SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountDown
  rw [show (a - (1 - t)) / γ = (t - (1 - a)) / γ by ring]

theorem msym_mcountLower_reflect (ε γ t : ℝ) :
    SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountLower ε γ (1 - t) =
      SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountLower ε γ t := by
  unfold SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountLower
  rw [msym_mcountUp_reflect, msym_mcountDown_reflect]
  rw [show 1 - (1 - ε) = ε by ring]
  rw [show (1 - t) * (1 - (1 - t)) = t * (1 - t) by ring]
  ring

theorem msym_mcountUpper_reflect (ε γ t : ℝ) :
    SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountUpper ε γ (1 - t) =
      SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountUpper ε γ t := by
  unfold SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountUpper
  rw [msym_mcountUp_reflect, msym_mcountDown_reflect]
  rw [show 1 - (ε - γ) = 1 - ε + γ by ring]
  rw [show 1 - (1 - ε + γ) = ε - γ by ring]
  rw [show (1 - t) * (1 - (1 - t)) = t * (1 - t) by ring]
  ring

theorem msym_cutoffs (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∀ τ : ℝ, 0 < τ →
      ∃ f g : ℝ → ℝ,
        ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧
        ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          t * (1 - t) * f t ≤ (if ε < t ∧ t < 1 - ε then (1 : ℝ) else 0) ∧
          (if ε < t ∧ t < 1 - ε then (1 : ℝ) else 0) ≤ t * (1 - t) * g t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, f (1 - t) = f t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, g (1 - t) = g t) ∧
        |(∫ t in (0 : ℝ)..1, f t) - 2 * Real.log ((1 - ε) / ε)| ≤ τ ∧
        |(∫ t in (0 : ℝ)..1, g t) - 2 * Real.log ((1 - ε) / ε)| ≤ τ := by
  intro τ hτ
  let γ : ℝ := min (min (ε / 2) ((1 - 2 * ε) / 2)) (τ * ε ^ 2 / 32)
  have hγ1pos : 0 < ε / 2 := by positivity
  have hγ2pos : 0 < (1 - 2 * ε) / 2 := by linarith
  have hγ3pos : 0 < τ * ε ^ 2 / 32 := by positivity
  have hγ : 0 < γ := by
    dsimp [γ]
    exact lt_min (lt_min hγ1pos hγ2pos) hγ3pos
  have hγ1 : γ ≤ ε / 2 := by
    dsimp [γ]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hγ2 : γ ≤ (1 - 2 * ε) / 2 := by
    dsimp [γ]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hγ3 : γ ≤ τ * ε ^ 2 / 32 := by
    dsimp [γ]
    exact min_le_right _ _
  have hsmall : 8 * γ / ε ^ 2 ≤ τ := by
    apply (div_le_iff₀ (by positivity : 0 < ε ^ 2)).2
    nlinarith [hγ3, hτ, sq_pos_of_pos hε]
  refine ⟨SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountLower ε γ,
    SphereLib.Analysis.Internal.MomentsToCount.Proof.mcountUpper ε γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (SphereLib.Analysis.Internal.MomentsToCount.Proof.mcount_cont_aux hε
      (by linarith) hγ).continuousOn
  · exact (SphereLib.Analysis.Internal.MomentsToCount.Proof.mcount_cont_aux
      (by linarith : 0 < ε - γ) (by linarith : 1 - ε + γ < 1) hγ).continuousOn
  · intro t ht
    exact SphereLib.Analysis.Internal.MomentsToCount.Proof.mcount_sandwich ε γ hε hγ t ht
  · intro t ht
    exact msym_mcountLower_reflect ε γ t
  · intro t ht
    exact msym_mcountUpper_reflect ε γ t
  · have hgap := SphereLib.Analysis.Internal.MomentsToCount.Proof.mcount_gap_lower
      ε γ hε hεhalf hγ hγ1 hγ2
    exact le_trans hgap hsmall
  · have hgap := SphereLib.Analysis.Internal.MomentsToCount.Proof.mcount_gap_upper
      ε γ hε hεhalf hγ hγ1 hγ2
    exact le_trans hgap hsmall

theorem main : ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
  (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
  (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
  (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
  (∀ j : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |(∑ i, (lam L m i * (1 - lam L m i)) ^ (j + 1)) / s L -
      c * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j| ≤ η) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
    |((Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L -
      2 * c * Real.log ((1 - ε) / ε)| ≤ η := by
  intro n lam P s c hbound hpos hmom ε hε hεhalf η hη
  let τ : ℝ := η / (4 * (|c| + 1))
  have hτ : 0 < τ := by
    dsimp [τ]
    positivity
  obtain ⟨f, g, hf, hg, hbr, hfsym, hgsym, hfi, hgi⟩ :=
    msym_cutoffs ε hε hεhalf τ hτ
  have hfev := msym_test n lam P s c hbound hpos hmom f hf hfsym (η / 4) (by positivity)
  have hgev := msym_test n lam P s c hbound hpos hmom g hg hgsym (η / 4) (by positivity)
  have hfrac : |c| / (4 * (|c| + 1)) ≤ (1 : ℝ) / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (|c| + 1))).2
    nlinarith [abs_nonneg c]
  have hτbound : |c| * τ ≤ η / 4 := by
    calc
      |c| * τ = η * (|c| / (4 * (|c| + 1))) := by
        dsimp [τ]
        ring
      _ ≤ η * ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hfrac hη.le
      _ = η / 4 := by ring
  let J : ℝ := 2 * Real.log ((1 - ε) / ε)
  have hcenter : c * J = 2 * c * Real.log ((1 - ε) / ε) := by
    dsimp [J]
    ring
  have hcf : |c * (∫ t in (0 : ℝ)..1, f t) - c * J| ≤ η / 4 := by
    calc
      |c * (∫ t in (0 : ℝ)..1, f t) - c * J| =
          |c| * |(∫ t in (0 : ℝ)..1, f t) - J| := by rw [← mul_sub, abs_mul]
      _ ≤ |c| * τ := mul_le_mul_of_nonneg_left hfi (abs_nonneg c)
      _ ≤ η / 4 := hτbound
  have hcg : |c * (∫ t in (0 : ℝ)..1, g t) - c * J| ≤ η / 4 := by
    calc
      |c * (∫ t in (0 : ℝ)..1, g t) - c * J| =
          |c| * |(∫ t in (0 : ℝ)..1, g t) - J| := by rw [← mul_sub, abs_mul]
      _ ≤ |c| * τ := mul_le_mul_of_nonneg_left hgi (abs_nonneg c)
      _ ≤ η / 4 := hτbound
  filter_upwards [hpos, hfev, hgev] with L hLpos hfe hge
  intro m hPm
  let pred : Fin (n L m) → Prop := fun i =>
    ε < lam L m i ∧ lam L m i < 1 - ε
  let sf : ℝ := ∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)
  let sg : ℝ := ∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * g (lam L m i)
  let count : ℝ := ((Finset.univ.filter pred).card : ℝ)
  have hlowSum : sf ≤ ∑ i : Fin (n L m), if pred i then (1 : ℝ) else 0 := by
    dsimp [sf]
    apply Finset.sum_le_sum
    intro i hi
    exact (hbr (lam L m i) ⟨(hbound L m i).1, (hbound L m i).2⟩).1
  have hhighSum : (∑ i : Fin (n L m), if pred i then (1 : ℝ) else 0) ≤ sg := by
    dsimp [sg]
    apply Finset.sum_le_sum
    intro i hi
    exact (hbr (lam L m i) ⟨(hbound L m i).1, (hbound L m i).2⟩).2
  have hcount : count = ∑ i : Fin (n L m), if pred i then (1 : ℝ) else 0 := by
    dsimp [count, pred]
    simp
  have hlow : sf / s L ≤ count / s L := by
    rw [hcount]
    exact div_le_div_of_nonneg_right hlowSum hLpos.le
  have hhigh : count / s L ≤ sg / s L := by
    rw [hcount]
    exact div_le_div_of_nonneg_right hhighSum hLpos.le
  have hfe' : |sf / s L - c * (∫ t in (0 : ℝ)..1, f t)| ≤ η / 4 := by
    simpa [sf] using hfe m hPm
  have hge' : |sg / s L - c * (∫ t in (0 : ℝ)..1, g t)| ≤ η / 4 := by
    simpa [sg] using hge m hPm
  have hflo : c * J - η / 4 ≤ c * (∫ t in (0 : ℝ)..1, f t) := by
    have h := (abs_le.mp hcf).1
    linarith
  have hghi : c * (∫ t in (0 : ℝ)..1, g t) ≤ c * J + η / 4 := by
    have h := (abs_le.mp hcg).2
    linarith
  have hflow : c * (∫ t in (0 : ℝ)..1, f t) - η / 4 ≤ sf / s L := by
    have h := (abs_le.mp hfe').1
    linarith
  have hghigh : sg / s L ≤ c * (∫ t in (0 : ℝ)..1, g t) + η / 4 := by
    have h := (abs_le.mp hge').2
    linarith
  have hresultlo : c * J - η ≤ count / s L := by linarith
  have hresulthi : count / s L ≤ c * J + η := by linarith
  have hfinal : |count / s L - c * J| ≤ η := by
    apply abs_le.mpr
    constructor <;> linarith
  simpa [count, hcenter] using hfinal


end SphereLib.Analysis.Internal.SymmetricMomentsToCount.Proof
