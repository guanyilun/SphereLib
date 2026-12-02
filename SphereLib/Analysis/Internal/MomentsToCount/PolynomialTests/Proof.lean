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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! The proof of `MomentsToCount.PolynomialTests`. -/

namespace SphereLib.Analysis.Internal.MomentsToCount.PolynomialTests.Proof

lemma polynomialTests_integral_pow (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ k) = 1 / ((k : ℝ) + 1) := by
  let q : ℝ := (k : ℝ) + 1
  have hq : q ≠ 0 := by
    dsimp [q]
    positivity
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => y ^ (k + 1) / q) (x ^ k) x := by
    intro x hx
    convert (hasDerivAt_pow (k + 1) x).div_const q using 1 <;>
      simp [q, Nat.cast_add, Nat.cast_one] <;> field_simp [q] <;> ring
  have hint : IntervalIntegrable (fun x : ℝ => x ^ k) MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_pow (n := k) (μ := MeasureTheory.volume) (a := 0) (b := 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [q]

lemma polynomialTests_eval_support (p : Polynomial ℝ) (x : ℝ) :
    p.eval x = ∑ k ∈ p.support, p.coeff k * x ^ k := by
  calc
    p.eval x = (∑ k ∈ p.support, Polynomial.C (p.coeff k) * Polynomial.X ^ k).eval x :=
      congrArg (fun q : Polynomial ℝ => q.eval x) p.as_sum_support_C_mul_X_pow
    _ = ∑ k ∈ p.support, p.coeff k * x ^ k := by
      rw [Polynomial.eval_finsetSum]
      simp

lemma polynomialTests_integral_poly (p : Polynomial ℝ) :
    (∫ t in (0 : ℝ)..1, p.eval t) =
      ∑ k ∈ p.support, p.coeff k / ((k : ℝ) + 1) := by
  rw [show (fun t : ℝ => p.eval t) =
      (fun t => ∑ k ∈ p.support, p.coeff k * t ^ k) from funext (polynomialTests_eval_support p)]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul, polynomialTests_integral_pow]
    ring
  · intro k hk
    exact (intervalIntegral.intervalIntegrable_pow (n := k) (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 1)).const_mul (p.coeff k)

lemma polynomialTests_weighted_sum_identity
    (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
    (p : Polynomial ℝ) (L m : ℕ) :
    (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) =
      ∑ k ∈ p.support, p.coeff k *
        (∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) := by
  calc
    (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) =
        ∑ i : Fin (n L m), ∑ k ∈ p.support,
          p.coeff k * (lam L m i ^ (k + 1) * (1 - lam L m i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [polynomialTests_eval_support]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = ∑ k ∈ p.support, ∑ i : Fin (n L m),
          p.coeff k * (lam L m i ^ (k + 1) * (1 - lam L m i)) := by
      rw [Finset.sum_comm]
    _ = ∑ k ∈ p.support, p.coeff k *
          (∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]

lemma polynomialTests_weighted_error_identity
    (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
    (s : ℕ → ℝ) (c : ℝ) (p : Polynomial ℝ) (L m : ℕ) :
    (∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) / s L -
        c * (∫ t in (0 : ℝ)..1, p.eval t) =
      ∑ k ∈ p.support, p.coeff k *
        ((∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) / s L -
          c / ((k : ℝ) + 1)) := by
  rw [polynomialTests_weighted_sum_identity, polynomialTests_integral_poly]
  rw [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma polynomialTests_eventually_finset
    (P : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → Prop) (S : Finset ℕ)
    (H : ∀ k, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m → R L m k) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m → ∀ k ∈ S, R L m k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      filter_upwards [] with L m hm k hk
      simp at hk
  | @insert k S hk ih =>
      filter_upwards [H k, ih] with L hL hS m hm j hj
      simp only [Finset.mem_insert] at hj
      rcases hj with h | h
      · subst j
        exact hL m hm
      · exact hS m hm j h

theorem main :
    ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
      (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
      (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
      (∀ k : ℕ, ∀ η : ℝ, 0 < η →
        ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
          |(∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) / s L -
              c / ((k : ℝ) + 1)| ≤ η) →
      ∀ p : Polynomial ℝ, ∀ η : ℝ, 0 < η →
        ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
          |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) / s L -
              c * (∫ t in (0 : ℝ)..1, p.eval t)| ≤ η := by
  intro n lam P s c hbound hmom p η hη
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
      |(∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) / s L -
          c / ((k : ℝ) + 1)| ≤ δ := by
    intro k
    exact hmom k δ hδ
  have hsimul := polynomialTests_eventually_finset P
    (fun (L m k : ℕ) => |(∑ i : Fin (n L m), lam L m i ^ (k + 1) *
      (1 - lam L m i)) / s L - c / ((k : ℝ) + 1)| ≤ δ)
    p.support hR
  have hbound_sum : A * δ ≤ η := by
    have hden : 0 < A + 1 := by linarith
    calc
      A * δ ≤ (A + 1) * δ := by
        exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ)
      _ = η := by
        dsimp [δ]
        field_simp
  filter_upwards [hsimul] with L hL m hm
  have hmoments : ∀ k : ℕ, k ∈ p.support →
      |(∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) / s L -
          c / ((k : ℝ) + 1)| ≤ δ := hL m hm
  have herr : |∑ k ∈ p.support, p.coeff k *
      ((∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) / s L -
        c / ((k : ℝ) + 1))| ≤ η := by
    calc
      _ ≤ ∑ k ∈ p.support, |p.coeff k *
          ((∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) / s L -
            c / ((k : ℝ) + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ p.support, |p.coeff k| *
          |(∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) / s L -
            c / ((k : ℝ) + 1)| := by simp [abs_mul]
      _ ≤ ∑ k ∈ p.support, |p.coeff k| * δ := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (hmoments k hk) (abs_nonneg _)
      _ = A * δ := by
        dsimp [A]
        rw [← Finset.sum_mul]
      _ ≤ η := hbound_sum
  calc
    |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * p.eval (lam L m i)) / s L -
        c * (∫ t in (0 : ℝ)..1, p.eval t)| =
      |∑ k ∈ p.support, p.coeff k *
          ((∑ i : Fin (n L m), lam L m i ^ (k + 1) * (1 - lam L m i)) / s L -
            c / ((k : ℝ) + 1))| := by
      rw [polynomialTests_weighted_error_identity]
    _ ≤ η := herr


end SphereLib.Analysis.Internal.MomentsToCount.PolynomialTests.Proof
