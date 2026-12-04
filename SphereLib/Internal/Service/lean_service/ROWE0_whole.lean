import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Service.lean_service.MOMID_whole
open Matrix

/-! leaf ROWE0_whole of blueprint ROWE0 -/

namespace SphereLib.Internal.Service.lean_service.ROWE0_whole

-- ROWE0_whole: 2π ∫_{-1}^{1} K² = (∑_l (2l+1) f_l²)/(4π)
-- with K t = ∑_{l<L+1} (2l+1)/(4π) * f l * P_l t.
-- Key input: Legendre orthogonality, already proved in the library:
--   SphereLib.Internal.Service.lean_service.MOMID_whole.MOMID_cross

theorem rowe_expand (L : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 =
    ∑ l ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
      ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
      ((2 * (k : ℝ) + 1) / (4 * Real.pi) * f k) *
      ((SphereLib.Slepian.legendrePoly l).eval t *
        (SphereLib.Slepian.legendrePoly k).eval t) := by
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem rowe_int (L : ℕ) (f : ℕ → ℝ) :
    (∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2) =
    ∑ l ∈ Finset.range (L + 1),
      ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) ^ 2 * (2 / (2 * (l : ℝ) + 1)) := by
  have hpoint : (fun t : ℝ =>
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2) =
      (fun t : ℝ =>
      ∑ l ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
        ((2 * (k : ℝ) + 1) / (4 * Real.pi) * f k) *
        ((SphereLib.Slepian.legendrePoly l).eval t *
          (SphereLib.Slepian.legendrePoly k).eval t)) := by
    funext t
    exact rowe_expand L f t
  have hcont (l k : ℕ) : Continuous (fun t : ℝ =>
      ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
      ((2 * (k : ℝ) + 1) / (4 * Real.pi) * f k) *
      ((SphereLib.Slepian.legendrePoly l).eval t *
        (SphereLib.Slepian.legendrePoly k).eval t)) := by
    fun_prop
  have hcontSum (l : ℕ) : Continuous (fun t : ℝ =>
      ∑ k ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
        ((2 * (k : ℝ) + 1) / (4 * Real.pi) * f k) *
        ((SphereLib.Slepian.legendrePoly l).eval t *
          (SphereLib.Slepian.legendrePoly k).eval t)) := by
    fun_prop
  have hdbl :
      (∫ t in (-1 : ℝ)..1,
        ∑ l ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
          ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
          ((2 * (k : ℝ) + 1) / (4 * Real.pi) * f k) *
          ((SphereLib.Slepian.legendrePoly l).eval t *
            (SphereLib.Slepian.legendrePoly k).eval t)) =
      ∑ l ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
        ((2 * (k : ℝ) + 1) / (4 * Real.pi) * f k) *
        (∫ t in (-1 : ℝ)..1,
          (SphereLib.Slepian.legendrePoly l).eval t *
            (SphereLib.Slepian.legendrePoly k).eval t) := by
    rw [intervalIntegral.integral_finsetSum (fun l hl => (hcontSum l).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl
    intro l hl
    rw [intervalIntegral.integral_finsetSum (fun k hk => (hcont l k).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul]
  have hcross :
      (∑ l ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
        ((2 * (k : ℝ) + 1) / (4 * Real.pi) * f k) *
        (∫ t in (-1 : ℝ)..1,
          (SphereLib.Slepian.legendrePoly l).eval t *
            (SphereLib.Slepian.legendrePoly k).eval t)) =
      ∑ l ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) ^ 2 * (2 / (2 * (l : ℝ) + 1)) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_eq_single l]
    · rw [SphereLib.Internal.Service.lean_service.MOMID_whole.MOMID_cross]
      simp only [if_true]
      ring
    · intro b hb hne
      rw [SphereLib.Internal.Service.lean_service.MOMID_whole.MOMID_cross]
      simp only [if_neg (Ne.symm hne)]
      ring
    · intro h
      exact (h hl).elim
  calc
    (∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2) =
      ∫ t in (-1 : ℝ)..1,
        ∑ l ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
          ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
          ((2 * (k : ℝ) + 1) / (4 * Real.pi) * f k) *
          ((SphereLib.Slepian.legendrePoly l).eval t *
            (SphereLib.Slepian.legendrePoly k).eval t) := by rw [hpoint]
    _ = ∑ l ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
        ((2 * (k : ℝ) + 1) / (4 * Real.pi) * f k) *
        (∫ t in (-1 : ℝ)..1,
          (SphereLib.Slepian.legendrePoly l).eval t *
            (SphereLib.Slepian.legendrePoly k).eval t) := hdbl
    _ = ∑ l ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) ^ 2 * (2 / (2 * (l : ℝ) + 1)) := hcross

theorem main : ∀ (L : ℕ) (f : ℕ → ℝ),
  let K : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t
  2 * Real.pi * ∫ t in (-1 : ℝ)..1, K t ^ 2 =
    (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l ^ 2) / (4 * Real.pi) := by
  intro L f
  change 2 * Real.pi * ∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 =
    (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l ^ 2) / (4 * Real.pi)
  rw [rowe_int, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l hl
  have hp : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h4 : (4 : ℝ) * Real.pi ≠ 0 := by positivity
  have h8 : (8 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
  field_simp [hp, hpi, h4, h8]
  ring


end SphereLib.Internal.Service.lean_service.ROWE0_whole
