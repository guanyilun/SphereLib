import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
open Matrix

/-! leaf ROWE1_whole of blueprint ROWE1 -/

namespace SphereLib.Internal.Service.lean_service.ROWE1_whole

def roweG (L : ℕ) (f : ℕ → ℝ) (l : ℕ) : ℝ := if l ≤ L then f l else 0

theorem rowe_g_of_le (L : ℕ) (f : ℕ → ℝ) (l : ℕ) (h : l ≤ L) : roweG L f l = f l :=
  if_pos h

theorem rowe_g_succ_zero (L : ℕ) (f : ℕ → ℝ) : roweG L f (L + 1) = 0 :=
  if_neg (Nat.not_succ_le_self L)

theorem rowe_abel (N : ℕ) (F G : ℕ → ℝ) :
    (∑ k ∈ Finset.range (N + 1), (G k - G (k + 1)) * (∑ l ∈ Finset.range (k + 1), F l)) =
      ∑ l ∈ Finset.range (N + 1), F l * (G l - G (N + 1)) := by
  induction N with
  | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      ring
  | succ N ih =>
      have hinner : (∑ l ∈ Finset.range (N + 1 + 1), F l) =
          (∑ l ∈ Finset.range (N + 1), F l) + F (N + 1) := Finset.sum_range_succ _ _
      have hsplit : (∑ l ∈ Finset.range (N + 1 + 1), F l * (G l - G (N + 1 + 1))) =
          (∑ l ∈ Finset.range (N + 1), F l * (G l - G (N + 1 + 1))) +
            F (N + 1) * (G (N + 1) - G (N + 1 + 1)) := Finset.sum_range_succ _ _
      have hA : (∑ l ∈ Finset.range (N + 1), F l * (G l - G (N + 1))) +
          (G (N + 1) - G (N + 1 + 1)) * (∑ l ∈ Finset.range (N + 1), F l) =
          ∑ l ∈ Finset.range (N + 1), F l * (G l - G (N + 1 + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      have hkey : (∑ l ∈ Finset.range (N + 1), F l * (G l - G (N + 1))) +
          ((G (N + 1) - G (N + 1 + 1)) * (∑ l ∈ Finset.range (N + 1), F l) +
            (G (N + 1) - G (N + 1 + 1)) * F (N + 1)) =
          (∑ l ∈ Finset.range (N + 1), F l * (G l - G (N + 1 + 1))) +
            F (N + 1) * (G (N + 1) - G (N + 1 + 1)) := by
        rw [← add_assoc, hA]
        ring
      rw [Finset.sum_range_succ, hinner, mul_add, ih, hkey, hsplit]

theorem rowe_int_SP (L : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    (∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) *
          (SphereLib.Slepian.legendrePoly m).eval t) = 2 * roweG L f m := by
  have hint (l : ℕ) : IntervalIntegrable
      (fun t : ℝ => (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t *
          (SphereLib.Slepian.legendrePoly m).eval t)
      MeasureTheory.volume (-1) 1 :=
    ((continuous_const.mul (Polynomial.continuous _)).mul
      (Polynomial.continuous _)).intervalIntegrable _ _
  have hterm (l : ℕ) :
      (∫ t in (-1 : ℝ)..1, (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t *
          (SphereLib.Slepian.legendrePoly m).eval t) = if l = m then 2 * f l else 0 := by
    have hre : (fun t : ℝ => (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t *
          (SphereLib.Slepian.legendrePoly m).eval t)
        = (fun t : ℝ => (2 * (l : ℝ) + 1) * f l *
          ((SphereLib.Slepian.legendrePoly l).eval t *
            (SphereLib.Slepian.legendrePoly m).eval t)) := by
      funext t
      ring
    rw [hre, intervalIntegral.integral_const_mul,
      SphereLib.Slepian.Internal.KernelMoment.Proof.MOMID_cross]
    by_cases h : l = m
    · subst h
      simp only [if_true]
      have hne : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    · simp [h]
  have hpoint (t : ℝ) :
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) *
          (SphereLib.Slepian.legendrePoly m).eval t =
      ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t *
          (SphereLib.Slepian.legendrePoly m).eval t :=
    Finset.sum_mul _ _ _
  have hsum : (∑ l ∈ Finset.range (L + 1), (if l = m then 2 * f l else 0))
      = 2 * roweG L f m := by
    rw [Finset.sum_ite_eq' (Finset.range (L + 1)) m (fun l => 2 * f l)]
    by_cases h2 : m ≤ L
    · have hmem : m ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
      rw [if_pos hmem, rowe_g_of_le L f m h2]
    · have hmem : ¬ m ∈ Finset.range (L + 1) := by
        intro h
        exact h2 (Nat.le_of_lt_succ (Finset.mem_range.mp h))
      rw [if_neg hmem]
      show (0 : ℝ) = 2 * (if m ≤ L then f m else 0)
      rw [if_neg h2]
      ring
  calc
    (∫ t in (-1 : ℝ)..1,
        (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) *
            (SphereLib.Slepian.legendrePoly m).eval t) =
      ∫ t in (-1 : ℝ)..1,
        ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t *
            (SphereLib.Slepian.legendrePoly m).eval t := by
              exact intervalIntegral.integral_congr (fun t _ => hpoint t)
    _ = ∑ l ∈ Finset.range (L + 1),
        ∫ t in (-1 : ℝ)..1, (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t *
            (SphereLib.Slepian.legendrePoly m).eval t := by
              rw [intervalIntegral.integral_finsetSum (s := Finset.range (L + 1))
                (fun l hl => hint l)]
    _ = ∑ l ∈ Finset.range (L + 1), (if l = m then 2 * f l else 0) := by
              exact Finset.sum_congr rfl (fun l _ => hterm l)
    _ = 2 * roweG L f m := hsum

theorem rowe_int_S_diff (L : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    (∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) *
          ((SphereLib.Slepian.legendrePoly k).eval t -
            (SphereLib.Slepian.legendrePoly (k + 1)).eval t)) =
    2 * (roweG L f k - roweG L f (k + 1)) := by
  have hcont : Continuous fun t : ℝ =>
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) := by
    fun_prop
  have h1 : IntervalIntegrable
      (fun t : ℝ => (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) *
          (SphereLib.Slepian.legendrePoly k).eval t)
      MeasureTheory.volume (-1) 1 :=
    (hcont.mul (Polynomial.continuous _)).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun t : ℝ => (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) *
          (SphereLib.Slepian.legendrePoly (k + 1)).eval t)
      MeasureTheory.volume (-1) 1 :=
    (hcont.mul (Polynomial.continuous _)).intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
    (f := fun t : ℝ => (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) *
          (SphereLib.Slepian.legendrePoly k).eval t)
    (g := fun t : ℝ => (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) *
          (SphereLib.Slepian.legendrePoly (k + 1)).eval t)
    (a := (-1 : ℝ)) (b := 1) h1 h2
  calc
    (∫ t in (-1 : ℝ)..1,
        (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) *
            ((SphereLib.Slepian.legendrePoly k).eval t -
              (SphereLib.Slepian.legendrePoly (k + 1)).eval t)) =
      ∫ t in (-1 : ℝ)..1,
        (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) *
            (SphereLib.Slepian.legendrePoly k).eval t -
          (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
            (SphereLib.Slepian.legendrePoly l).eval t) *
              (SphereLib.Slepian.legendrePoly (k + 1)).eval t := by
                exact intervalIntegral.integral_congr (fun t _ => by ring)
    _ = (∫ t in (-1 : ℝ)..1,
          (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
            (SphereLib.Slepian.legendrePoly l).eval t) *
              (SphereLib.Slepian.legendrePoly k).eval t) -
        (∫ t in (-1 : ℝ)..1,
          (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
            (SphereLib.Slepian.legendrePoly l).eval t) *
              (SphereLib.Slepian.legendrePoly (k + 1)).eval t) := hsplit
    _ = 2 * roweG L f k - 2 * roweG L f (k + 1) := by
          rw [rowe_int_SP L f k, rowe_int_SP L f (k + 1)]
    _ = 2 * (roweG L f k - roweG L f (k + 1)) := by ring

theorem rowe_core (L : ℕ) (f : ℕ → ℝ) :
    (∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t)) =
    2 * (∑ l ∈ Finset.range (L + 1),
      ((l : ℝ) + 1) * (roweG L f (l + 1) - roweG L f l) ^ 2) := by
  have hcont : Continuous fun t : ℝ =>
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) := by
    fun_prop
  have habel (t : ℝ) :
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) =
      ∑ k ∈ Finset.range (L + 1), (roweG L f k - roweG L f (k + 1)) *
        (∑ l ∈ Finset.range (k + 1), (2 * (l : ℝ) + 1) *
          (SphereLib.Slepian.legendrePoly l).eval t) := by
    have h := rowe_abel L
      (fun l : ℕ => (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval t)
      (roweG L f)
    rw [rowe_g_succ_zero] at h
    have hright : (∑ l ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval t) *
          (roweG L f l - 0)) =
        ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [sub_zero, rowe_g_of_le L f l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))]
      ring
    rw [hright] at h
    exact h.symm
  have hsplit (t : ℝ) :
      (1 - t) * (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) =
      ∑ k ∈ Finset.range (L + 1), (roweG L f k - roweG L f (k + 1)) *
        (((k : ℝ) + 1) * ((SphereLib.Slepian.legendrePoly k).eval t -
          (SphereLib.Slepian.legendrePoly (k + 1)).eval t)) := by
    rw [habel t, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hrec := SphereLib.Slepian.Internal.KernelMoment.Proof.MOMID_sum_recurrence k t
    calc
      (1 - t) * ((roweG L f k - roweG L f (k + 1)) *
          (∑ l ∈ Finset.range (k + 1), (2 * (l : ℝ) + 1) *
            (SphereLib.Slepian.legendrePoly l).eval t)) =
        (roweG L f k - roweG L f (k + 1)) *
          ((1 - t) * (∑ l ∈ Finset.range (k + 1), (2 * (l : ℝ) + 1) *
            (SphereLib.Slepian.legendrePoly l).eval t)) := by ring
      _ = (roweG L f k - roweG L f (k + 1)) *
          (((k : ℝ) + 1) * ((SphereLib.Slepian.legendrePoly k).eval t -
            (SphereLib.Slepian.legendrePoly (k + 1)).eval t)) := by rw [hrec]
  have hpoint (t : ℝ) :
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t) =
      ∑ k ∈ Finset.range (L + 1), (roweG L f k - roweG L f (k + 1)) *
        (((k : ℝ) + 1) * ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) *
            ((SphereLib.Slepian.legendrePoly k).eval t -
              (SphereLib.Slepian.legendrePoly (k + 1)).eval t))) := by
    have hs : (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t) =
        (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) *
          ((1 - t) * (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
            (SphereLib.Slepian.legendrePoly l).eval t)) := by ring
    rw [hs, hsplit t, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hint (k : ℕ) : IntervalIntegrable
      (fun t : ℝ => (roweG L f k - roweG L f (k + 1)) *
        (((k : ℝ) + 1) * ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) *
            ((SphereLib.Slepian.legendrePoly k).eval t -
              (SphereLib.Slepian.legendrePoly (k + 1)).eval t))))
      MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_const.mul
      (hcont.mul ((Polynomial.continuous _).sub (Polynomial.continuous _))))).intervalIntegrable _ _
  have hsplitint :
      (∫ t in (-1 : ℝ)..1,
        ∑ k ∈ Finset.range (L + 1), (roweG L f k - roweG L f (k + 1)) *
          (((k : ℝ) + 1) * ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
            (SphereLib.Slepian.legendrePoly l).eval t) *
              ((SphereLib.Slepian.legendrePoly k).eval t -
                (SphereLib.Slepian.legendrePoly (k + 1)).eval t)))) =
      ∑ k ∈ Finset.range (L + 1),
        ∫ t in (-1 : ℝ)..1,
          (roweG L f k - roweG L f (k + 1)) *
            (((k : ℝ) + 1) * ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
              (SphereLib.Slepian.legendrePoly l).eval t) *
                ((SphereLib.Slepian.legendrePoly k).eval t -
                  (SphereLib.Slepian.legendrePoly (k + 1)).eval t))) := by
    rw [intervalIntegral.integral_finsetSum (s := Finset.range (L + 1))
      (fun k hk => hint k)]
  have hterm (k : ℕ) :
      (∫ t in (-1 : ℝ)..1,
          (roweG L f k - roweG L f (k + 1)) *
            (((k : ℝ) + 1) * ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
              (SphereLib.Slepian.legendrePoly l).eval t) *
                ((SphereLib.Slepian.legendrePoly k).eval t -
                  (SphereLib.Slepian.legendrePoly (k + 1)).eval t)))) =
      2 * ((k : ℝ) + 1) * (roweG L f (k + 1) - roweG L f k) ^ 2 := by
    have hre : (fun t : ℝ => (roweG L f k - roweG L f (k + 1)) *
        (((k : ℝ) + 1) * ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) *
            ((SphereLib.Slepian.legendrePoly k).eval t -
              (SphereLib.Slepian.legendrePoly (k + 1)).eval t)))) =
        (fun t : ℝ => (roweG L f k - roweG L f (k + 1)) * ((k : ℝ) + 1) *
          ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
            (SphereLib.Slepian.legendrePoly l).eval t) *
              ((SphereLib.Slepian.legendrePoly k).eval t -
                (SphereLib.Slepian.legendrePoly (k + 1)).eval t))) := by
      funext t
      ring
    rw [hre, intervalIntegral.integral_const_mul, rowe_int_S_diff L f k]
    ring
  calc
    (∫ t in (-1 : ℝ)..1,
        (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t)) =
      ∫ t in (-1 : ℝ)..1,
        ∑ k ∈ Finset.range (L + 1), (roweG L f k - roweG L f (k + 1)) *
          (((k : ℝ) + 1) * ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
            (SphereLib.Slepian.legendrePoly l).eval t) *
              ((SphereLib.Slepian.legendrePoly k).eval t -
                (SphereLib.Slepian.legendrePoly (k + 1)).eval t))) := by
                exact intervalIntegral.integral_congr (fun t _ => hpoint t)
    _ = ∑ k ∈ Finset.range (L + 1),
        ∫ t in (-1 : ℝ)..1,
          (roweG L f k - roweG L f (k + 1)) *
            (((k : ℝ) + 1) * ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
              (SphereLib.Slepian.legendrePoly l).eval t) *
                ((SphereLib.Slepian.legendrePoly k).eval t -
                  (SphereLib.Slepian.legendrePoly (k + 1)).eval t))) := hsplitint
    _ = ∑ k ∈ Finset.range (L + 1),
        2 * ((k : ℝ) + 1) * (roweG L f (k + 1) - roweG L f k) ^ 2 := by
              exact Finset.sum_congr rfl (fun k _ => hterm k)
    _ = 2 * (∑ l ∈ Finset.range (L + 1),
        ((l : ℝ) + 1) * (roweG L f (l + 1) - roweG L f l) ^ 2) := by
              have hre : (∑ k ∈ Finset.range (L + 1),
                  2 * ((k : ℝ) + 1) * (roweG L f (k + 1) - roweG L f k) ^ 2) =
                  (∑ k ∈ Finset.range (L + 1),
                    2 * (((k : ℝ) + 1) * (roweG L f (k + 1) - roweG L f k) ^ 2)) :=
                Finset.sum_congr rfl (fun k _ => by ring)
              rw [hre, ← Finset.mul_sum]

theorem rowe_final (L : ℕ) (f : ℕ → ℝ) :
    2 * Real.pi * ∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t) =
    (∑ l ∈ Finset.range (L + 1), ((l : ℝ) + 1) *
      (roweG L f (l + 1) - roweG L f l) ^ 2) / (4 * Real.pi) := by
  have hK (t : ℝ) :
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) =
      (1 / (4 * Real.pi)) * (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hpoint (t : ℝ) :
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t) =
      (1 / (4 * Real.pi) ^ 2) *
        ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t)) := by
    rw [hK t]
    ring
  have hcont : Continuous fun t : ℝ =>
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t) := by
    fun_prop
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    2 * Real.pi * ∫ t in (-1 : ℝ)..1,
        (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
          (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t) =
      2 * Real.pi * ∫ t in (-1 : ℝ)..1,
        (1 / (4 * Real.pi) ^ 2) *
          ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
            (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t)) := by
              exact congrArg (fun z => 2 * Real.pi * z)
                (intervalIntegral.integral_congr (fun t _ => hpoint t))
    _ = 2 * Real.pi * ((1 / (4 * Real.pi) ^ 2) *
        (∫ t in (-1 : ℝ)..1,
          (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l *
            (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t))) := by
              rw [intervalIntegral.integral_const_mul]
    _ = 2 * Real.pi * ((1 / (4 * Real.pi) ^ 2) *
        (2 * (∑ l ∈ Finset.range (L + 1), ((l : ℝ) + 1) *
          (roweG L f (l + 1) - roweG L f l) ^ 2))) := by
              rw [rowe_core]
    _ = (∑ l ∈ Finset.range (L + 1), ((l : ℝ) + 1) *
        (roweG L f (l + 1) - roweG L f l) ^ 2) / (4 * Real.pi) := by
              field_simp [hpi]
              ring

theorem main : ∀ (L : ℕ) (f : ℕ → ℝ),
  let g : ℕ → ℝ := fun l => if l ≤ L then f l else 0
  let K : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t
  2 * Real.pi * ∫ t in (-1 : ℝ)..1, K t ^ 2 * (1 - t) =
    (∑ l ∈ Finset.range (L + 1), ((l : ℝ) + 1) * (g (l + 1) - g l) ^ 2) / (4 * Real.pi) := by
  intro L f
  exact rowe_final L f


end SphereLib.Internal.Service.lean_service.ROWE1_whole
