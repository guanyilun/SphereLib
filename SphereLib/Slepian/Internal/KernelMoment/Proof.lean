import Mathlib
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.Internal.SpectrumInUnit
import SphereLib.Slepian.Internal.SphereOperator.Proof
import SphereLib.Slepian.Internal.CapGram
import SphereLib.Slepian.Internal.TotalVariance
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.BandCoefs
import SphereLib.Slepian.Internal.TotalVariance.CosParseval
import SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity

/-! The proof of `Slepian.KernelMoment` (goal MOMID of the Lean service). -/

namespace SphereLib.Slepian.Internal.KernelMoment.Proof

theorem MOMID_cross (i j : ℕ) :
    (∫ x in (-1 : ℝ)..1,
      (SphereLib.Slepian.legendrePoly i).eval x *
        (SphereLib.Slepian.legendrePoly j).eval x) =
      if i = j then 2 / (2 * (j : ℝ) + 1) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    simpa only [pow_two] using SphereLib.Slepian.Internal.SpectrumInUnit.h0_ordinary_norm i
  · rcases lt_or_gt_of_ne hij with hijlt | hijgt
    · have hdeg : (SphereLib.Slepian.legendrePoly i).natDegree < j :=
        lt_of_le_of_lt (SphereLib.Slepian.Internal.SpectrumInUnit.h0_legendre_degree i) hijlt
      rw [if_neg hij]
      exact SphereLib.Slepian.Internal.SpectrumInUnit.h0_ordinary_orthog j
        (SphereLib.Slepian.legendrePoly i) hdeg
    · rw [if_neg hij]
      calc
        (∫ x in (-1 : ℝ)..1,
          (SphereLib.Slepian.legendrePoly i).eval x *
            (SphereLib.Slepian.legendrePoly j).eval x) =
          ∫ x in (-1 : ℝ)..1,
            (SphereLib.Slepian.legendrePoly j).eval x *
              (SphereLib.Slepian.legendrePoly i).eval x := by
                apply intervalIntegral.integral_congr
                intro x hx
                ring
        _ = 0 := by
          have hdeg : (SphereLib.Slepian.legendrePoly j).natDegree < i :=
            lt_of_le_of_lt (SphereLib.Slepian.Internal.SpectrumInUnit.h0_legendre_degree j) hijgt
          exact SphereLib.Slepian.Internal.SpectrumInUnit.h0_ordinary_orthog i
            (SphereLib.Slepian.legendrePoly j) hdeg

theorem MOMID_recurrence (n : ℕ) (x : ℝ) :
    (2 * (n : ℝ) + 1) * x * (SphereLib.Slepian.legendrePoly n).eval x =
      ((n : ℝ) + 1) * (SphereLib.Slepian.legendrePoly (n + 1)).eval x +
        (n : ℝ) * (SphereLib.Slepian.legendrePoly (n - 1)).eval x := by
  cases n with
  | zero =>
      have h0 := SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence.main.1 x
      have h1 := SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence.main.2.1 x
      change (SphereLib.Slepian.legendrePoly 0).eval x = 1 at h0
      change (SphereLib.Slepian.legendrePoly 1).eval x = x at h1
      rw [h0, h1]
      norm_num
  | succ n =>
      have h := SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence.t2P_eval_recurrence n x
      change ((n : ℝ) + 2) * (SphereLib.Slepian.legendrePoly (n + 2)).eval x =
        (2 * (n : ℝ) + 3) * x * (SphereLib.Slepian.legendrePoly (n + 1)).eval x -
          ((n : ℝ) + 1) * (SphereLib.Slepian.legendrePoly n).eval x at h
      have h' : (2 * ((n + 1 : ℕ) : ℝ) + 1) * x *
            (SphereLib.Slepian.legendrePoly (n + 1)).eval x =
          (((n + 1 : ℕ) : ℝ) + 1) * (SphereLib.Slepian.legendrePoly (n + 2)).eval x +
            ((n + 1 : ℕ) : ℝ) * (SphereLib.Slepian.legendrePoly n).eval x := by
        push_cast
        linarith
      simpa [Nat.succ_eq_add_one] using h'

theorem MOMID_sum_recurrence (L : ℕ) (x : ℝ) :
    (1 - x) *
      (∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x) =
      ((L : ℝ) + 1) *
        ((SphereLib.Slepian.legendrePoly L).eval x -
          (SphereLib.Slepian.legendrePoly (L + 1)).eval x) := by
  induction L with
  | zero =>
      have h0 := SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence.main.1 x
      have h1 := SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence.main.2.1 x
      change (SphereLib.Slepian.legendrePoly 0).eval x = 1 at h0
      change (SphereLib.Slepian.legendrePoly 1).eval x = x at h1
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      rw [h0, h1]
      ring
  | succ L ih =>
      have hrec := MOMID_recurrence (L + 1) x
      rw [Finset.sum_range_succ]
      push_cast at hrec ⊢
      linear_combination ih - hrec

theorem MOMID_sum_inner (L m : ℕ) :
    (∫ x in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x) *
          (SphereLib.Slepian.legendrePoly m).eval x) =
      ∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) *
          (∫ x in (-1 : ℝ)..1,
            (SphereLib.Slepian.legendrePoly l).eval x *
              (SphereLib.Slepian.legendrePoly m).eval x) := by
  have hint (l : ℕ) : IntervalIntegrable
      (fun x : ℝ => (2 * (l : ℝ) + 1) *
        (SphereLib.Slepian.legendrePoly l).eval x *
          (SphereLib.Slepian.legendrePoly m).eval x)
      MeasureTheory.volume (-1) 1 := by
    exact (continuous_const.mul (Polynomial.continuous _)).mul
      (Polynomial.continuous _ ) |>.intervalIntegrable _ _
  have hpoint (x : ℝ) :
      (∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x) *
          (SphereLib.Slepian.legendrePoly m).eval x =
      ∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x *
          (SphereLib.Slepian.legendrePoly m).eval x := by
    rw [Finset.sum_mul]
  calc
    (∫ x in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x) *
          (SphereLib.Slepian.legendrePoly m).eval x) =
      ∫ x in (-1 : ℝ)..1,
        ∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x *
            (SphereLib.Slepian.legendrePoly m).eval x := by
              apply intervalIntegral.integral_congr
              intro x hx
              exact hpoint x
    _ = ∑ l ∈ Finset.range (L + 1),
        ∫ x in (-1 : ℝ)..1,
          (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x *
            (SphereLib.Slepian.legendrePoly m).eval x := by
          rw [intervalIntegral.integral_finsetSum (s := Finset.range (L + 1))
            (fun l hl => hint l)]
    _ = ∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) *
          (∫ x in (-1 : ℝ)..1,
            (SphereLib.Slepian.legendrePoly l).eval x *
              (SphereLib.Slepian.legendrePoly m).eval x) := by
          apply Finset.sum_congr rfl
          intro l hl
          calc
            (∫ x in (-1 : ℝ)..1,
              (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x *
                (SphereLib.Slepian.legendrePoly m).eval x) =
              ∫ x in (-1 : ℝ)..1,
                (2 * (l : ℝ) + 1) * ((SphereLib.Slepian.legendrePoly l).eval x *
                  (SphereLib.Slepian.legendrePoly m).eval x) := by
                    apply intervalIntegral.integral_congr
                    intro x hx
                    ring
            _ = (2 * (l : ℝ) + 1) *
                (∫ x in (-1 : ℝ)..1,
                  (SphereLib.Slepian.legendrePoly l).eval x *
                    (SphereLib.Slepian.legendrePoly m).eval x) := by
                    rw [intervalIntegral.integral_const_mul]

theorem MOMID_sum_inner_last (L : ℕ) :
    (∫ x in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x) *
          (SphereLib.Slepian.legendrePoly L).eval x) = 2 := by
  rw [MOMID_sum_inner]
  rw [Finset.sum_eq_single L]
  · rw [MOMID_cross]
    simp only [if_true]
    have hp : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
    field_simp
  · intro b hb hne
    have hlt : b < L := by
      have hb' := Finset.mem_range.mp hb
      omega
    rw [MOMID_cross]
    simp [hne]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega : L < L + 1))).elim

theorem MOMID_sum_inner_next (L : ℕ) :
    (∫ x in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x) *
          (SphereLib.Slepian.legendrePoly (L + 1)).eval x) = 0 := by
  rw [MOMID_sum_inner]
  apply Finset.sum_eq_zero
  intro l hl
  have hlt : l ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [MOMID_cross]
  simp [show l ≠ L + 1 by omega]

theorem main : ∀ L : ℕ,
  ∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t) =
    ((L : ℝ) + 1) / (8 * Real.pi ^ 2) := by
  intro L
  let S : ℝ → ℝ := fun x =>
    ∑ l ∈ Finset.range (L + 1),
      (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x
  have hScont : Continuous S := by
    dsimp [S]
    fun_prop
  have hscale (x : ℝ) :
      (∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) / (4 * Real.pi) *
          (SphereLib.Slepian.legendrePoly l).eval x) =
        (1 / (4 * Real.pi)) * S x := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hpoint (x : ℝ) :
    (∑ l ∈ Finset.range (L + 1),
      (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval x) ^ 2 * (1 - x) =
      (((L : ℝ) + 1) / (16 * Real.pi ^ 2)) *
        (S x * ((SphereLib.Slepian.legendrePoly L).eval x -
          (SphereLib.Slepian.legendrePoly (L + 1)).eval x)) := by
    rw [hscale]
    have hrec := MOMID_sum_recurrence L x
    change (1 - x) * S x =
      ((L : ℝ) + 1) * ((SphereLib.Slepian.legendrePoly L).eval x -
        (SphereLib.Slepian.legendrePoly (L + 1)).eval x) at hrec
    calc
      (1 / (4 * Real.pi) * S x) ^ 2 * (1 - x) =
          (1 / (16 * Real.pi ^ 2)) * S x * ((1 - x) * S x) := by ring
      _ = (((L : ℝ) + 1) / (16 * Real.pi ^ 2)) *
          (S x * ((SphereLib.Slepian.legendrePoly L).eval x -
            (SphereLib.Slepian.legendrePoly (L + 1)).eval x)) := by
            rw [hrec]
            ring
  have hsub :
      (∫ x in (-1 : ℝ)..1,
        S x * ((SphereLib.Slepian.legendrePoly L).eval x -
          (SphereLib.Slepian.legendrePoly (L + 1)).eval x)) = 2 := by
    have hsplit := intervalIntegral.integral_sub
      (μ := MeasureTheory.volume)
      (f := fun x : ℝ => S x * (SphereLib.Slepian.legendrePoly L).eval x)
      (g := fun x : ℝ => S x * (SphereLib.Slepian.legendrePoly (L + 1)).eval x)
      (a := (-1 : ℝ)) (b := 1)
      ((hScont.mul (Polynomial.continuous _)).intervalIntegrable _ _)
      ((hScont.mul (Polynomial.continuous _)).intervalIntegrable _ _)
    calc
      (∫ x in (-1 : ℝ)..1,
        S x * ((SphereLib.Slepian.legendrePoly L).eval x -
          (SphereLib.Slepian.legendrePoly (L + 1)).eval x)) =
          ∫ x in (-1 : ℝ)..1,
            (S x * (SphereLib.Slepian.legendrePoly L).eval x -
              S x * (SphereLib.Slepian.legendrePoly (L + 1)).eval x) := by
                apply intervalIntegral.integral_congr
                intro x hx
                ring
      _ = (∫ x in (-1 : ℝ)..1,
            S x * (SphereLib.Slepian.legendrePoly L).eval x) -
          ∫ x in (-1 : ℝ)..1,
            S x * (SphereLib.Slepian.legendrePoly (L + 1)).eval x := hsplit
      _ = 2 := by rw [MOMID_sum_inner_last, MOMID_sum_inner_next]; norm_num
  calc
    (∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval t) ^ 2 * (1 - t)) =
      ∫ x in (-1 : ℝ)..1,
        (((L : ℝ) + 1) / (16 * Real.pi ^ 2)) *
          (S x * ((SphereLib.Slepian.legendrePoly L).eval x -
            (SphereLib.Slepian.legendrePoly (L + 1)).eval x)) := by
              exact intervalIntegral.integral_congr (fun x hx => hpoint x)
    _ = (((L : ℝ) + 1) / (16 * Real.pi ^ 2)) * 2 := by
      rw [intervalIntegral.integral_const_mul, hsub]
    _ = ((L : ℝ) + 1) / (8 * Real.pi ^ 2) := by ring


end SphereLib.Slepian.Internal.KernelMoment.Proof
