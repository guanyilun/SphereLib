import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs
open SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs

/-! leaf H0_h0_shifted_poly_orthog of blueprint H0 -/

namespace SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.ShiftedLegendreOrthogonality

theorem helper (n : ℕ) (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..1,
      (∑ i ∈ Finset.range n, c i * x ^ i) *
        Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0 := by
  have hcont (i : ℕ) :
      Continuous (fun x : ℝ => c i * x ^ i *
        Polynomial.aeval x (Polynomial.shiftedLegendre n)) := by
    exact (continuous_const.mul (continuous_id.pow i)).mul
      (Polynomial.differentiable_aeval
        (q := Polynomial.shiftedLegendre n)).continuous
  have hint (i : ℕ) :
      IntervalIntegrable (fun x : ℝ => c i * x ^ i *
        Polynomial.aeval x (Polynomial.shiftedLegendre n))
        MeasureTheory.volume (0 : ℝ) 1 :=
    (hcont i).intervalIntegrable _ _
  calc
    ∫ x in (0 : ℝ)..1,
        (∑ i ∈ Finset.range n, c i * x ^ i) *
          Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      ∫ x in (0 : ℝ)..1,
        ∑ i ∈ Finset.range n,
          c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n) := by
        apply intervalIntegral.integral_congr
        intro x hx
        change (∑ i ∈ Finset.range n, c i * x ^ i) *
            Polynomial.aeval x (Polynomial.shiftedLegendre n) =
          ∑ i ∈ Finset.range n,
            c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n)
        rw [Finset.sum_mul]
    _ = ∑ i ∈ Finset.range n,
          ∫ x in (0 : ℝ)..1,
            c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n) := by
        rw [intervalIntegral.integral_finsetSum]
        intro i hi
        exact hint i
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        change ∫ x in (0 : ℝ)..1,
            c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0
        calc
          ∫ x in (0 : ℝ)..1,
              c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n) =
            c i * (∫ x in (0 : ℝ)..1,
              x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n)) := by
                have hfun : (fun x : ℝ => c i * x ^ i *
                    Polynomial.aeval x (Polynomial.shiftedLegendre n)) =
                    (fun x : ℝ => c i *
                      (x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n))) := by
                  funext x
                  ring
                rw [hfun, intervalIntegral.integral_const_mul]
          _ = 0 := by
                rw [SphereLib.Legendre.integral_pow_mul_shiftedLegendre n i hi']
                ring

theorem main (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < n) :
    ∫ x in (0 : ℝ)..1,
      p.eval x * Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0 := by
  simpa only [Polynomial.eval_eq_sum_range' hp] using
    (helper n (fun i => p.coeff i))


end SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.ShiftedLegendreOrthogonality
