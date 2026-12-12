import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs
import SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.ShiftedLegendreOrthogonality
import SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.WeightedPolynomialBoundaryVanishing
import SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.PolynomialRepeatedIntegrationByParts
open SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs

/-! leaf H0_h0_transfer_coeff of blueprint H0 -/

namespace SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.LegendreTransferCoefficientFormula

theorem coeff_C_iterate_derivative_mul
    (m k : ℕ) (hm : m ≤ k) (w p : Polynomial ℝ) (s : ℝ)
    (hw : w.natDegree ≤ 2 * m) (hp : p.natDegree ≤ k) :
    (Polynomial.C s * Polynomial.derivative^[m]
      (w * Polynomial.derivative^[m] p)).coeff k =
      s * (((k + m).descFactorial m : ℝ) * w.coeff (2 * m) *
        ((k).descFactorial m : ℝ) * p.coeff k) := by
  have hderdeg : (Polynomial.derivative^[m] p).natDegree ≤ k - m :=
    (Polynomial.natDegree_iterate_derivative p m).trans
      (Nat.sub_le_sub_right hp m)
  have hmul0 := Polynomial.coeff_mul_add_eq_of_natDegree_le hw hderdeg
  have hindex : 2 * m + (k - m) = k + m := by omega
  have hmul : (w * Polynomial.derivative^[m] p).coeff (k + m) =
      w.coeff (2 * m) * (Polynomial.derivative^[m] p).coeff (k - m) := by
    rw [← hindex]
    exact hmul0
  have hinner : (Polynomial.derivative^[m] p).coeff (k - m) =
      ((k).descFactorial m : ℝ) * p.coeff k := by
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hm]
    simp
  have houter : (Polynomial.derivative^[m]
      (w * Polynomial.derivative^[m] p)).coeff k =
      ((k + m).descFactorial m : ℝ) *
        (w * Polynomial.derivative^[m] p).coeff (k + m) := by
    rw [Polynomial.coeff_iterate_derivative]
    simp
  calc
    (Polynomial.C s * Polynomial.derivative^[m]
      (w * Polynomial.derivative^[m] p)).coeff k =
        s * (Polynomial.derivative^[m]
          (w * Polynomial.derivative^[m] p)).coeff k := by simp
    _ = s * (((k + m).descFactorial m : ℝ) *
          (w * Polynomial.derivative^[m] p).coeff (k + m)) := by rw [houter]
    _ = s * (((k + m).descFactorial m : ℝ) * w.coeff (2 * m) *
          ((k).descFactorial m : ℝ) * p.coeff k) := by
      rw [hmul, hinner]
      ring

theorem main : ∀ (m k : ℕ) (hm : m ≤ k) (p : Polynomial ℝ) (hp : p.natDegree ≤ k),
    (SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs.h0Transfer m p).coeff k =
      ((k + m).descFactorial (2 * m) : ℝ) * p.coeff k := by
  intro m k hm p hp
  have hbase : (1 - (Polynomial.X : Polynomial ℝ) ^ 2).natDegree ≤ 2 := by
    compute_degree
  have hbasecoeff : (1 - (Polynomial.X : Polynomial ℝ) ^ 2).coeff 2 = -1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    norm_num
  have hweight :
      (SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs.h0Weight m).coeff (2 * m) =
        (-1 : ℝ) ^ m := by
    unfold SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs.h0Weight
    rw [show 2 * m = m * 2 by omega]
    rw [Polynomial.coeff_pow_of_natDegree_le hbase, hbasecoeff]
  have hdf0 := Nat.descFactorial_mul_descFactorial
      (k := m) (m := 2 * m) (n := k + m) (by omega)
  have hdf : k.descFactorial m * (k + m).descFactorial m =
      (k + m).descFactorial (2 * m) := by
    have hsub₁ : k + m - m = k := by omega
    have hsub₂ : 2 * m - m = m := by omega
    rw [hsub₁, hsub₂] at hdf0
    exact hdf0
  have hdfR : ((k + m).descFactorial m : ℝ) * (k.descFactorial m : ℝ) =
      ((k + m).descFactorial (2 * m) : ℝ) := by
    have hdfNat : (k + m).descFactorial m * k.descFactorial m =
        (k + m).descFactorial (2 * m) := by
      simpa [Nat.mul_comm] using hdf
    exact_mod_cast hdfNat
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    simp
  unfold SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs.h0Transfer
  rw [coeff_C_iterate_derivative_mul m k hm
    (SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs.h0Weight m) p ((-1 : ℝ) ^ m)
    (by
      unfold SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.Defs.h0Weight
      exact (Polynomial.natDegree_pow_le_of_le m hbase).trans
        (by omega)) hp,
    hweight]
  calc
    (-1 : ℝ) ^ m *
        (((k + m).descFactorial m : ℝ) * (-1 : ℝ) ^ m *
          (k.descFactorial m : ℝ) * p.coeff k) =
        (((k + m).descFactorial m : ℝ) * (k.descFactorial m : ℝ)) *
          p.coeff k := by
      calc
        _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            (((k + m).descFactorial m : ℝ) * (k.descFactorial m : ℝ) * p.coeff k) := by ring
        _ = _ := by rw [hsign]; ring
    _ = ((k + m).descFactorial (2 * m) : ℝ) * p.coeff k := by rw [hdfR]


end SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.LegendreTransferCoefficientFormula
