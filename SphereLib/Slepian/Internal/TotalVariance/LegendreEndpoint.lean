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
import SphereLib.Slepian.Internal.TotalVariance.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.LegendreEndpoint`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.LegendreEndpoint

theorem main : ∀ l m : ℕ, m ≤ l → (SphereLib.Slepian.Internal.TotalVariance.Defs.t2D l m).eval 1 =
      ((l + m).factorial : ℝ) / (2 ^ m * (m.factorial : ℝ) * ((l - m).factorial : ℝ)) := by
  intro l m hml
  let p : Polynomial ℝ := SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l
  have htrans : Polynomial.taylor (1 : ℝ) p =
      ((Polynomial.shiftedLegendre l).map (Int.castRingHom ℝ)).comp
        (Polynomial.C (-1 / 2 : ℝ) * Polynomial.X) := by
    change Polynomial.taylor (1 : ℝ) (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l) = _
    rw [Polynomial.taylor_apply]
    change (SphereLib.Slepian.legendrePoly l).comp (Polynomial.X + Polynomial.C (1 : ℝ)) = _
    unfold SphereLib.Slepian.legendrePoly
    rw [Polynomial.comp_assoc]
    congr 1
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_1]
    have hval : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [congrArg Polynomial.C hval]
    rw [Polynomial.C_neg]
    ring
  have hfacpoly : Polynomial.derivative^[m] p =
      (m.factorial : ℝ) • Polynomial.hasseDeriv m p := by
    have h0 := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := m)) p
    change m.factorial • (Polynomial.hasseDeriv m p) = Polynomial.derivative^[m] p at h0
    calc
      Polynomial.derivative^[m] p = m.factorial • (Polynomial.hasseDeriv m p) := h0.symm
      _ = (m.factorial : ℝ) • Polynomial.hasseDeriv m p := by
        exact (Nat.cast_smul_eq_nsmul ℝ m.factorial (Polynomial.hasseDeriv m p)).symm
  have hcoef : ((Polynomial.shiftedLegendre l).coeff m : ℝ) =
      (-1 : ℝ) ^ m * (l.choose m : ℝ) * ((l + m).choose l : ℝ) := by
    rw [Polynomial.coeff_shiftedLegendre]
    norm_cast
  have hderiv : (Polynomial.derivative^[m] p).eval 1 =
      (m.factorial : ℝ) *
        ((-1 / 2 : ℝ) ^ m *
          ((-1 : ℝ) ^ m * (l.choose m : ℝ) * ((l + m).choose l : ℝ))) := by
    calc
      (Polynomial.derivative^[m] p).eval 1 =
          ((m.factorial : ℝ) • Polynomial.hasseDeriv m p).eval 1 := by rw [hfacpoly]
      _ = (m.factorial : ℝ) * (Polynomial.hasseDeriv m p).eval 1 := by
            rw [Polynomial.eval_smul]
            rfl
      _ = (m.factorial : ℝ) * (Polynomial.taylor (1 : ℝ) p).coeff m := by
            rw [← Polynomial.taylor_coeff (1 : ℝ) p m]
      _ = (m.factorial : ℝ) *
          ((-1 / 2 : ℝ) ^ m *
            ((-1 : ℝ) ^ m * (l.choose m : ℝ) * ((l + m).choose l : ℝ))) := by
            rw [htrans, Polynomial.comp_C_mul_X_coeff]
            simp only [Polynomial.coeff_map]
            change (m.factorial : ℝ) *
                (((Polynomial.shiftedLegendre l).coeff m : ℝ) * (-1 / 2 : ℝ) ^ m) = _
            rw [hcoef]
            ring
  have hchoose1 : (l.choose m : ℝ) * (m.factorial : ℝ) * ((l - m).factorial : ℝ) =
      (l.factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hml)
  have hchoose2 : ((l + m).choose l : ℝ) * (l.factorial : ℝ) * (m.factorial : ℝ) =
      ((l + m).factorial : ℝ) := by
    have h : (l + m).choose l * l.factorial * ((l + m) - l).factorial = (l + m).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have h' : (l + m).choose l * l.factorial * m.factorial = (l + m).factorial := by
      simpa using h
    exact_mod_cast h'
  have hpow : (-1 / 2 : ℝ) ^ m * (-1 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  have hhalf : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hden : (2 : ℝ) ^ m * (m.factorial : ℝ) * ((l - m).factorial : ℝ) ≠ 0 := by positivity
  have hfinal : (m.factorial : ℝ) *
        ((-1 / 2 : ℝ) ^ m *
          (((-1 : ℝ) ^ m) * (l.choose m : ℝ) * ((l + m).choose l : ℝ))) =
      ((l + m).factorial : ℝ) /
        ((2 : ℝ) ^ m * (m.factorial : ℝ) * ((l - m).factorial : ℝ)) := by
    apply (eq_div_iff hden).2
    calc
      (m.factorial : ℝ) *
          ((-1 / 2 : ℝ) ^ m *
            (((-1 : ℝ) ^ m) * (l.choose m : ℝ) * ((l + m).choose l : ℝ))) *
          ((2 : ℝ) ^ m * (m.factorial : ℝ) * ((l - m).factorial : ℝ)) =
        ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) *
          ((l.choose m : ℝ) * (m.factorial : ℝ) * ((l - m).factorial : ℝ)) *
          (((l + m).choose l : ℝ) * (m.factorial : ℝ)) := by
            rw [← hpow]
            ring
      _ = ((l.choose m : ℝ) * (m.factorial : ℝ) * ((l - m).factorial : ℝ)) *
            (((l + m).choose l : ℝ) * (m.factorial : ℝ)) := by rw [hhalf]; ring
      _ = ((l + m).factorial : ℝ) := by
            rw [hchoose1]
            simpa [mul_assoc, mul_left_comm, mul_comm] using hchoose2
  change (Polynomial.derivative^[m] p).eval 1 = _
  exact hderiv.trans hfinal


end SphereLib.Slepian.Internal.TotalVariance.LegendreEndpoint
