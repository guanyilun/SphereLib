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
import SphereLib.Slepian.Internal.BulkVariance.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.DifferentiateOde`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.DifferentiateOde

theorem main :
    (∀ l : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3polyODE l 0) →
      ∀ l m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3polyODE l m := by
  intro hbase l m
  induction m with
  | zero => exact hbase l
  | succ m ih =>
      let p : Polynomial ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3P l m
      let b : ℝ := 2 * ((m : ℝ) + 1)
      let a : ℝ := ((l : ℝ) - m) * ((l : ℝ) + m + 1)
      have hode :
          (1 - Polynomial.X ^ 2) * p.derivative.derivative -
              Polynomial.C b * Polynomial.X * p.derivative + Polynomial.C a * p = 0 := by
        simpa [SphereLib.Slepian.Internal.BulkVariance.Defs.t3polyODE, p, b, a] using ih
      have hderiv := congrArg Polynomial.derivative hode
      have hexpand :
          (1 - Polynomial.X ^ 2) * p.derivative.derivative.derivative -
              Polynomial.C b * Polynomial.X * p.derivative.derivative -
              Polynomial.C b * p.derivative + Polynomial.C a * p.derivative +
              Polynomial.C (-2 : ℝ) * Polynomial.X * p.derivative.derivative = 0 := by
        have h := hderiv
        simp [Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_add] at h
        convert h using 1 <;> simp [Polynomial.C_neg, Polynomial.C_ofNat] <;> ring
      have hb :
          Polynomial.C (2 * ((m : ℝ) + 2)) = Polynomial.C b + Polynomial.C 2 := by
        rw [← Polynomial.C_add]
        dsimp [b]
        congr 1
        ring
      have ha :
          Polynomial.C (((l : ℝ) - ((m : ℝ) + 1)) * ((l : ℝ) + ((m : ℝ) + 1) + 1)) =
            Polynomial.C a - Polynomial.C b := by
        rw [← Polynomial.C_sub]
        dsimp [a, b]
        congr 1
        push_cast
        ring
      have htarget :
          (1 - Polynomial.X ^ 2) * p.derivative.derivative.derivative -
              Polynomial.C (2 * ((m : ℝ) + 2)) * Polynomial.X * p.derivative.derivative +
              Polynomial.C (((l : ℝ) - ((m : ℝ) + 1)) * ((l : ℝ) + ((m : ℝ) + 1) + 1)) *
                p.derivative = 0 := by
        rw [hb, ha]
        convert hexpand using 1 <;> simp [Polynomial.C_neg, Polynomial.C_ofNat] <;> ring
      have hp : SphereLib.Slepian.Internal.BulkVariance.Defs.t3P l (Nat.succ m) = p.derivative := by
        dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3P, p]
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3polyODE
      rw [hp]
      convert htarget using 1 <;> push_cast <;> ring


end SphereLib.Slepian.Internal.BulkVariance.DifferentiateOde
