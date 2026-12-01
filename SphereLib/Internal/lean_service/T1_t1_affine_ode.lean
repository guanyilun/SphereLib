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
import SphereLib.Internal.lean_service.T1Defs

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T1Defs

/-! leaf T1_t1_affine_ode of blueprint T1 -/

namespace SphereLib.Internal.lean_service.T1_t1_affine_ode

theorem main : ∀ (q : Polynomial ℝ) (a : ℝ),
    Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative q) +
      Polynomial.C a * q = 0 →
    let p := q.comp (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X))
    SphereLib.Internal.lean_service.T1Defs.t1Weight * Polynomial.derivative (Polynomial.derivative p) -
      Polynomial.C 2 * Polynomial.X * Polynomial.derivative p + Polynomial.C a * p = 0 := by
  intro q a h
  let b : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  let p : Polynomial ℝ := q.comp b
  have hexpand :
      Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative q) +
        Polynomial.C a * q =
      Polynomial.X * (Polynomial.C 1 - Polynomial.X) * Polynomial.derivative (Polynomial.derivative q) +
        (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X) * Polynomial.derivative q +
        Polynomial.C a * q := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_one,
      Polynomial.derivative_sub, zero_sub, one_mul, Polynomial.C_1, Polynomial.C_ofNat]
    ring
  have hq :
      Polynomial.X * (Polynomial.C 1 - Polynomial.X) * Polynomial.derivative (Polynomial.derivative q) +
        (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X) * Polynomial.derivative q +
        Polynomial.C a * q = 0 := by
    have hh := h
    rw [hexpand] at hh
    exact hh
  have hcomp :
      b * (Polynomial.C 1 - b) * (Polynomial.derivative (Polynomial.derivative q)).comp b +
        (Polynomial.C 1 - Polynomial.C 2 * b) * (Polynomial.derivative q).comp b +
        Polynomial.C a * (q.comp b) = 0 := by
    simpa only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.zero_comp] using
      congrArg (fun z : Polynomial ℝ => z.comp b) hq
  have hb : b.derivative = Polynomial.C (-1 / 2 : ℝ) := by
    dsimp [b]
    simp <;> norm_num [Polynomial.C_neg]
  have hp : q.comp b = p := rfl
  have hp1 : p.derivative = Polynomial.C (-1 / 2 : ℝ) * (Polynomial.derivative q).comp b := by
    dsimp [p]
    rw [Polynomial.derivative_comp, hb]
  have hp2 : p.derivative.derivative = Polynomial.C (1 / 4 : ℝ) *
      (Polynomial.derivative (Polynomial.derivative q)).comp b := by
    dsimp [p]
    calc
      (q.comp b).derivative.derivative = (b.derivative * (Polynomial.derivative q).comp b).derivative := by
        rw [Polynomial.derivative_comp]
      _ = Polynomial.C (1 / 4 : ℝ) * (Polynomial.derivative (Polynomial.derivative q)).comp b := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_comp, hb] <;>
          simp only [Polynomial.derivative_C, zero_mul, zero_add] <;>
          rw [← mul_assoc, ← Polynomial.C_mul] <;> norm_num
  have hhalf : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ) = Polynomial.C (1 / 4 : ℝ) := by
    rw [← Polynomial.C_mul] <;> norm_num
  have htwo : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = Polynomial.C 1 := by
    rw [← Polynomial.C_add] <;> norm_num
  have hAcomp : Polynomial.C 1 - b = Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 1 + Polynomial.X) := by
    dsimp [b]
    rw [Polynomial.C_1]
    calc
      Polynomial.C 1 - Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) =
          (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ)) -
            Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) := by rw [htwo]
      _ = Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 1 + Polynomial.X) := by
        simp only [Polynomial.C_1] <;> ring
  have hA : b * (Polynomial.C 1 - b) = Polynomial.C (1 / 4 : ℝ) *
      (Polynomial.C 1 - Polynomial.X ^ 2) := by
    rw [hAcomp]
    dsimp [b]
    calc
      Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) *
          (Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 1 + Polynomial.X)) =
          (Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ)) *
            ((1 - Polynomial.X) * (Polynomial.C 1 + Polynomial.X)) := by ring
      _ = Polynomial.C (1 / 4 : ℝ) * ((1 - Polynomial.X) * (Polynomial.C 1 + Polynomial.X)) := by
        rw [hhalf]
      _ = Polynomial.C (1 / 4 : ℝ) * (Polynomial.C 1 - Polynomial.X ^ 2) := by
        congr 1
        rw [Polynomial.C_1] <;> ring
  have hprod : Polynomial.C 2 * Polynomial.C (1 / 2 : ℝ) = Polynomial.C 1 := by
    rw [← Polynomial.C_mul] <;> norm_num
  have hB : Polynomial.C 1 - Polynomial.C 2 * b = Polynomial.X := by
    dsimp [b]
    calc
      Polynomial.C 1 - Polynomial.C 2 * (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) =
          Polynomial.C 1 - (Polynomial.C 2 * Polynomial.C (1 / 2 : ℝ)) * (1 - Polynomial.X) := by ring
      _ = Polynomial.C 1 - Polynomial.C 1 * (1 - Polynomial.X) := by rw [hprod]
      _ = Polynomial.X := by simp [Polynomial.C_1]
  have hmul4 : Polynomial.C (1 / 4 : ℝ) * Polynomial.C 4 = Polynomial.C 1 := by
    rw [← Polynomial.C_mul] <;> norm_num
  have hmul2 : Polynomial.C (-2 : ℝ) * Polynomial.C (-1 / 2 : ℝ) = Polynomial.C 1 := by
    rw [← Polynomial.C_mul] <;> norm_num
  have hq2 : (Polynomial.derivative (Polynomial.derivative q)).comp b =
      Polynomial.C 4 * p.derivative.derivative := by
    calc
      (Polynomial.derivative (Polynomial.derivative q)).comp b =
          Polynomial.C 1 * (Polynomial.derivative (Polynomial.derivative q)).comp b := by simp
      _ = (Polynomial.C 4 * Polynomial.C (1 / 4 : ℝ)) *
          (Polynomial.derivative (Polynomial.derivative q)).comp b := by rw [← hmul4] <;> ring
      _ = Polynomial.C 4 * (Polynomial.C (1 / 4 : ℝ) *
          (Polynomial.derivative (Polynomial.derivative q)).comp b) := by ring
      _ = Polynomial.C 4 * p.derivative.derivative := by rw [hp2]
  have hq1 : (Polynomial.derivative q).comp b =
      Polynomial.C (-2 : ℝ) * p.derivative := by
    calc
      (Polynomial.derivative q).comp b = Polynomial.C 1 * (Polynomial.derivative q).comp b := by simp
      _ = (Polynomial.C (-2 : ℝ) * Polynomial.C (-1 / 2 : ℝ)) *
          (Polynomial.derivative q).comp b := by rw [← hmul2] <;> ring
      _ = Polynomial.C (-2 : ℝ) * (Polynomial.C (-1 / 2 : ℝ) *
          (Polynomial.derivative q).comp b) := by ring
      _ = Polynomial.C (-2 : ℝ) * p.derivative := by rw [← hp1]
  rw [hA, hB, hq2, hq1, hp] at hcomp
  change Polynomial.C (1 / 4 : ℝ) * (Polynomial.C 1 - Polynomial.X ^ 2) *
      (Polynomial.C 4 * p.derivative.derivative) +
      Polynomial.X * (Polynomial.C (-2 : ℝ) * p.derivative) + Polynomial.C a * p = 0 at hcomp
  have hfactor1 : Polynomial.C (1 / 4 : ℝ) *
      (Polynomial.C 4 * p.derivative.derivative) = p.derivative.derivative := by
    calc
      Polynomial.C (1 / 4 : ℝ) * (Polynomial.C 4 * p.derivative.derivative) =
          (Polynomial.C (1 / 4 : ℝ) * Polynomial.C 4) * p.derivative.derivative := by ring
      _ = Polynomial.C 1 * p.derivative.derivative := by rw [hmul4]
      _ = p.derivative.derivative := by simp
  have hfactor2 : Polynomial.X * (Polynomial.C (-2 : ℝ) * p.derivative) =
      -Polynomial.C 2 * Polynomial.X * p.derivative := by
    norm_num [Polynomial.C_neg] <;> ring
  have hterm1 : Polynomial.C (1 / 4 : ℝ) * (Polynomial.C 1 - Polynomial.X ^ 2) *
      (Polynomial.C 4 * p.derivative.derivative) =
      (Polynomial.C 1 - Polynomial.X ^ 2) * p.derivative.derivative := by
    calc
      _ = (Polynomial.C 1 - Polynomial.X ^ 2) *
          (Polynomial.C (1 / 4 : ℝ) * (Polynomial.C 4 * p.derivative.derivative)) := by ring
      _ = _ := by rw [hfactor1]
  have hfinal : (Polynomial.C 1 - Polynomial.X ^ 2) * p.derivative.derivative -
      Polynomial.C 2 * Polynomial.X * p.derivative + Polynomial.C a * p = 0 := by
    rw [hterm1, hfactor2] at hcomp
    simpa [sub_eq_add_neg] using hcomp
  change SphereLib.Internal.lean_service.T1Defs.t1Weight * p.derivative.derivative -
      Polynomial.C 2 * Polynomial.X * p.derivative + Polynomial.C a * p = 0
  simpa [SphereLib.Internal.lean_service.T1Defs.t1Weight] using hfinal


end SphereLib.Internal.lean_service.T1_t1_affine_ode
