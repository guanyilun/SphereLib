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
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-! The proof of `BulkVariance.EquatorValues.Assemble`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Assemble

theorem h3ev_even_derivative_zero (l m : ℕ) (he : Even (l - m))
    (hpar : ∀ x : ℝ, SphereLib.Slepian.assocLegendreN l m (-x) =
      (-1 : ℝ) ^ (l - m) * SphereLib.Slepian.assocLegendreN l m x) :
    deriv (SphereLib.Slepian.assocLegendreN l m) 0 = 0 := by
  have hfun : (fun x : ℝ => SphereLib.Slepian.assocLegendreN l m (-x)) =
      SphereLib.Slepian.assocLegendreN l m := by
    funext x
    have hx := hpar x
    rw [Even.neg_one_pow he] at hx
    simpa using hx
  have hder := congrArg (fun g : ℝ → ℝ => deriv g 0) hfun
  have hzero : -deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
      deriv (SphereLib.Slepian.assocLegendreN l m) 0 := by
    simpa only [deriv_comp_neg, neg_zero] using hder
  linarith

theorem main
    (hinit : ∀ l m : ℕ, m ≤ l →
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m (Real.pi / 2) =
        SphereLib.Slepian.assocLegendreN l m 0 ∧
      deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Real.pi / 2) =
        -deriv (SphereLib.Slepian.assocLegendreN l m) 0)
    (hpar : ∀ (l m : ℕ) (x : ℝ), m ≤ l →
      SphereLib.Slepian.assocLegendreN l m (-x) =
        (-1 : ℝ) ^ (l - m) * SphereLib.Slepian.assocLegendreN l m x)
    (heven : ∀ l m : ℕ, m ≤ l → Even (l - m) →
      SphereLib.Slepian.assocLegendreN l m 0 =
        (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l + m) / 2) *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - m) / 2)))
    (hodd : ∀ l m : ℕ, m ≤ l → ¬ Even (l - m) →
      deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
        Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
          ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
          SphereLib.Slepian.assocLegendreN (l - 1) m 0) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3eqData := by
  intro l m hml
  by_cases hE : Even (l - m)
  · rw [if_pos hE]
    constructor
    · calc
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m (Real.pi / 2) =
            SphereLib.Slepian.assocLegendreN l m 0 := (hinit l m hml).1
        _ = (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l + m) / 2) *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - m) / 2)) :=
            heven l m hml hE
    rw [(hinit l m hml).2, h3ev_even_derivative_zero l m hE
      (fun x => hpar l m x hml)]
    ring
  · rw [if_neg hE]
    have hzero : SphereLib.Slepian.assocLegendreN l m 0 = 0 := by
      have hx := hpar l m 0 hml
      have hp : (-1 : ℝ) ^ (l - m) = -1 := by
        simp [neg_one_pow_eq_ite, hE]
      rw [neg_zero, hp] at hx
      linarith
    have hlt : m < l := by
      by_contra hnot
      have hml' : l ≤ m := Nat.not_lt.mp hnot
      have heq : l = m := Nat.le_antisymm hml' hml
      subst l
      apply hE
      simp
    have hmle : m ≤ l - 1 := by omega
    constructor
    · rw [(hinit l m hml).1, hzero]
    · calc
        deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Real.pi / 2) =
            -deriv (SphereLib.Slepian.assocLegendreN l m) 0 := (hinit l m hml).2
        _ = -(Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
              ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
              SphereLib.Slepian.assocLegendreN (l - 1) m 0) := by
            rw [hodd l m hml hE]
        _ = -Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
              ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (l - 1) m (Real.pi / 2) := by
            rw [(hinit (l - 1) m hmle).1]
            ring


end SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Assemble
