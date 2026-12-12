import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.EquatorLegendreData.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.EquatorLegendreData.Defs

/-! leaf H3EV_ev_assemble of blueprint H3EV -/

namespace SphereLib.Internal.CapLaw.EquatorLegendreData.EquatorialDataConclusion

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
      SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m (Real.pi / 2) =
        SphereLib.Slepian.assocLegendreN l m 0 ∧
      deriv (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m) (Real.pi / 2) =
        -deriv (SphereLib.Slepian.assocLegendreN l m) 0)
    (hpar : ∀ (l m : ℕ) (x : ℝ), m ≤ l →
      SphereLib.Slepian.assocLegendreN l m (-x) =
        (-1 : ℝ) ^ (l - m) * SphereLib.Slepian.assocLegendreN l m x)
    (heven : ∀ l m : ℕ, m ≤ l → Even (l - m) →
      SphereLib.Slepian.assocLegendreN l m 0 =
        (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt
          (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l *
            SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3binom ((l + m) / 2) *
            SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3binom ((l - m) / 2)))
    (hodd : ∀ l m : ℕ, m ≤ l → ¬ Even (l - m) →
      deriv (SphereLib.Slepian.assocLegendreN l m) 0 =
        Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
          ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
          SphereLib.Slepian.assocLegendreN (l - 1) m 0) :
    SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3eqData := by
  intro l m hml
  by_cases hE : Even (l - m)
  · rw [if_pos hE]
    constructor
    · calc
        SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m (Real.pi / 2) =
            SphereLib.Slepian.assocLegendreN l m 0 := (hinit l m hml).1
        _ = (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt
            (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k l *
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3binom ((l + m) / 2) *
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3binom ((l - m) / 2)) :=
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
        deriv (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m) (Real.pi / 2) =
            -deriv (SphereLib.Slepian.assocLegendreN l m) 0 := (hinit l m hml).2
        _ = -(Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
              ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
              SphereLib.Slepian.assocLegendreN (l - 1) m 0) := by
            rw [hodd l m hml hE]
        _ = -Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
              ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (l - 1) m (Real.pi / 2) := by
            rw [(hinit (l - 1) m hmle).1]
            ring


end SphereLib.Internal.CapLaw.EquatorLegendreData.EquatorialDataConclusion
