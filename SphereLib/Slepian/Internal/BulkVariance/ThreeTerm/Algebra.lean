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
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Wigner

/-! The proof of `BulkVariance.ThreeTerm.Algebra`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.Algebra

theorem tt_assoc0 (x : ℝ) :
    SphereLib.Slepian.assocLegendreN 0 0 x = 1 / Real.sqrt 2 := by
  norm_num [SphereLib.Slepian.assocLegendreN, SphereLib.Slepian.legendrePoly,
    Polynomial.shiftedLegendre]

theorem tt_assoc1 (x : ℝ) :
    SphereLib.Slepian.assocLegendreN 1 0 x = Real.sqrt (3 / 2) * x := by
  unfold SphereLib.Slepian.assocLegendreN
  have hP1 : (SphereLib.Slepian.legendrePoly 1).eval x = x := by
    simpa [SphereLib.Slepian.Internal.BulkVariance.Defs.t3u,
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2P] using
      SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence.main.2.1 x
  change _ * _ * (SphereLib.Slepian.legendrePoly 1).eval x = _
  rw [hP1]
  norm_num

theorem tt_alpha_plus (l m : ℕ) (hml : m ≤ l) :
    SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 =
      Real.sqrt (((l : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) := by
  unfold SphereLib.Wigner.smallDAlpha
  push_cast
  have hmR : (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
  have hr : 0 < (l : ℝ) + 1 := by positivity
  have hx : 0 ≤ ((l : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
  rw [show ((l : ℝ) + 1) ^ 2 - (0 : ℝ) ^ 2 = ((l : ℝ) + 1) ^ 2 by ring]
  rw [Real.sqrt_mul hx, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  field_simp

theorem tt_alpha_lower (l m : ℕ) (hml : m ≤ l) (hl : 0 < l) :
    SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 =
      Real.sqrt ((l : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
  unfold SphereLib.Wigner.smallDAlpha
  push_cast
  have hmR : (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
  have hr : 0 < (l : ℝ) := by exact_mod_cast hl
  have hx : 0 ≤ (l : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
  rw [show (l : ℝ) ^ 2 - (0 : ℝ) ^ 2 = (l : ℝ) ^ 2 by ring]
  rw [Real.sqrt_mul hx, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  field_simp

theorem tt_coeff_plus (l m : ℕ) (hml : m ≤ l) :
    (2 * (l : ℝ) + 1) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m *
      Real.sqrt (2 / (2 * (l : ℝ) + 1)) =
    Real.sqrt (((l : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) *
      Real.sqrt (2 / (2 * (l : ℝ) + 3)) := by
  have hmR : (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
  have hx : 0 ≤ ((l : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
  have hA : 0 < 2 * (l : ℝ) + 1 := by positivity
  have hB : 0 < 2 * (l : ℝ) + 3 := by positivity
  have hAr : Real.sqrt (2 * (l : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA)
  have hBr : Real.sqrt (2 * (l : ℝ) + 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hB)
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3a
  push_cast
  rw [Real.sqrt_div hx, Real.sqrt_mul (le_of_lt hA),
    Real.sqrt_div (show 0 ≤ (2 : ℝ) by norm_num),
    Real.sqrt_div (show 0 ≤ (2 : ℝ) by norm_num)]
  field_simp [hAr, hBr]
  have hs : Real.sqrt (2 * (l : ℝ) + 1) ^ 2 = 2 * (l : ℝ) + 1 :=
    Real.sq_sqrt (le_of_lt hA)
  rw [hs]
  ring

theorem tt_coeff_minus (l m : ℕ) (hml : m ≤ l) (hl : 0 < l) :
    (2 * (l : ℝ) + 1) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a (l - 1) m *
      Real.sqrt (2 / (2 * (l : ℝ) + 1)) =
    Real.sqrt ((l : ℝ) ^ 2 - (m : ℝ) ^ 2) *
      Real.sqrt (2 / (2 * (l : ℝ) - 1)) := by
  have hmR : (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
  have hx : 0 ≤ (l : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
  have hA : 0 < 2 * (l : ℝ) + 1 := by positivity
  have hB : 0 < 2 * (l : ℝ) - 1 := by
    have hlR : 1 ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
    nlinarith
  have hAr : Real.sqrt (2 * (l : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA)
  have hBr : Real.sqrt (2 * (l : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hB)
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l)]
    norm_num
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3a
  rw [hcast]
  have htop : ((l : ℝ) - 1 + 1) ^ 2 - (m : ℝ) ^ 2 =
      (l : ℝ) ^ 2 - (m : ℝ) ^ 2 := by ring
  have hden : (2 * ((l : ℝ) - 1) + 1) * (2 * ((l : ℝ) - 1) + 3) =
      (2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 1) := by ring
  rw [htop, hden]
  rw [Real.sqrt_div hx, Real.sqrt_mul (le_of_lt hB),
    Real.sqrt_div (show 0 ≤ (2 : ℝ) by norm_num),
    Real.sqrt_div (show 0 ≤ (2 : ℝ) by norm_num)]
  field_simp [hAr, hBr]
  have hs : Real.sqrt (2 * (l : ℝ) + 1) ^ 2 = 2 * (l : ℝ) + 1 :=
    Real.sq_sqrt (le_of_lt hA)
  rw [hs]
  ring

theorem main :
    (∀ (l : ℕ) (m' m : ℤ) (β : ℝ), 1 ≤ l → |m'| ≤ l → |m| ≤ l →
      SphereLib.Wigner.smallDAlpha (l + 1) m' m * SphereLib.Wigner.smallD (l + 1) m' m β =
        (2 * l + 1) * (Real.cos β - m' * m / (l * (l + 1))) *
          SphereLib.Wigner.smallD l m' m β -
        SphereLib.Wigner.smallDAlpha l m' m * SphereLib.Wigner.smallD (l - 1) m' m β) →
    (∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi →
      SphereLib.Wigner.smallD l m 0 β = (-1 : ℝ) ^ m *
        Real.sqrt (2 / (2 * l + 1)) *
          SphereLib.Slepian.assocLegendreN l m (Real.cos β)) →
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3rec := by
  intro hrec hassoc l m hml t ht
  by_cases h0 : l = 0
  · subst l
    have hm0 : m = 0 := by omega
    subst m
    have hconst : Real.sqrt (1 / 3 : ℝ) * Real.sqrt (3 / 2) = 1 / Real.sqrt 2 := by
      calc
        Real.sqrt (1 / 3 : ℝ) * Real.sqrt (3 / 2) =
            Real.sqrt ((1 / 3 : ℝ) * (3 / 2)) := by
              rw [← Real.sqrt_mul (by norm_num : 0 ≤ (1 / 3 : ℝ))]
        _ = Real.sqrt (1 / 2 : ℝ) := by congr 1 <;> norm_num
        _ = 1 / Real.sqrt 2 := by
              rw [Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ))]
              simp
    simp only [SphereLib.Slepian.Internal.BulkVariance.Defs.t3u, Nat.not_lt_zero,
      if_false, add_zero]
    rw [tt_assoc0, tt_assoc1]
    have ha0 : SphereLib.Slepian.Internal.BulkVariance.Defs.t3a 0 0 =
        Real.sqrt (1 / 3 : ℝ) := by
      norm_num [SphereLib.Slepian.Internal.BulkVariance.Defs.t3a]
    rw [ha0]
    calc
      Real.cos t * (Real.sqrt (Real.sin t) * (1 / Real.sqrt 2)) =
          (Real.sqrt (Real.sin t) * Real.cos t) * (1 / Real.sqrt 2) := by ring
      _ = (Real.sqrt (Real.sin t) * Real.cos t) *
          (Real.sqrt (1 / 3 : ℝ) * Real.sqrt (3 / 2)) := by rw [← hconst]
      _ = Real.sqrt (1 / 3 : ℝ) *
          (Real.sqrt (Real.sin t) * (Real.sqrt (3 / 2) * Real.cos t)) := by ring
  · have hl : 0 < l := by omega
    have hmlZ : |(m : ℤ)| ≤ (l : ℤ) := by
      rw [abs_of_nonneg (Int.natCast_nonneg m)]
      exact_mod_cast hml
    have hzeroZ : |(0 : ℤ)| ≤ (l : ℤ) := by simp
    have hlt : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    have hdrec := hrec l (m : ℤ) 0 t (by omega) hmlZ hzeroZ
    simp only [Int.cast_zero, mul_zero, zero_div, sub_zero] at hdrec
    have hcastC : ((2 * l + 1 : ℕ) : ℝ) = 2 * (l : ℝ) + 1 := by push_cast; ring
    have hdrec' : ((2 * l + 1 : ℕ) : ℝ) * Real.cos t *
        SphereLib.Wigner.smallD l (m : ℤ) 0 t =
        SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 *
          SphereLib.Wigner.smallD (l + 1) (m : ℤ) 0 t +
        SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 *
          SphereLib.Wigner.smallD (l - 1) (m : ℤ) 0 t := by
      calc
        _ = ((2 * (l : ℝ) + 1) * Real.cos t *
            SphereLib.Wigner.smallD l (m : ℤ) 0 t -
            SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 *
              SphereLib.Wigner.smallD (l - 1) (m : ℤ) 0 t) +
            SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 *
              SphereLib.Wigner.smallD (l - 1) (m : ℤ) 0 t := by rw [hcastC]; ring
        _ = _ := by rw [← hdrec]
    have hD0 := hassoc l m t hml ht.1 ht.2
    have hDp := hassoc (l + 1) m t (by omega) ht.1 ht.2
    have hA : Real.sqrt (2 / (2 * (l : ℝ) + 1)) ≠ 0 := by
      apply ne_of_gt
      apply Real.sqrt_pos.2
      positivity
    have hs : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcommon : (-1 : ℝ) ^ m * Real.sqrt (2 / (2 * (l : ℝ) + 1)) ≠ 0 :=
      mul_ne_zero hs hA
    have hC : ((2 * l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcoefP :
        SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 *
          Real.sqrt (2 / (2 * ((l + 1 : ℕ) : ℝ) + 1)) =
        ((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m *
          Real.sqrt (2 / (2 * (l : ℝ) + 1)) := by
      rw [tt_alpha_plus l m hml]
      rw [show 2 * ((l + 1 : ℕ) : ℝ) + 1 = 2 * (l : ℝ) + 3 by push_cast; ring]
      simpa [Nat.cast_add, Nat.cast_mul] using (tt_coeff_plus l m hml).symm
    by_cases hstrict : m < l
    · have hmlo : m ≤ l - 1 := by omega
      have hDm := hassoc (l - 1) m t hmlo ht.1 ht.2
      have hcoefM :
          SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 *
            Real.sqrt (2 / (2 * ((l - 1 : ℕ) : ℝ) + 1)) =
          ((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a (l - 1) m *
            Real.sqrt (2 / (2 * (l : ℝ) + 1)) := by
        rw [tt_alpha_lower l m hml hl]
        rw [show 2 * ((l - 1 : ℕ) : ℝ) + 1 = 2 * (l : ℝ) - 1 by
          rw [Nat.cast_sub (by omega : 1 ≤ l)]; push_cast; ring]
        simpa [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_mul, Nat.cast_add,
          Nat.cast_one] using (tt_coeff_minus l m hml hl).symm
      rw [hD0, hDp, hDm] at hdrec'
      let A : ℝ := Real.sqrt (2 / (2 * (l : ℝ) + 1))
      let Ap : ℝ := Real.sqrt (2 / (2 * ((l + 1 : ℕ) : ℝ) + 1))
      let Am : ℝ := Real.sqrt (2 / (2 * ((l - 1 : ℕ) : ℝ) + 1))
      let sgn : ℝ := (-1 : ℝ) ^ m
      have htermP : SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 *
          (sgn * Ap * SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) =
          sgn * A * (((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m *
            SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) := by
        calc
          _ = (sgn * SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) *
              (SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 * Ap) := by ring
          _ = (sgn * SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) *
              (((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m * A) := by
                rw [show SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 * Ap =
                  ((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m * A by
                  simpa [A, Ap] using hcoefP]
          _ = _ := by ring
      have htermM : SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 *
          (sgn * Am * SphereLib.Slepian.assocLegendreN (l - 1) m (Real.cos t)) =
          sgn * A * (((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a (l - 1) m *
            SphereLib.Slepian.assocLegendreN (l - 1) m (Real.cos t)) := by
        calc
          _ = (sgn * SphereLib.Slepian.assocLegendreN (l - 1) m (Real.cos t)) *
              (SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 * Am) := by ring
          _ = (sgn * SphereLib.Slepian.assocLegendreN (l - 1) m (Real.cos t)) *
              (((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a (l - 1) m * A) := by
                rw [show SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 * Am =
                  ((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a (l - 1) m * A by
                  simpa [A, Am] using hcoefM]
          _ = _ := by ring
      have hscaled : (sgn * A) * (((2 * l + 1 : ℕ) : ℝ) *
          (Real.cos t * SphereLib.Slepian.assocLegendreN l m (Real.cos t))) =
          (sgn * A) * (((2 * l + 1 : ℕ) : ℝ) *
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m *
                  SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t) +
                SphereLib.Slepian.Internal.BulkVariance.Defs.t3a (l - 1) m *
                  SphereLib.Slepian.assocLegendreN (l - 1) m (Real.cos t))) := by
        calc
          _ = ((2 * l + 1 : ℕ) : ℝ) * Real.cos t *
              (sgn * A * SphereLib.Slepian.assocLegendreN l m (Real.cos t)) := by ring
          _ = SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 *
                (sgn * Ap * SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) +
              SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 *
                (sgn * Am * SphereLib.Slepian.assocLegendreN (l - 1) m (Real.cos t)) := by
              rw [← hdrec']
          _ = _ := by rw [htermP, htermM]; ring
      have hbase := mul_left_cancel₀ hcommon hscaled
      have hbase' := mul_left_cancel₀ hC hbase
      unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3u
      rw [if_pos hstrict]
      linear_combination Real.sqrt (Real.sin t) * hbase'
    · have hmeq : m = l := by omega
      have halpha0 : SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 = 0 := by
        simpa [hmeq] using tt_alpha_lower l m hml hl
      have hcoefMzero : SphereLib.Wigner.smallDAlpha l (m : ℤ) 0 *
          SphereLib.Wigner.smallD (l - 1) (m : ℤ) 0 t = 0 := by rw [halpha0]; ring
      have hrecP : ((2 * l + 1 : ℕ) : ℝ) * Real.cos t *
          SphereLib.Wigner.smallD l (m : ℤ) 0 t =
          SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 *
            SphereLib.Wigner.smallD (l + 1) (m : ℤ) 0 t := by
        rw [hcoefMzero] at hdrec'
        linarith
      rw [hD0, hDp] at hrecP
      let A : ℝ := Real.sqrt (2 / (2 * (l : ℝ) + 1))
      let Ap : ℝ := Real.sqrt (2 / (2 * ((l + 1 : ℕ) : ℝ) + 1))
      let sgn : ℝ := (-1 : ℝ) ^ m
      have htermP : SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 *
          (sgn * Ap * SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) =
          sgn * A * (((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m *
            SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) := by
        calc
          _ = (sgn * SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) *
              (SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 * Ap) := by ring
          _ = (sgn * SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) *
              (((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m * A) := by
                rw [show SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 * Ap =
                  ((2 * l + 1 : ℕ) : ℝ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m * A by
                  simpa [A, Ap] using hcoefP]
          _ = _ := by ring
      have hscaled : (sgn * A) * (((2 * l + 1 : ℕ) : ℝ) *
          (Real.cos t * SphereLib.Slepian.assocLegendreN l m (Real.cos t))) =
          (sgn * A) * (((2 * l + 1 : ℕ) : ℝ) *
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m *
              SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t))) := by
        calc
          _ = ((2 * l + 1 : ℕ) : ℝ) * Real.cos t *
              (sgn * A * SphereLib.Slepian.assocLegendreN l m (Real.cos t)) := by ring
          _ = SphereLib.Wigner.smallDAlpha (l + 1) (m : ℤ) 0 *
                (sgn * Ap * SphereLib.Slepian.assocLegendreN (l + 1) m (Real.cos t)) := by
              rw [← hrecP]
          _ = _ := by rw [htermP]; ring
      have hbase := mul_left_cancel₀ hcommon hscaled
      have hbase' := mul_left_cancel₀ hC hbase
      unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3u
      rw [if_neg (by omega : ¬ m < l)]
      simp only [add_zero]
      linear_combination Real.sqrt (Real.sin t) * hbase'


end SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.Algebra
