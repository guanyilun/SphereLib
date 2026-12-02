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

/-! The proof of `TotalVariance.JInitial`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.JInitial

theorem main : ∀ r ∈ Set.Ioo (0 : ℝ) Real.pi,
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2J 0 r = Real.pi / Real.sqrt 2 ∧
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2J 1 r = Real.cos r * (Real.pi / Real.sqrt 2) := by
  intro r hr
  let a : ℝ := Real.sin (r / 2)
  have hr2 : 0 < r / 2 := by linarith [hr.1]
  have hr2p : r / 2 < Real.pi / 2 := by linarith [hr.2]
  have ha : 0 < a := by
    dsimp [a]
    exact Real.sin_pos_of_pos_of_lt_pi hr2 (by linarith)
  have hcosr : 0 < Real.cos (r / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr2p⟩
  have ha1 : a < 1 := by
    have hsq := Real.sin_sq_add_cos_sq (r / 2)
    dsimp [a]
    nlinarith
  let F : ℝ → ℝ := fun u => 2 * Real.arcsin (a * Real.sin u)
  let Fp : ℝ → ℝ := fun u => 2 * a * Real.cos u / Real.sqrt (1 - (a * Real.sin u) ^ 2)
  let G : ℕ → ℝ → ℝ := fun l t =>
    Real.cos (((l : ℝ) + 1 / 2) * t) / Real.sqrt (Real.cos t - Real.cos r)
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  have hF0 : F 0 = 0 := by
    simp [F]
  have hFend : F (Real.pi / 2) = r := by
    dsimp [F, a]
    rw [Real.sin_pi_div_two, mul_one,
      Real.arcsin_sin (by linarith [hr.1, Real.pi_pos]) (by linarith [hr.2])]
    ring
  have hFderiv : ∀ u ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivAt F (Fp u) u := by
    intro u hu
    have hu' : 0 < u ∧ u < Real.pi / 2 := by
      simpa [min_eq_left (show (0 : ℝ) ≤ Real.pi / 2 by positivity),
        max_eq_right (show (0 : ℝ) ≤ Real.pi / 2 by positivity)] using hu
    have hsinabs : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
    have hprod : |a * Real.sin u| < 1 := by
      rw [abs_mul, abs_of_nonneg ha.le]
      calc
        a * |Real.sin u| ≤ a * 1 := mul_le_mul_of_nonneg_left hsinabs ha.le
        _ = a := by ring
        _ < 1 := ha1
    have harglo : -1 < a * Real.sin u := (abs_lt.mp hprod).1
    have harghi : a * Real.sin u < 1 := (abs_lt.mp hprod).2
    have hinner : HasDerivAt (fun x : ℝ => a * Real.sin x) (a * Real.cos u) u := by
      simpa [mul_comm] using (Real.hasDerivAt_sin u).const_mul a
    have hder := (Real.hasDerivAt_arcsin (ne_of_gt harglo) (ne_of_lt harghi)).comp u hinner
    have hrad : 0 < 1 - (a * Real.sin u) ^ 2 := by
      have hzlo := (abs_lt.mp hprod).1
      have hzhi := (abs_lt.mp hprod).2
      have hp : 0 < (1 - a * Real.sin u) * (1 + a * Real.sin u) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [hp]
    dsimp [F, Fp]
    convert hder.const_mul 2 using 1
    · ext x
      rfl
    · field_simp [ne_of_gt (Real.sqrt_pos.2 hrad)]
  have hFnonneg : ∀ u ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ Fp u := by
    intro u hu
    have hu' : 0 < u ∧ u < Real.pi / 2 := by
      simpa [min_eq_left (show (0 : ℝ) ≤ Real.pi / 2 by positivity),
        max_eq_right (show (0 : ℝ) ≤ Real.pi / 2 by positivity)] using hu
    have hcosu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu'.2⟩
    have hsinabs : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
    have hprod : |a * Real.sin u| < 1 := by
      rw [abs_mul, abs_of_nonneg ha.le]
      calc
        a * |Real.sin u| ≤ a * 1 := mul_le_mul_of_nonneg_left hsinabs ha.le
        _ = a := by ring
        _ < 1 := ha1
    have hd : 0 < 1 - (a * Real.sin u) ^ 2 := by
      have hzlo := (abs_lt.mp hprod).1
      have hzhi := (abs_lt.mp hprod).2
      have hp : 0 < (1 - a * Real.sin u) * (1 + a * Real.sin u) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [hp]
    dsimp [Fp]
    positivity
  have hchange (l : ℕ) :
      (∫ u in (0 : ℝ)..(Real.pi / 2), (G l ∘ F) u * Fp u) =
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2J l r := by
    rw [intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0 : ℝ)) (b := Real.pi / 2) hFcont.continuousOn hFderiv hFnonneg]
    rw [hF0, hFend]
    rfl
  have hpoint0 : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      (G 0 ∘ F) u * Fp u = Real.sqrt 2 := by
    intro u hu
    have hcosu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by
      have hp : (0 : ℝ) < Real.pi / 2 := by positivity
      exact lt_trans (neg_lt_zero.mpr hp) hu.1, hu.2⟩
    have hsinabs : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
    have hprod : |a * Real.sin u| < 1 := by
      rw [abs_mul, abs_of_nonneg ha.le]
      calc
        a * |Real.sin u| ≤ a * 1 := mul_le_mul_of_nonneg_left hsinabs ha.le
        _ = a := by ring
        _ < 1 := ha1
    have harglo : -1 < a * Real.sin u := (abs_lt.mp hprod).1
    have harghi : a * Real.sin u < 1 := (abs_lt.mp hprod).2
    have hq : 0 < Real.sqrt (1 - (a * Real.sin u) ^ 2) := by
      apply Real.sqrt_pos.2
      have hzlo := (abs_lt.mp hprod).1
      have hzhi := (abs_lt.mp hprod).2
      have hp : 0 < (1 - a * Real.sin u) * (1 + a * Real.sin u) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [hp]
    have hsinz : Real.sin (Real.arcsin (a * Real.sin u)) = a * Real.sin u :=
      Real.sin_arcsin (by linarith) (by linarith)
    have hcosF : Real.cos (F u) = 1 - 2 * (a * Real.sin u) ^ 2 := by
      have hrad : 0 ≤ 1 - (a * Real.sin u) ^ 2 := by
        have hradpos := Real.sqrt_pos.1 hq
        linarith
      dsimp [F]
      rw [Real.cos_two_mul, Real.cos_arcsin, Real.sq_sqrt hrad]
      ring
    have hcosr : Real.cos r = 1 - 2 * a ^ 2 := by
      rw [show r = 2 * (r / 2) by ring, Real.cos_two_mul]
      have hsqr := Real.sin_sq_add_cos_sq (r / 2)
      dsimp [a]
      nlinarith
    have hden : Real.cos (F u) - Real.cos r = 2 * a ^ 2 * (Real.cos u) ^ 2 := by
      rw [hcosF, hcosr]
      nlinarith [Real.sin_sq_add_cos_sq u]
    have hsqrtd : Real.sqrt (Real.cos (F u) - Real.cos r) = Real.sqrt 2 * a * Real.cos u := by
      rw [hden, show 2 * a ^ 2 * (Real.cos u) ^ 2 = 2 * (a * Real.cos u) ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (mul_nonneg ha.le hcosu.le)]
      exact (mul_assoc (Real.sqrt 2) a (Real.cos u)).symm
    have hnum : Real.cos ((((0 : ℕ) : ℝ) + 1 / 2) * F u) =
        Real.sqrt (1 - (a * Real.sin u) ^ 2) := by
      norm_num
      rw [show (1 / 2 : ℝ) * F u = Real.arcsin (a * Real.sin u) by dsimp [F]; ring,
        Real.cos_arcsin]
    change (Real.cos ((((0 : ℕ) : ℝ) + 1 / 2) * F u) /
        Real.sqrt (Real.cos (F u) - Real.cos r)) *
        (2 * a * Real.cos u / Real.sqrt (1 - (a * Real.sin u) ^ 2)) = Real.sqrt 2
    rw [hnum, hsqrtd]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      simpa [pow_two] using (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
    have hs2pow : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [ne_of_gt ha, ne_of_gt hcosu, ne_of_gt hq]
    rw [hs2pow]
    have hqmatch : 0 < Real.sqrt (1 - a ^ 2 * (Real.sin u) ^ 2) := by
      convert hq using 1 <;> ring
    field_simp [ne_of_gt hqmatch]
  have hpoint1 : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      (G 1 ∘ F) u * Fp u = Real.sqrt 2 * (1 - 4 * (a * Real.sin u) ^ 2) := by
    intro u hu
    have hcosu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by
      have hp : (0 : ℝ) < Real.pi / 2 := by positivity
      exact lt_trans (neg_lt_zero.mpr hp) hu.1, hu.2⟩
    have hsinabs : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
    have hprod : |a * Real.sin u| < 1 := by
      rw [abs_mul, abs_of_nonneg ha.le]
      calc
        a * |Real.sin u| ≤ a * 1 := mul_le_mul_of_nonneg_left hsinabs ha.le
        _ = a := by ring
        _ < 1 := ha1
    have harglo : -1 < a * Real.sin u := (abs_lt.mp hprod).1
    have harghi : a * Real.sin u < 1 := (abs_lt.mp hprod).2
    have hq : 0 < Real.sqrt (1 - (a * Real.sin u) ^ 2) := by
      apply Real.sqrt_pos.2
      have hzlo := (abs_lt.mp hprod).1
      have hzhi := (abs_lt.mp hprod).2
      have hp : 0 < (1 - a * Real.sin u) * (1 + a * Real.sin u) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [hp]
    have hcosarcsin : Real.cos (Real.arcsin (a * Real.sin u)) =
        Real.sqrt (1 - (a * Real.sin u) ^ 2) := Real.cos_arcsin _
    have hsinz : Real.sin (Real.arcsin (a * Real.sin u)) = a * Real.sin u :=
      Real.sin_arcsin (by linarith) (by linarith)
    have hcosr : Real.cos r = 1 - 2 * a ^ 2 := by
      rw [show r = 2 * (r / 2) by ring, Real.cos_two_mul]
      have hsqr := Real.sin_sq_add_cos_sq (r / 2)
      dsimp [a]
      nlinarith
    have hcosF : Real.cos (F u) = 1 - 2 * (a * Real.sin u) ^ 2 := by
      have hrad : 0 ≤ 1 - (a * Real.sin u) ^ 2 := by
        have hradpos := Real.sqrt_pos.1 hq
        linarith
      dsimp [F]
      rw [Real.cos_two_mul, hcosarcsin, Real.sq_sqrt hrad]
      ring
    have hden : Real.cos (F u) - Real.cos r = 2 * a ^ 2 * (Real.cos u) ^ 2 := by
      rw [hcosF, hcosr]
      nlinarith [Real.sin_sq_add_cos_sq u]
    have hsqrtd : Real.sqrt (Real.cos (F u) - Real.cos r) = Real.sqrt 2 * a * Real.cos u := by
      rw [hden, show 2 * a ^ 2 * (Real.cos u) ^ 2 = 2 * (a * Real.cos u) ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (mul_nonneg ha.le hcosu.le)]
      exact (mul_assoc (Real.sqrt 2) a (Real.cos u)).symm
    have htriple (x : ℝ) : Real.cos (3 * x) = Real.cos x * (1 - 4 * (Real.sin x) ^ 2) := by
      rw [Real.cos_three_mul]
      have hh := Real.sin_sq_add_cos_sq x
      have hhmul := congrArg (fun y : ℝ => y * Real.cos x) hh
      nlinarith [hhmul]
    have hnum : Real.cos ((((1 : ℕ) : ℝ) + 1 / 2) * F u) =
        Real.sqrt (1 - (a * Real.sin u) ^ 2) * (1 - 4 * (a * Real.sin u) ^ 2) := by
      norm_num
      rw [show (3 / 2 : ℝ) * F u = 3 * Real.arcsin (a * Real.sin u) by dsimp [F]; ring,
        htriple, hcosarcsin, hsinz]
    change (Real.cos ((((1 : ℕ) : ℝ) + 1 / 2) * F u) /
        Real.sqrt (Real.cos (F u) - Real.cos r)) *
        (2 * a * Real.cos u / Real.sqrt (1 - (a * Real.sin u) ^ 2)) =
        Real.sqrt 2 * (1 - 4 * (a * Real.sin u) ^ 2)
    rw [hnum, hsqrtd]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      simpa [pow_two] using (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
    have hqmatch : 0 < Real.sqrt (1 - a ^ 2 * (Real.sin u) ^ 2) := by
      convert hq using 1 <;> ring
    have hs2pow : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [ne_of_gt ha, ne_of_gt hcosu, ne_of_gt hq, ne_of_gt hqmatch]
    rw [hs2pow]
  have hcalc0 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2J 0 r = Real.pi / Real.sqrt 2 := by
    rw [← hchange 0]
    rw [intervalIntegral.integral_congr_Ioo_of_le (by positivity) hpoint0]
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      simpa [pow_two] using (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
    have hroot : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp [hroot]
    nlinarith [Real.pi_pos, hs2]
  have hcalc1 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2J 1 r = Real.cos r * (Real.pi / Real.sqrt 2) := by
    rw [← hchange 1]
    rw [intervalIntegral.integral_congr_Ioo_of_le (by positivity) hpoint1]
    have hfun : (fun x : ℝ => Real.sqrt 2 * (1 - 4 * (a * Real.sin x) ^ 2)) =
        fun x => Real.sqrt 2 - (4 * a ^ 2 * Real.sqrt 2) * (Real.sin x) ^ 2 := by
      funext x
      ring
    rw [hfun]
    have hconst : IntervalIntegrable (fun _ : ℝ => Real.sqrt 2) MeasureTheory.volume 0 (Real.pi / 2) :=
      (continuous_const : Continuous (fun _ : ℝ => Real.sqrt 2)).intervalIntegrable 0 (Real.pi / 2)
    have htrig : IntervalIntegrable (fun x : ℝ => (4 * a ^ 2 * Real.sqrt 2) * (Real.sin x) ^ 2)
        MeasureTheory.volume 0 (Real.pi / 2) := by
      have hc : Continuous (fun x : ℝ => (4 * a ^ 2 * Real.sqrt 2) * (Real.sin x) ^ 2) := by
        fun_prop
      exact hc.intervalIntegrable 0 (Real.pi / 2)
    rw [intervalIntegral.integral_sub hconst htrig]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul]
    rw [integral_sin_sq]
    simp
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      simpa [pow_two] using (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
    have hcosr' : Real.cos r = 1 - 2 * a ^ 2 := by
      rw [show r = 2 * (r / 2) by ring, Real.cos_two_mul]
      have hsqr := Real.sin_sq_add_cos_sq (r / 2)
      dsimp [a]
      nlinarith
    have hroot : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    rw [hcosr']
    field_simp [hroot]
    simp [pow_two, hs2]
    ring
  exact ⟨hcalc0, hcalc1⟩


end SphereLib.Slepian.Internal.TotalVariance.JInitial
