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
import SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs

/-! The proof of `BulkVariance.WkbResidual.Assemble`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Assemble


theorem q_contAt_of_sin_ne_zero (l m : ℕ) (x : ℝ) (hs : Real.sin x ≠ 0) :
    ContinuousAt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) x := by
  change ContinuousAt (fun y : ℝ => Real.sqrt (1 - ((m : ℝ) / (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * Real.sin y)) ^ 2)) x
  have hk : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l ≠ 0 := by
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    positivity
  have hd : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * Real.sin x ≠ 0 := mul_ne_zero hk hs
  have hdiv : ContinuousAt (fun y : ℝ => (m : ℝ) / (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * Real.sin y)) x := by
    exact continuousAt_const.div (continuousAt_const.mul Real.continuous_sin.continuousAt) hd
  have hin : ContinuousAt (fun y : ℝ => 1 - ((m : ℝ) / (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * Real.sin y)) ^ 2) x := by
    exact continuousAt_const.sub (hdiv.pow 2)
  exact Real.continuous_sqrt.continuousAt.comp hin

theorem sin_nonzero_near_or_eq (x : ℝ) :
    ∃ ε > 0, ∀ y : ℝ, |y - x| < ε → (y = x ∨ Real.sin y ≠ 0) := by
  by_cases hs : Real.sin x = 0
  · refine ⟨Real.pi, Real.pi_pos, ?_⟩
    intro y hy
    by_cases hxy : y = x
    · exact Or.inl hxy
    · right
      have hbounds : -Real.pi < y - x ∧ y - x < Real.pi := abs_lt.mp hy
      have hsdiff : Real.sin (y - x) ≠ 0 := by
        intro hzero
        have hz := (Real.sin_eq_zero_iff_of_lt_of_lt hbounds.1 hbounds.2).1 hzero
        exact hxy (by linarith)
      have hcos : Real.cos x ≠ 0 := by
        intro hc
        nlinarith [Real.sin_sq_add_cos_sq x]
      have hadd : Real.sin y = Real.sin x * Real.cos (y - x) + Real.cos x * Real.sin (y - x) := by
        rw [← Real.sin_add]
        congr 1 <;> ring
      rw [hadd, hs]
      simpa using mul_ne_zero hcos hsdiff
  · have hsinpos : 0 < |Real.sin x| := abs_pos.mpr hs
    have hevent : {z : ℝ | Real.sin z ∈ Metric.ball (Real.sin x) (|Real.sin x| / 2)} ∈ nhds x :=
      Real.continuous_sin.continuousAt.eventually
        (Metric.ball_mem_nhds _ (by positivity))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hevent
    refine ⟨ε, hε, ?_⟩
    intro y hy
    have hyball : y ∈ Metric.ball x ε := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hball : Real.sin y ∈ Metric.ball (Real.sin x) (|Real.sin x| / 2) := hsub hyball
    right
    intro hzero
    have hdist : |Real.sin y - Real.sin x| < |Real.sin x| / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hball
    rw [hzero] at hdist
    have : |Real.sin x| < |Real.sin x| / 2 := by simpa [abs_neg] using hdist
    linarith

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrPhase →
    SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrIdentity →
    SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrAmp →
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
      (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3regBulk Θ δ d B) →
      ∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3residual Θ δ d B := by
  intro hphase hidentity hamp Θ δ d hΘ hd hreg
  obtain ⟨B, hBpos, hregBulk⟩ := hreg
  obtain ⟨C, hCpos, hAmp⟩ := hamp (Real.sqrt (2 / Real.pi)) B hBpos
  let D : ℝ := 2 * C + 2 * C * B
  let R : ℝ := C + B * C
  let Bnew : ℝ := C + D + R + 1
  have hDnonneg : 0 ≤ D := by dsimp [D]; positivity
  have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
  have hBnewpos : 0 < Bnew := by dsimp [Bnew]; positivity
  have hCB : C ≤ Bnew := by dsimp [Bnew, D, R]; linarith [hCpos]
  have hDB : D ≤ Bnew := by dsimp [Bnew, D, R]; linarith [hCpos, hDnonneg, hRnonneg]
  have hRB : R ≤ Bnew := by dsimp [Bnew, D, R]; linarith [hCpos, hDnonneg, hRnonneg]
  refine ⟨Bnew, hBnewpos, ?_⟩
  intro L m l hbulk hpair t ht
  have hreg : SphereLib.Slepian.Internal.BulkVariance.Defs.t3reg
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3r
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d) B := hregBulk L m l hbulk hpair
  obtain ⟨hcont, hlo, hhi, hqp, hqpp, hr⟩ := hreg t ht
  have hpiJ : Real.pi / 2 ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3J]
    constructor <;> linarith
  obtain ⟨ε, hε, hsinNear⟩ := sin_nonzero_near_or_eq t
  have hJpath : Set.uIcc (Real.pi / 2) t ⊆ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d :=
    Set.uIcc_subset_Icc hpiJ ht
  have hnearFilter : Metric.ball t ε ∈ nhds t := Metric.ball_mem_nhds t hε
  have hphaseEventually : ∀ᶠ z in nhds t,
      HasDerivAt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m)
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m z) z := by
    filter_upwards [hnearFilter] with z hzb
    have hz : |z - t| < ε := by
      have hdist : dist z t < ε := Metric.mem_ball.mp hzb
      simpa [Real.dist_eq] using hdist
    apply hphase l m z
    intro w hw
    have hparts : w ∈ Set.uIcc (Real.pi / 2) t ∪ Set.uIcc t z :=
      Set.uIcc_subset_uIcc_union_uIcc hw
    rcases hparts with hwfirst | hwsecond
    · have hwJ : w ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := hJpath hwfirst
      exact ((hreg w hwJ).1).continuousAt
    · have hdist : |w - t| ≤ |z - t| := by
        rcases Set.mem_uIcc.mp hwsecond with hleft | hright
        · rw [abs_of_nonneg (by linarith : 0 ≤ w - t), abs_of_nonneg (by linarith : 0 ≤ z - t)]
          linarith
        · rw [abs_sub_comm w t, abs_sub_comm z t,
            abs_of_nonneg (by linarith : 0 ≤ t - w), abs_of_nonneg (by linarith : 0 ≤ t - z)]
          linarith
      rcases hsinNear w (lt_of_le_of_lt hdist hz) with hwt | hsin
      · subst w
        exact hcont.continuousAt
      · exact q_contAt_of_sin_ne_zero l m w hsin
  have hqpos : 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t := by
    have hone : 0 < 1 / B := one_div_pos.mpr hBpos
    exact lt_of_lt_of_le hone hlo
  have hklo : 1 / 2 ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    linarith
  have hkpos : 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by linarith
  have hID := hidentity (Real.sqrt (2 / Real.pi))
    (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l)
    (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)
    (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m) t hcont hqpos hphaseEventually
  rcases hID with ⟨hvcont, hvderiv, hveres⟩
  have hAmpBounds := hAmp (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t
    hcont hlo hhi hqp hqpp
  rcases hAmpBounds with ⟨hA, hAp, hApp⟩
  have hqabs : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t| ≤ B := by
    rw [abs_of_nonneg (le_of_lt hqpos)]
    exact hhi
  have hkqabs : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t| ≤
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * B := by
    rw [abs_mul, abs_of_pos hkpos, abs_of_nonneg (le_of_lt hqpos)]
    exact mul_le_mul_of_nonneg_left hhi (le_of_lt hkpos)
  have hcos : |Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)| ≤ 1 := Real.abs_sin_le_one _
  have hvabs : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t| ≤ C := by
    change |SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t *
      Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)| ≤ C
    rw [abs_mul]
    calc
      _ ≤ C * 1 := mul_le_mul hA hcos (abs_nonneg _) (le_of_lt hCpos)
      _ = C := by ring
  have hvderivabs : |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) t| ≤
      C + C * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * B) := by
    have hderiv' := hvderiv
    change deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) t = _ at hderiv'
    rw [hderiv']
    calc
      abs (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)) t * Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t) -
          SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t *
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t) *
            Real.sin (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t))
          ≤ abs (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)) t * Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)) +
            abs (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t *
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t) *
              Real.sin (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)) := abs_sub _ _
      _ = |deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)) t| *
          |Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)| +
          |SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t| *
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t| *
          |Real.sin (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)| := by
        simp only [abs_mul, mul_assoc]
      _ ≤ C + C * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * B) := by
        have hterm1 :
            |deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
                (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)) t| *
              |Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)| ≤ C := by
          calc
            _ ≤ C * 1 := mul_le_mul hAp hcos (abs_nonneg _) (le_of_lt hCpos)
            _ = C := by ring
        have hterm2 :
            |SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
                (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t| *
              |SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t| *
              |Real.sin (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)| ≤
                C * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * B) := by
          have hmul := mul_le_mul hA hkqabs (abs_nonneg _) (le_of_lt hCpos)
          calc
            _ ≤ (C * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * B)) * 1 :=
              mul_le_mul hmul hsin (abs_nonneg _) (by positivity)
            _ = C * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * B) := by ring
        exact add_le_add hterm1 hterm2
  have hcoef : C + C * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * B) ≤ D * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by
    dsimp [D]
    have htwo : 1 ≤ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by linarith
    nlinarith [mul_nonneg (le_of_lt hCpos) (by linarith : 0 ≤ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l - 1),
      mul_nonneg (mul_nonneg (le_of_lt hCpos) (le_of_lt hBpos))
        (by linarith : 0 ≤ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l - 1)]
  have hvfun : SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m =
      SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrV (Real.sqrt (2 / Real.pi))
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m) := by
    funext z
    rfl
  have hvsecond : ContDiffAt ℝ 2 (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) t := by
    rw [hvfun]
    exact hvcont
  have hvderivBound : |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) t| ≤
      Bnew * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by
    have hDnew : D ≤ Bnew := hDB
    calc
      |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) t| ≤ D * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := le_trans hvderivabs hcoef
      _ ≤ Bnew * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := mul_le_mul_of_nonneg_right hDnew (le_of_lt hkpos)
  have hresidualEq :
      deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) t +
        ((SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l) ^ 2 *
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t) ^ 2 + SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t) *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t =
      (deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m))) t +
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t *
          SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t) *
        Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t) := by
    rw [hvfun]
    have hVpoint : SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrV (Real.sqrt (2 / Real.pi))
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m)
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m) t =
        SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t *
          Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t) := rfl
    rw [hVpoint] at hveres ⊢
    linear_combination 1 * hveres
  have hresidAbs :
      |deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) t +
        ((SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l) ^ 2 *
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t) ^ 2 + SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t) *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t| ≤ R := by
    have hsecondA : abs (deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m))) t) ≤ C := hApp
    have hprod : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t| *
        |SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t| ≤ B * C := by
      calc
        _ ≤ B * |SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t| :=
          mul_le_mul_of_nonneg_right hr (abs_nonneg _)
        _ ≤ B * C := mul_le_mul_of_nonneg_left hA (le_of_lt hBpos)
    have hsum : abs (deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m))) t +
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t *
          SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t) ≤ C + B * C := by
      calc
        _ ≤ abs (deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m))) t) +
            abs (SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t *
              SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
                (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t) := abs_add_le _ _
        _ = abs (deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m))) t) +
            |SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t| *
              |SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
                (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t| := by rw [abs_mul]
        _ ≤ C + B * C := by linarith
    rw [hresidualEq]
    change |(deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m))) t +
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t *
          SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t) *
        Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)| ≤ R
    rw [abs_mul]
    change abs (deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m))) t +
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t *
            SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t) *
        |Real.cos (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase l m t)| ≤ C + B * C
    calc
      _ ≤ abs (deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m))) t +
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t *
            SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA (Real.sqrt (2 / Real.pi))
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m) t) * 1 :=
        mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = _ := by ring
      _ ≤ C + B * C := hsum
  have hvalBound : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t| ≤ Bnew := le_trans hvabs hCB
  have hresidBound :
      |deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) t +
        ((SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l) ^ 2 *
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m t) ^ 2 + SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t) *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t| ≤ Bnew := le_trans hresidAbs hRB
  constructor
  · exact hvsecond
  constructor
  · exact hvalBound
  constructor
  · exact hvderivBound
  · exact hresidBound


end SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Assemble
