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
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Ratio

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! The proof of `BulkVariance.KernelShell.GapLipschitz`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelShell.GapLipschitz

theorem h3ks_quotient_le {a b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ b) : a / b ≤ 1 / d := by
  have hcross : a * d ≤ (1 : ℝ) * b := by
    calc
      a * d ≤ b := h
      _ = 1 * b := by ring
  exact (div_le_div_iff₀ hb hd).2 hcross

theorem h3ks_radical_quotient_bound {a b ρ σ x : ℝ}
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hD : 0 < 1 - x ^ 2)
    (hkey : (1 - x ^ 2) * σ ^ 2 = a ^ 2 - b ^ 2)
    (hgap : a ^ 2 * (1 - ρ ^ 2) ≤ a ^ 2 - b ^ 2) :
    a / (σ * Real.sqrt (1 - x ^ 2)) ≤ 1 / Real.sqrt (1 - ρ ^ 2) := by
  have hRrad : 0 < 1 - ρ ^ 2 := by
    have hleft : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hright : 0 < 1 + ρ := by linarith
    calc
      0 < (1 - ρ) * (1 + ρ) := mul_pos hleft hright
      _ = 1 - ρ ^ 2 := by ring
  have hRpos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.2 hRrad
  have hDpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 hD
  have hDσpos : 0 < σ * Real.sqrt (1 - x ^ 2) := mul_pos hσ hDpos
  have hprodSq : (a * Real.sqrt (1 - ρ ^ 2)) ^ 2 ≤
      (σ * Real.sqrt (1 - x ^ 2)) ^ 2 := by
    have hDsqrt : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (le_of_lt hD)
    have hRsqrt : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
      Real.sq_sqrt (le_of_lt hRrad)
    rw [mul_pow, mul_pow, hDsqrt, hRsqrt]
    calc
      a ^ 2 * (1 - ρ ^ 2) ≤ a ^ 2 - b ^ 2 := hgap
      _ = (1 - x ^ 2) * σ ^ 2 := hkey.symm
      _ = σ ^ 2 * (1 - x ^ 2) := by ring
  have hleft : 0 ≤ a * Real.sqrt (1 - ρ ^ 2) :=
    mul_nonneg (le_of_lt ha) (Real.sqrt_nonneg _)
  have hright : 0 ≤ σ * Real.sqrt (1 - x ^ 2) :=
    mul_nonneg (le_of_lt hσ) (Real.sqrt_nonneg _)
  have hprod : a * Real.sqrt (1 - ρ ^ 2) ≤ σ * Real.sqrt (1 - x ^ 2) :=
    (sq_le_sq₀ hleft hright).mp hprodSq
  exact @h3ks_quotient_le a (σ * Real.sqrt (1 - x ^ 2))
    (Real.sqrt (1 - ρ ^ 2)) hDσpos hRpos hprod

theorem h3ks_gap_deriv_bound
    (hcr : SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crRatio)
    (Θ δ d : ℝ) (hΘ : 0 < Θ) (hΘpi : Θ ≤ Real.pi / 2)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg : SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d)
    (L m : ℕ) (hbulk : SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m)
    {z : ℝ} (hz : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d) :
    DifferentiableAt ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) z ∧
      |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) z| ≤
        1 / Real.sqrt (1 - ((1 - δ) / (1 - δ / 2)) ^ 2) := by
  obtain ⟨ρ, hρeq⟩ : ∃ r : ℝ, r = (1 - δ) / (1 - δ / 2) := ⟨_, rfl⟩
  obtain ⟨u, hueq⟩ : ∃ v : ℝ, v = (m : ℝ) / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := ⟨_, rfl⟩
  obtain ⟨σ, hσeq⟩ : ∃ v : ℝ, v = Real.sqrt (1 - u ^ 2) := ⟨_, rfl⟩
  obtain ⟨x, hxeq⟩ : ∃ v : ℝ, v = Real.cos z / σ := ⟨_, rfl⟩
  have hden : 0 < 1 - δ / 2 := by linarith
  have hρ0 : 0 < ρ := by
    rw [hρeq]
    exact div_pos (by linarith) hden
  have hρle : 0 ≤ ρ := le_of_lt hρ0
  have hρ1 : ρ < 1 := by
    rw [hρeq, div_lt_one hden]
    linarith
  have hdata := hcr Θ δ d L m L z hΘ hΘpi hδ hδ1 hg hbulk (Or.inl rfl) hz
  have hsinΘ : 0 < Real.sin Θ :=
    Real.sin_pos_of_pos_of_lt_pi hΘ (by linarith [Real.pi_pos])
  have hsin : 0 < Real.sin z := by
    have hlow := hdata.1
    have hprod : 0 < (1 - δ / 2) * Real.sin Θ := mul_pos hden hsinΘ
    exact lt_of_lt_of_le hprod hlow
  have hu0 : 0 ≤ u := by
    rw [hueq]
    exact hdata.2.1
  have huratio : u / Real.sin z ≤ ρ := by
    rw [hueq, hρeq]
    exact hdata.2.2.2
  have hu_le : u ≤ ρ * Real.sin z := (div_le_iff₀ hsin).mp huratio
  have hu_lt_sin : u < Real.sin z := by
    calc
      u ≤ ρ * Real.sin z := hu_le
      _ < 1 * Real.sin z := mul_lt_mul_of_pos_right hρ1 hsin
      _ = Real.sin z := one_mul _
  have hu_lt_one : u < 1 := lt_of_lt_of_le hu_lt_sin (Real.sin_le_one z)
  have hσpos : 0 < σ := by
    rw [hσeq]
    exact Real.sqrt_pos.2 (by nlinarith [hu0, hu_lt_one])
  have hσsq : σ ^ 2 = 1 - u ^ 2 := by
    rw [hσeq]
    exact Real.sq_sqrt (by nlinarith [hu0, hu_lt_one])
  have hsinminusc : 0 < Real.sin z ^ 2 - u ^ 2 := by
    nlinarith [hu0, hsin, hu_lt_sin]
  have hcoslt : Real.cos z ^ 2 < 1 - u ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq z, hsinminusc]
  have hσcos : Real.cos z < σ := by
    nlinarith [sq_nonneg (Real.cos z - σ), hσsq, hcoslt]
  have hσnegcos : -σ < Real.cos z := by
    nlinarith [sq_nonneg (Real.cos z + σ), hσsq, hcoslt]
  have hxlo : -1 < x := by
    rw [hxeq]
    apply (lt_div_iff₀ hσpos).2
    simpa using hσnegcos
  have hxhi : x < 1 := by
    rw [hxeq]
    apply (div_lt_iff₀ hσpos).2
    simpa using hσcos
  have hxpow : 0 < 1 - x ^ 2 := by nlinarith
  have houter : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - x ^ 2))) x :=
    Real.hasDerivAt_arccos (ne_of_gt hxlo) (ne_of_lt hxhi)
  have hinner : HasDerivAt (fun y : ℝ => Real.cos y / σ) (-Real.sin z / σ) z :=
    (Real.hasDerivAt_cos z).div_const σ
  have hcomp := houter.comp_of_eq z hinner hxeq
  have hfunEq : SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m =
      Real.arccos ∘ (fun y : ℝ => Real.cos y / σ) := by
    funext y
    change Real.arccos (Real.cos y / Real.sqrt
      (1 - ((m : ℝ) / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) ^ 2)) =
        Real.arccos (Real.cos y / σ)
    rw [hσeq, hueq]
  have hfun : HasDerivAt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m)
      ((-(1 / Real.sqrt (1 - x ^ 2))) * (-Real.sin z / σ)) z := by
    rw [hfunEq]
    exact hcomp
  have hderiv : deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) z =
      (-(1 / Real.sqrt (1 - x ^ 2))) * (-Real.sin z / σ) := hfun.deriv
  have hDpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 hxpow
  have hDσpos : 0 < σ * Real.sqrt (1 - x ^ 2) := mul_pos hσpos hDpos
  have hkey : (1 - x ^ 2) * σ ^ 2 = Real.sin z ^ 2 - u ^ 2 := by
    rw [hxeq]
    field_simp [ne_of_gt hσpos]
    nlinarith [hσsq, Real.sin_sq_add_cos_sq z]
  have hrhosin : 0 ≤ ρ * Real.sin z := mul_nonneg hρle (le_of_lt hsin)
  have huSq : u ^ 2 ≤ (ρ * Real.sin z) ^ 2 :=
    (sq_le_sq₀ hu0 hrhosin).2 hu_le
  have huSq' : u ^ 2 ≤ ρ ^ 2 * Real.sin z ^ 2 := by
    simpa only [mul_pow, mul_assoc] using huSq
  have hgapSq : Real.sin z ^ 2 * (1 - ρ ^ 2) ≤ Real.sin z ^ 2 - u ^ 2 := by
    calc
      Real.sin z ^ 2 * (1 - ρ ^ 2) = Real.sin z ^ 2 - ρ ^ 2 * Real.sin z ^ 2 := by ring
      _ ≤ Real.sin z ^ 2 - u ^ 2 := sub_le_sub_left huSq' _
  have hquot := h3ks_radical_quotient_bound hsin hρle hρ1 hσpos hxpow hkey hgapSq
  constructor
  · exact hfun.differentiableAt
  · rw [hderiv]
    have hderivval : (-(1 / Real.sqrt (1 - x ^ 2))) * (-Real.sin z / σ) =
        Real.sin z / (σ * Real.sqrt (1 - x ^ 2)) := by
      field_simp [ne_of_gt hσpos, ne_of_gt hDpos]
      <;> ring
    rw [hderivval, abs_of_pos (div_pos hsin hDσpos)]
    rw [hρeq] at hquot
    exact hquot

theorem main : SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksGapLipschitz := by
  have hcr : SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crRatio :=
    SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Ratio.main
  intro Θ δ d hΘ hΘpi hδ hδ1 hg
  let C : ℝ := 1 / Real.sqrt (1 - ((1 - δ) / (1 - δ / 2)) ^ 2)
  have hden : 0 < 1 - δ / 2 := by linarith
  have hρ0 : 0 < (1 - δ) / (1 - δ / 2) := div_pos (by linarith) hden
  have hρle : 0 ≤ (1 - δ) / (1 - δ / 2) := le_of_lt hρ0
  have hρ1 : (1 - δ) / (1 - δ / 2) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hC : 0 < C := by
    dsimp [C]
    apply div_pos
    · norm_num
    · apply Real.sqrt_pos.2
      nlinarith [hρ0, hρ1]
  refine ⟨C, hC, ?_⟩
  intro L m hbulk t ht s hs
  have hderivAt (z : ℝ) (hz : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d) :
      DifferentiableAt ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) z ∧
        |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) z| ≤ C := by
    simpa [C] using h3ks_gap_deriv_bound hcr Θ δ d hΘ hΘpi hδ hδ1 hg L m hbulk hz
  by_cases hts : t < s
  · have hcont : ContinuousOn (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) (Set.Icc t s) := by
      intro z hz
      have hzJ : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
        change Θ - d ≤ z ∧ z ≤ Real.pi / 2 + d
        change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d at ht
        change Θ - d ≤ s ∧ s ≤ Real.pi / 2 + d at hs
        exact ⟨ht.1.trans hz.1, hz.2.trans hs.2⟩
      exact (hderivAt z hzJ).1.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) (Set.Ioo t s) := by
      intro z hz
      have hzJ : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
        change Θ - d ≤ z ∧ z ≤ Real.pi / 2 + d
        change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d at ht
        change Θ - d ≤ s ∧ s ≤ Real.pi / 2 + d at hs
        exact ⟨ht.1.trans (le_of_lt hz.1), (le_of_lt hz.2).trans hs.2⟩
      exact (hderivAt z hzJ).1.differentiableWithinAt
    obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope
      (f := SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) hts hcont hdiff
    have hcJ : c ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      change Θ - d ≤ c ∧ c ≤ Real.pi / 2 + d
      change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d at ht
      change Θ - d ≤ s ∧ s ≤ Real.pi / 2 + d at hs
      exact ⟨ht.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans hs.2⟩
    have hgap : 0 < s - t := sub_pos.mpr hts
    have heq' : SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m s -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t =
          deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) c * (s - t) := by
      rw [heq]
      field_simp
    calc
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m s -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t| =
        |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) c * (s - t)| := by rw [heq']
      _ = |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) c| * (s - t) := by
        rw [abs_mul, abs_of_pos hgap]
      _ ≤ C * |s - t| := by
        simpa [abs_of_pos hgap] using mul_le_mul_of_nonneg_right (hderivAt c hcJ).2 (le_of_lt hgap)
  · have hle : s ≤ t := le_of_not_gt hts
    rcases lt_or_eq_of_le hle with hst | heqst
    · have hrev : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m s| ≤ C * |t - s| := by
        have hcont : ContinuousOn (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) (Set.Icc s t) := by
          intro z hz
          have hzJ : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
            change Θ - d ≤ z ∧ z ≤ Real.pi / 2 + d
            change Θ - d ≤ s ∧ s ≤ Real.pi / 2 + d at hs
            change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d at ht
            exact ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩
          exact (hderivAt z hzJ).1.continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) (Set.Ioo s t) := by
          intro z hz
          have hzJ : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
            change Θ - d ≤ z ∧ z ≤ Real.pi / 2 + d
            change Θ - d ≤ s ∧ s ≤ Real.pi / 2 + d at hs
            change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d at ht
            exact ⟨hs.1.trans (le_of_lt hz.1), (le_of_lt hz.2).trans ht.2⟩
          exact (hderivAt z hzJ).1.differentiableWithinAt
        obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope
          (f := SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) hst hcont hdiff
        have hcJ : c ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
          change Θ - d ≤ c ∧ c ≤ Real.pi / 2 + d
          change Θ - d ≤ s ∧ s ≤ Real.pi / 2 + d at hs
          change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d at ht
          exact ⟨hs.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans ht.2⟩
        have hgap : 0 < t - s := sub_pos.mpr hst
        have heq' : SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m s =
              deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) c * (t - s) := by
          rw [heq]
          field_simp
        calc
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t -
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m s| =
            |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) c * (t - s)| := by rw [heq']
          _ = |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m) c| * (t - s) := by
            rw [abs_mul, abs_of_pos hgap]
          _ ≤ C * |t - s| := by
            simpa [abs_of_pos hgap] using mul_le_mul_of_nonneg_right (hderivAt c hcJ).2 (le_of_lt hgap)
      simpa [abs_sub_comm] using hrev
    · subst t
      simp


end SphereLib.Slepian.Internal.BulkVariance.KernelShell.GapLipschitz
