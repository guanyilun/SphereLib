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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! The proof of `BulkVariance.KernelShell.Denominator`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelShell.Denominator

lemma ks_sin_min_helper {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    min (Real.sin a) (Real.sin b) ≤ Real.sin x := by
  exact strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
    ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hx

lemma ks_cos_taylor_helper {t s : ℝ} (hts : t < s) :
    |Real.cos t - Real.cos s - Real.sin t * (s - t)| ≤ (s - t) ^ 2 := by
  have hne : t ≠ s := ne_of_lt hts
  obtain ⟨x, hx, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (x := s) (x₀ := t) (n := 1) hne
    (Real.contDiff_cos.contDiffOn : ContDiffOn ℝ 2 Real.cos (Set.uIcc t s))
  have hmem : t ∈ Set.uIcc t s := by
    rw [Set.uIcc_of_le hts.le]
    exact ⟨le_rfl, hts.le⟩
  have hlin : taylorWithinEval Real.cos 1 (Set.uIcc t s) t s =
      Real.cos t - Real.sin t * (s - t) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    rw [Set.uIcc_of_le hts.le]
    rw [Real.iteratedDerivWithin_cos_Icc 1 hts ⟨le_rfl, hts.le⟩]
    simp
    ring
  have hsecond : iteratedDeriv 2 Real.cos x = -Real.cos x := by
    simpa using congrFun (Real.iteratedDeriv_even_cos 1) x
  rw [hlin, hsecond, Nat.factorial] at hTaylor
  have hsquare : 0 ≤ (s - t) ^ 2 := sq_nonneg (s - t)
  have hcos : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have hcore : |Real.cos s - (Real.cos t - Real.sin t * (s - t))| ≤ (s - t) ^ 2 := by
    rw [hTaylor]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hsquare]
    norm_num
    nlinarith [hcos]
  have hrewrite : Real.cos t - Real.cos s - Real.sin t * (s - t) =
      -(Real.cos s - (Real.cos t - Real.sin t * (s - t))) := by ring
  rw [hrewrite, abs_neg]
  exact hcore

theorem main : ksDenominator := by
  intro Θ d hleft hright
  by_cases hd : d < 0
  · refine ⟨1, by norm_num, ?_⟩
    intro t ht s hs
    have hcontr : Θ ≤ Θ + d := hs.1.trans hs.2
    linarith
  · have hd0 : 0 ≤ d := le_of_not_gt hd
    let a : ℝ := Θ - d
    let b : ℝ := Θ + d
    let c : ℝ := (2 / Real.pi) * min (Real.sin a) (Real.sin b)
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : b < Real.pi := by dsimp [b]; exact hright
    have hsinA : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by dsimp [a,b]; linarith)
    have hsinB : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by dsimp [a,b]; linarith) hb
    have hminpos : 0 < min (Real.sin a) (Real.sin b) := lt_min hsinA hsinB
    refine ⟨c, ?_, ?_⟩
    · dsimp [c]
      positivity
    · intro t ht s hs
      have hta : a ≤ t := ht.1
      have htΘ : t ≤ Θ := ht.2
      have hsΘ : Θ ≤ s := hs.1
      have hsb : s ≤ b := hs.2
      have hts : t ≤ s := htΘ.trans hsΘ
      have ht0 : 0 ≤ t := le_trans ha.le hta
      have hsπ : s ≤ Real.pi := hsb.trans hb.le
      have hgap : 0 ≤ s - t := sub_nonneg.mpr hts
      have hgapπ : s - t ≤ Real.pi := by linarith
      have hmid_mem : (t + s) / 2 ∈ Set.Icc a b := by
        constructor <;> dsimp [a,b] <;> linarith
      have hmid : min (Real.sin a) (Real.sin b) ≤ Real.sin ((t + s) / 2) :=
        ks_sin_min_helper ha.le hb.le (by dsimp [a,b]; linarith) hmid_mem
      have hhalf : (2 / Real.pi) * ((s - t) / 2) ≤ Real.sin ((s - t) / 2) :=
        Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
      have hidentity : Real.cos t - Real.cos s =
          2 * Real.sin ((t + s) / 2) * Real.sin ((s - t) / 2) := by
        rw [Real.cos_sub_cos]
        have hsine : (t - s) / 2 = -((s - t) / 2) := by ring
        rw [hsine, Real.sin_neg]
        ring
      constructor
      · dsimp [c]
        rw [hidentity]
        have hsmid0 : 0 ≤ Real.sin ((t + s) / 2) := hminpos.le.trans hmid
        have hhalf0 : 0 ≤ (2 / Real.pi) * ((s - t) / 2) :=
          mul_nonneg (by positivity) (div_nonneg hgap (by norm_num))
        have hprod : min (Real.sin a) (Real.sin b) * ((s - t) / Real.pi) ≤
            Real.sin ((t + s) / 2) * Real.sin ((s - t) / 2) := by
          have hp := mul_le_mul hmid hhalf hhalf0 hsmid0
          have heq : (2 / Real.pi) * ((s - t) / 2) = (s - t) / Real.pi := by ring
          simpa [heq] using hp
        calc
          (2 / Real.pi) * min (Real.sin a) (Real.sin b) * (s - t) =
              2 * (min (Real.sin a) (Real.sin b) * ((s - t) / Real.pi)) := by ring
          _ ≤ 2 * (Real.sin ((t + s) / 2) * Real.sin ((s - t) / 2)) :=
              mul_le_mul_of_nonneg_left hprod (by norm_num)
          _ = 2 * Real.sin ((t + s) / 2) * Real.sin ((s - t) / 2) := by ring
      · rcases lt_or_eq_of_le hts with hstrict | heq
        · exact ks_cos_taylor_helper hstrict
        · subst s
          simp


end SphereLib.Slepian.Internal.BulkVariance.KernelShell.Denominator
