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
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs

/-! The proof of `BulkVariance.EquatorStirling.Assemble`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Assemble

theorem h3es_phase_even (l m j : ℕ) (hml : m ≤ l) (h : l - m = 2 * j) :
    (((l : ℝ) - (m : ℝ)) * Real.pi / 2) = (j : ℝ) * Real.pi ∧
      Real.cos (((l : ℝ) - (m : ℝ)) * Real.pi / 2) = (-1 : ℝ) ^ j ∧
      Real.sin (((l : ℝ) - (m : ℝ)) * Real.pi / 2) = 0 := by
  have hp : (((l : ℝ) - (m : ℝ)) * Real.pi / 2) = (j : ℝ) * Real.pi := by
    rw [← Nat.cast_sub hml, h]
    push_cast
    ring
  refine ⟨hp, ?_, ?_⟩
  · rw [hp]
    simpa using Real.cos_nat_mul_pi j
  · rw [hp]
    simpa using Real.sin_nat_mul_pi j

theorem h3es_phase_odd (l m j : ℕ) (hml : m ≤ l) (h : l - m = 2 * j + 1) :
    (((l : ℝ) - (m : ℝ)) * Real.pi / 2) = (j : ℝ) * Real.pi + Real.pi / 2 ∧
      Real.cos (((l : ℝ) - (m : ℝ)) * Real.pi / 2) = 0 ∧
      Real.sin (((l : ℝ) - (m : ℝ)) * Real.pi / 2) = (-1 : ℝ) ^ j := by
  have hp : (((l : ℝ) - (m : ℝ)) * Real.pi / 2) = (j : ℝ) * Real.pi + Real.pi / 2 := by
    rw [← Nat.cast_sub hml, h]
    push_cast
    ring
  refine ⟨hp, ?_, ?_⟩
  · rw [hp]
    simp [Real.cos_add, Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  · rw [hp]
    simp [Real.cos_add, Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]

theorem main
    (hModel : SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs.esModel)
    (hEven : SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs.esEven)
    (hOdd : SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs.esOdd)
    (hEq : SphereLib.Slepian.Internal.BulkVariance.Defs.t3eqData)
    (hRate : SphereLib.Slepian.Internal.BulkVariance.Defs.t3binomRate) :
    ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
      ∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3init Θ δ B := by
  intro Θ δ hΘ hΘpi hδ hδ1
  let ρ : ℝ := 1 - δ
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨Ce, hCe, hEvenBound⟩ := hEven hRate ρ hρ0 hρ1
  obtain ⟨Co, hCo, hOddBound⟩ := hOdd hRate ρ hρ0 hρ1
  refine ⟨max Ce Co, ?_, ?_⟩
  · exact lt_of_lt_of_le hCe (le_max_left _ _)
  · intro L m l hbulk hl
    have hpiHalf : Real.pi / 2 < Real.pi := by nlinarith [Real.pi_pos]
    have hsinpos : 0 < Real.sin Θ :=
      Real.sin_pos_of_pos_of_lt_pi hΘ (lt_of_le_of_lt hΘpi hpiHalf)
    have hsinle : Real.sin Θ ≤ 1 := Real.sin_le_one Θ
    have hkpos : 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by
      dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
      positivity
    have hLk : (L : ℝ) ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by
      rcases hl with rfl | rfl
      · dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
        norm_num
      · dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
        push_cast
        linarith
    have hmrho : (m : ℝ) ≤ ρ * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by
      have h0 : (m : ℝ) ≤ ρ * Real.sin Θ * (L : ℝ) := hbulk
      have h1 : ρ * Real.sin Θ * (L : ℝ) ≤ ρ * (L : ℝ) := by
        have hL0 : 0 ≤ (L : ℝ) := by positivity
        nlinarith [mul_nonneg hρ0 hL0, mul_nonneg hρ0 (sub_nonneg.mpr hsinle)]
      have h2 : ρ * (L : ℝ) ≤ ρ * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l :=
        mul_le_mul_of_nonneg_left hLk hρ0
      linarith
    have hm_lt_k : (m : ℝ) < SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by
      have := mul_lt_mul_of_pos_right hρ1 hkpos
      linarith
    have hm_lt_succ : (m : ℝ) < (l : ℝ) + 1 := by
      dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k] at hm_lt_k
      linarith
    have hm_nat_lt : m < l + 1 := by exact_mod_cast hm_lt_succ
    have hml : m ≤ l := by omega
    have htarget := hEq l m hml
    by_cases he : Even (l - m)
    · rw [if_pos he] at htarget
      rcases htarget with ⟨hu, hdu⟩
      obtain ⟨j, hj0⟩ := he
      have hj : l - m = 2 * j := by omega
      have he' : Even (l - m) := ⟨j, by omega⟩
      have hphase := h3es_phase_even l m j hml hj
      have hdiv : (l - m) / 2 = j := by omega
      obtain ⟨hv, hdv⟩ := hModel l m hm_lt_k
      have hvalCore :
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m (Real.pi / 2) -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m (Real.pi / 2) =
          (-1 : ℝ) ^ j * (Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l + m) / 2) *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - m) / 2)) -
            Real.sqrt (2 / Real.pi) /
              Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2))) := by
        rw [hu, hv, hphase.2.1, hdiv]
        ring
      have hval : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m (Real.pi / 2) -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m (Real.pi / 2)| =
          |Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l + m) / 2) *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - m) / 2)) -
            Real.sqrt (2 / Real.pi) /
              Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2))| := by
        rw [hvalCore, abs_mul]
        simp
      have hebound := hEvenBound l m hml he' hmrho
      have hderivzero : |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Real.pi / 2) -
          deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) (Real.pi / 2)| /
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l = 0 := by
        rw [hdu, hdv, hphase.2.2]
        simp
      rw [hval, hderivzero]
      have hCeDiv : Ce / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l ≤
          max Ce Co / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by
        exact div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hkpos)
      linarith
    · have hnotEven : ¬ Even (l - m) := he
      have hlt : m < l := by
        by_contra hnot
        have : l ≤ m := Nat.not_lt.mp hnot
        have : l = m := Nat.le_antisymm this hml
        subst l
        apply he
        simp
      have hmle : m ≤ l - 1 := by omega
      have hodd : Odd (l - m) := Nat.not_even_iff_odd.mp hnotEven
      obtain ⟨j, hj0⟩ := hodd
      have hj : l - m = 2 * j + 1 := by omega
      have hjEven : Even (l - 1 - m) := by
        refine ⟨j, ?_⟩
        omega
      have hdiv : (l - 1 - m) / 2 = j := by omega
      have hphase := h3es_phase_odd l m j hml hj
      rw [if_neg hnotEven] at htarget
      rcases htarget with ⟨hu, hdu⟩
      obtain ⟨hv, hdv⟩ := hModel l m hm_lt_k
      have heqprev := hEq (l - 1) m hmle
      rw [if_pos hjEven] at heqprev
      rcases heqprev with ⟨hprev, _⟩
      have hoddBound' := hOddBound l m hlt hnotEven hmrho
      have hvalzero : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m (Real.pi / 2) -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m (Real.pi / 2)| = 0 := by
        rw [hu, hv, hphase.2.1]
        simp
      have hderivCore :
          deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Real.pi / 2) -
            deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) (Real.pi / 2) =
          -((-1 : ℝ) ^ j) * (Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
              ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
              Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) *
                SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 + m) / 2) *
                SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 - m) / 2)) -
            Real.sqrt (2 / Real.pi) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
              Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2))) := by
        rw [hdu, hdv, hphase.2.2, hprev, hdiv]
        ring
      have hderivEq : |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Real.pi / 2) -
          deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) (Real.pi / 2)| =
          |Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
              ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
              Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) *
                SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 + m) / 2) *
                SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 - m) / 2)) -
            Real.sqrt (2 / Real.pi) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
              Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2))| := by
        rw [hderivCore, abs_mul]
        simp
      have hboundscaled :
          |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Real.pi / 2) -
            deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) (Real.pi / 2)| /
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l ≤
            max Ce Co / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l := by
        rw [hderivEq]
        have hoddMax :
            |Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
                ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
                Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) *
                  SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 + m) / 2) *
                  SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 - m) / 2)) -
              Real.sqrt (2 / Real.pi) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
                Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2))| ≤
              max Ce Co := le_trans hoddBound' (le_max_right _ _)
        exact div_le_div_of_nonneg_right hoddMax (le_of_lt hkpos)
      rw [hvalzero]
      simpa using hboundscaled


end SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Assemble
