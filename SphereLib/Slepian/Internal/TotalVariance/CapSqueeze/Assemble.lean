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
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs
import SphereLib.Slepian.Internal.TotalVariance.PowerIntegrable

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! The proof of `TotalVariance.CapSqueeze.Assemble`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Assemble

theorem main
    (hLinear : SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csLinear)
    (hFar : SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csFar)
    (hSqueeze : SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csSqueeze)
    (hCutIntegrable : SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csCutIntegrable) :
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)) -
          max 0 (-SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 := by
  intro c hc
  rcases hLinear c hc with ⟨a₀, ha₀, K, hK, happrox⟩
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c < 1 := hc.2
  have hden : 0 < 2 * (1 + K) := by linarith
  have hδ : 0 < (1 - c) / (2 * (1 + K)) := div_pos (by linarith) hden
  let a : ℝ := min a₀ ((1 - c) / (2 * (1 + K)))
  have ha_pos : 0 < a := by
    dsimp [a]
    exact lt_min ha₀.1 hδ
  have ha_le₀ : a ≤ a₀ := min_le_left _ _
  have ha_leδ : a ≤ (1 - c) / (2 * (1 + K)) := min_le_right _ _
  have ha_one : a ≤ 1 := by
    calc a ≤ a₀ := ha_le₀
      _ ≤ (1 : ℝ) / 2 := ha₀.2
      _ ≤ 1 := by norm_num
  refine ⟨a, ⟨ha_pos, ha_one⟩, K, hK, ?_⟩
  intro r hr φ
  have hrpos : 0 < r := hr.1
  have hra : r ≤ a := hr.2
  have hra₀ : r ≤ a₀ := le_trans hra ha_le₀
  have hrδ : r ≤ (1 - c) / (2 * (1 + K)) := le_trans hra ha_leδ
  have hrhalf : r ≤ 1 / 2 := le_trans hra₀ ha₀.2
  have hrle1 : r ≤ 1 := le_trans hrhalf (by norm_num)
  have hprod : r * (1 + K) ≤ (1 - c) / 2 := by
    calc r * (1 + K) ≤ ((1 - c) / (2 * (1 + K))) * (1 + K) :=
          mul_le_mul_of_nonneg_right hrδ (by linarith)
      _ = (1 - c) / 2 := by field_simp
  have hrad : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hrho0 : 0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c := by
    simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho]
  have hrho_sq : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c ^ 2 = 1 - c ^ 2 := by
    simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho, Real.sq_sqrt hrad]
  have hrho1 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c ≤ 1 := by nlinarith
  let s : ℝ := -SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c * r * Real.cos φ
  have hcos : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have hsabs : |s| ≤ r := by
    dsimp [s]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hrho0, abs_of_pos hrpos]
    have hρr : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c * r ≤ r := by
      nlinarith [mul_le_mul_of_nonneg_right hrho1 hrpos.le]
    have hcos_nonneg : 0 ≤ |Real.cos φ| := abs_nonneg _
    have hmul : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c * r * |Real.cos φ| ≤
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c * r := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (mul_nonneg hrho0 hrpos.le)
    nlinarith
  have hsle : s ≤ r := le_trans (le_abs_self s) hsabs
  have hKr2nonneg : 0 ≤ K * r ^ 2 := mul_nonneg hK.le (sq_nonneg r)
  have hKr2le : K * r ^ 2 ≤ K * r := by
    apply mul_le_mul_of_nonneg_left
    · nlinarith [mul_nonneg hrpos.le (sub_nonneg.mpr hrle1)]
    · exact hK.le
  let A : ℝ := max 0 (s - K * r ^ 2)
  let B : ℝ := max 0 s + K * r ^ 2
  have hA0 : 0 ≤ A := by dsimp [A]; exact le_max_left _ _
  have hB0 : 0 ≤ B := by dsimp [B]; linarith [le_max_left (0 : ℝ) s]
  have hA_le_r : A ≤ r := by
    dsimp [A]
    exact max_le hrpos.le (by linarith [hsle, hKr2nonneg])
  have hB_le : B ≤ (1 + K) * r := by
    dsimp [B]
    have hmaxs : max 0 s ≤ r := max_le hrpos.le hsle
    nlinarith [hmaxs, hKr2le]
  have hcB : c + B ≤ 1 := by
    nlinarith [hB_le, hprod]
  have hrle_a0 : r ≤ a₀ := hra₀
  have hrrange : r ∈ Set.Ioc (0 : ℝ) a₀ := ⟨hrpos, hrle_a0⟩
  let f : ℝ → ℝ := fun x => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
    (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)
  have hfint : IntervalIntegrable f MeasureTheory.volume c 1 := by
    simpa [f] using hCutIntegrable c (Real.cos r) φ c 1
  have hfbounds : ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    simpa [f] using SphereLib.Slepian.Internal.TotalVariance.PowerIntegrable.t2Cut_bounds c
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)
  have hone : ∀ x ∈ Set.Ico c (c + A), f x = 1 := by
    intro x hx
    have hxlow : c ≤ x := hx.1
    have hxhigh : x < c + A := hx.2
    have hxdelta : x - c < A := by linarith
    have hxApos : 0 < A := by linarith
    have hsubpos : 0 < s - K * r ^ 2 := by
      by_contra h
      have hle : s - K * r ^ 2 ≤ 0 := le_of_not_gt h
      change 0 < max 0 (s - K * r ^ 2) at hxApos
      rw [max_eq_left hle] at hxApos
      norm_num at hxApos
    have hxdelta' : x - c < s - K * r ^ 2 := by
      dsimp [A] at hxdelta
      rw [max_eq_right (le_of_lt hsubpos)] at hxdelta
      exact hxdelta
    have hxupper : x ≤ c + 2 * r := by nlinarith [hA_le_r]
    have hxinterval : x ∈ Set.Icc c (c + 2 * r) := ⟨hxlow, hxupper⟩
    have he := happrox r hrrange φ x hxinterval
    have herr : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ - c -
        ((x - c) + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c * r * Real.cos φ) ≤ K * r ^ 2 :=
      (abs_le.mp he).2
    have hdot : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ < c := by
      dsimp [s] at hxdelta'
      nlinarith [herr]
    simp [f, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut, hdot]
  have hzero : ∀ x ∈ Set.Ioc (c + B) 1, f x = 0 := by
    intro x hx
    have hxgt : c + B < x := hx.1
    have hxle : x ≤ 1 := hx.2
    have hxc : c < x := by
      have : c ≤ c + B := by linarith [hB0]
      linarith
    by_cases hnear : x ≤ c + 2 * r
    · have hxinterval : x ∈ Set.Icc c (c + 2 * r) := ⟨le_of_lt hxc, hnear⟩
      have he := happrox r hrrange φ x hxinterval
      have herr : -(K * r ^ 2) ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x
          (Real.cos r) φ - c -
            ((x - c) + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c * r * Real.cos φ) :=
        (abs_le.mp he).1
      have hmax : max 0 s + K * r ^ 2 < x - c := by
        dsimp [B] at hxgt
        linarith
      have hsmax : s ≤ max 0 s := le_max_right (0 : ℝ) s
      have hxc_s : s + K * r ^ 2 < x - c := by
        calc
          s + K * r ^ 2 ≤ max 0 s + K * r ^ 2 := add_le_add hsmax le_rfl
          _ < x - c := hmax
      have hrel : (x - c) + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho c * r * Real.cos φ =
          (x - c) - s := by dsimp [s]; ring
      have hdotlower : (x - c) - s - K * r ^ 2 ≤
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ - c := by
        rw [← hrel]
        linarith [herr]
      have hdot : c ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ := by
        linarith [hxc_s, hdotlower]
      simp [f, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut, not_lt.mpr hdot]
    · have hfarx : x ∈ Set.Icc (c + 2 * r) 1 := ⟨le_of_not_ge hnear, hxle⟩
      have hdot := hFar c hc r ⟨hrpos, hrhalf⟩ φ x hfarx
      simp [f, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut, not_lt.mpr hdot]
  have hAI : A ≤ (∫ x in c..1, f x) ∧ (∫ x in c..1, f x) ≤ B :=
    hSqueeze f c 1 A B hfint hfbounds hA0 (by
      dsimp [A, B]
      have hk : 0 ≤ K * r ^ 2 := hKr2nonneg
      have hsupper : s - K * r ^ 2 ≤ max 0 s + K * r ^ 2 := by
        calc
          s - K * r ^ 2 ≤ s := by linarith [hKr2nonneg]
          _ ≤ max 0 s := le_max_right (0 : ℝ) s
          _ ≤ max 0 s + K * r ^ 2 := le_add_of_nonneg_right hKr2nonneg
      exact max_le (by linarith [le_max_left (0 : ℝ) s]) hsupper) hcB hone hzero
  have hmaxlo : max 0 s - K * r ^ 2 ≤ A := by
    by_cases hs : s ≤ 0
    · rw [max_eq_left hs]
      dsimp [A]
      linarith [le_max_left (0 : ℝ) (s - K * r ^ 2)]
    · have hs' : 0 ≤ s := le_of_not_ge hs
      rw [max_eq_right hs']
      dsimp [A]
      exact le_trans (by linarith) (le_max_right (0 : ℝ) (s - K * r ^ 2))
  have hIlo : max 0 s - K * r ^ 2 ≤ ∫ x in c..1, f x := le_trans hmaxlo hAI.1
  have hIhi : (∫ x in c..1, f x) - max 0 s ≤ K * r ^ 2 := by linarith [hAI.2]
  have hIlo' : -(K * r ^ 2) ≤ (∫ x in c..1, f x) - max 0 s := by linarith
  have hfinal : |(∫ x in c..1, f x) - max 0 s| ≤ K * r ^ 2 := abs_le.mpr ⟨hIlo', hIhi⟩
  simpa [f, s] using hfinal


end SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Assemble
