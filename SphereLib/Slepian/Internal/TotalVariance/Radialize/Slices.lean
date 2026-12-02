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
import SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs
import SphereLib.Slepian.Internal.TotalVariance.PowerIntegrable

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! The proof of `TotalVariance.Radialize.Slices`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Radialize.Slices

-- leaf RADZ_radz_slices of blueprint `TotalVariance.Radialize`

theorem t2Dot_uncurry_cont :
    Continuous (fun w : ℝ × ℝ × ℝ => t2Dot w.1 w.2.1 w.2.2) := by
  show Continuous fun w : ℝ × ℝ × ℝ =>
    w.1 * w.2.1 + Real.sqrt (1 - w.1 ^ 2) * Real.sqrt (1 - w.2.1 ^ 2) * Real.cos w.2.2
  fun_prop

theorem P_cont (p : Polynomial ℝ) (x : ℝ) :
    Continuous (fun y : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) := by
  have hunc : Continuous (Function.uncurry (fun (y φ : ℝ) => p.eval (t2Dot x y φ) ^ 2)) := by
    show Continuous (fun w : ℝ × ℝ => p.eval (t2Dot x w.1 w.2) ^ 2)
    have h2 : Continuous (fun w : ℝ × ℝ => t2Dot x w.1 w.2) :=
      t2Dot_uncurry_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    exact ((Polynomial.continuous p).comp h2).pow 2
  have hIcc : Continuous (fun y : ℝ => ∫ φ in Set.Icc 0 (2 * Real.pi),
      p.eval (t2Dot x y φ) ^ 2) :=
    continuous_parametric_integral_of_continuous hunc isCompact_Icc
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have heq : (fun y : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2)
      = fun y : ℝ => ∫ φ in Set.Icc 0 (2 * Real.pi), p.eval (t2Dot x y φ) ^ 2 := by
    funext y
    rw [intervalIntegral.integral_of_le h2pi]
    exact (MeasureTheory.integral_Icc_eq_integral_Ioc'
      (MeasureTheory.measure_singleton (0:ℝ))).symm
  rw [heq]
  exact hIcc

theorem pBound (p : Polynomial ℝ) : ∃ B : ℝ, ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ B := by
  obtain ⟨x₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (show (-1 : ℝ) ≤ 1 by norm_num))
    (continuous_abs.comp (Polynomial.continuous p)).continuousOn
  refine ⟨|p.eval x₀|, fun u hu => ?_⟩
  exact isMaxOn_iff.mp hmax u hu

theorem cutBound (c u : ℝ) : |t2Cut c u| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(SphereLib.Slepian.Internal.TotalVariance.PowerIntegrable.t2Cut_bounds c u).1],
    (SphereLib.Slepian.Internal.TotalVariance.PowerIntegrable.t2Cut_bounds c u).2⟩

theorem g_mem (p : Polynomial ℝ) (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0) = p.eval u ^ 2 := by
  simp [hu]

theorem g_meas (p : Polynomial ℝ) :
    Measurable (fun u : ℝ => if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0) :=
  Measurable.ite measurableSet_Icc ((Polynomial.continuous p).pow 2).measurable measurable_const

theorem g_bounded (p : Polynomial ℝ) : ∃ M : ℝ, ∀ u : ℝ,
    |(if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0)| ≤ M := by
  obtain ⟨B, hB⟩ := pBound p
  refine ⟨max (B ^ 2) 1, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
  · rw [g_mem p u hu]
    have h1 : |p.eval u| ≤ B := hB u hu
    have h2 : |p.eval u| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : |p.eval u ^ 2| = |p.eval u| ^ 2 := abs_pow (p.eval u) 2
    rw [h3]
    exact le_trans h2 (le_max_left _ _)
  · have h : (if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0) = 0 := by simp [hu]
    rw [h]
    exact le_trans (by norm_num : |(0:ℝ)| ≤ 1) (le_max_right _ _)

theorem main (hswap : radzSliceSwap) (hdotb : radzDotBound) (hcut : radzCutRestrict) :
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (∫ x in c..1, ∫ y in (-1 : ℝ)..c, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        p.eval (t2Dot x y φ) ^ 2) =
        ∫ x in c..1, ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c (t2Dot x u φ) * p.eval u ^ 2 := by
  intro c p hc
  have hc1 : c ≤ 1 := hc.2
  have key : ∀ x ∈ Set.Ioo c 1,
      (∫ y in (-1 : ℝ)..c, ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c (t2Dot x u φ) * p.eval u ^ 2 := by
    intro x hx
    have hxoo : x ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_lt hc.1 hx.1, hx.2⟩
    have hxcc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hxoo
    -- the truncated polynomial square
    have hgmem : ∀ u : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 →
        (if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0) = p.eval u ^ 2 :=
      fun u hu => g_mem p u hu
    -- bridge: t2Dot lands in [-1, 1]
    have hbridge : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
        (if t2Dot x y φ ∈ Set.Icc (-1 : ℝ) 1 then p.eval (t2Dot x y φ) ^ 2 else 0)
          = p.eval (t2Dot x y φ) ^ 2 := by
      intro y hy φ
      apply hgmem
      have hd := hdotb x y φ hxcc hy
      exact Set.mem_Icc.mpr (abs_le.mp hd)
    have hf : Measurable (t2Cut c) := by
      change Measurable (fun y : ℝ => if y ∈ Set.Iio c then (1:ℝ) else 0)
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    have hg : Measurable (fun u : ℝ => if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0) :=
      g_meas p
    have hbM : ∃ M : ℝ, ∀ u : ℝ,
        |t2Cut c u| ≤ M ∧
          |(if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0)| ≤ M := by
      obtain ⟨M, hM⟩ := g_bounded p
      exact ⟨max M 1, fun u => ⟨le_trans (cutBound c u) (le_max_right _ _),
        le_trans (hM u) (le_max_left _ _)⟩⟩
    -- the slice swap at x
    have hswapx : (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        t2Cut c y * (if t2Dot x y φ ∈ Set.Icc (-1 : ℝ) 1 then
          p.eval (t2Dot x y φ) ^ 2 else 0)) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c (t2Dot x u φ) *
            (if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0) :=
      hswap x (t2Cut c) (fun u => if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0)
        hxoo hf hg hbM
    -- step 1: replace the truncated square by p^2 in the left side of the swap
    have step1 : (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        t2Cut c y * (if t2Dot x y φ ∈ Set.Icc (-1 : ℝ) 1 then
          p.eval (t2Dot x y φ) ^ 2 else 0)) =
        ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c y * p.eval (t2Dot x y φ) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hyI : y ∈ Set.Icc (-1 : ℝ) 1 := by
        have hU : Set.uIcc (-1:ℝ) 1 = Set.Icc (-1:ℝ) 1 :=
          Set.uIcc_of_le (by norm_num)
        rw [← hU]
        exact hy
      apply intervalIntegral.integral_congr
      intro φ hφ
      show t2Cut c y * (if t2Dot x y φ ∈ Set.Icc (-1 : ℝ) 1 then
          p.eval (t2Dot x y φ) ^ 2 else 0) = t2Cut c y * p.eval (t2Dot x y φ) ^ 2
      rw [hbridge y hyI φ]
    -- step 2: pull the y-only factor out of the phi integral
    have step2 : (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        t2Cut c y * p.eval (t2Dot x y φ) ^ 2) =
        ∫ y in (-1 : ℝ)..1,
          t2Cut c y * (∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro y hy
      exact intervalIntegral.integral_const_mul (t2Cut c y)
        (fun φ => p.eval (t2Dot x y φ) ^ 2)
    -- step 3: the cut restriction
    have hPi : IntervalIntegrable
        (fun y : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2)
        MeasureTheory.volume (-1) 1 :=
      (P_cont p x).intervalIntegrable (-1) 1
    have step3 : (∫ y in (-1 : ℝ)..c, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        p.eval (t2Dot x y φ) ^ 2) =
        ∫ y in (-1 : ℝ)..1,
          t2Cut c y * (∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) :=
      hcut c (fun y : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) hc hPi
    -- step 4: replace the truncated square by p^2 in the right side of the swap
    have step4 : (∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        t2Cut c (t2Dot x u φ) * (if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0)) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c (t2Dot x u φ) * p.eval u ^ 2 := by
      apply intervalIntegral.integral_congr
      intro u hu
      have huI : u ∈ Set.Icc (-1 : ℝ) 1 := by
        have hU : Set.uIcc (-1:ℝ) 1 = Set.Icc (-1:ℝ) 1 :=
          Set.uIcc_of_le (by norm_num)
        rw [← hU]
        exact hu
      show (∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c (t2Dot x u φ) * (if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0)) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), t2Cut c (t2Dot x u φ) * p.eval u ^ 2
      rw [hgmem u huI]
    calc (∫ y in (-1 : ℝ)..c, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        p.eval (t2Dot x y φ) ^ 2)
        = ∫ y in (-1 : ℝ)..1,
            t2Cut c y * (∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) := step3
      _ = ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            t2Cut c y * p.eval (t2Dot x y φ) ^ 2 := step2.symm
      _ = ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            t2Cut c y * (if t2Dot x y φ ∈ Set.Icc (-1 : ℝ) 1 then
              p.eval (t2Dot x y φ) ^ 2 else 0) := step1.symm
      _ = ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            t2Cut c (t2Dot x u φ) *
              (if u ∈ Set.Icc (-1 : ℝ) 1 then p.eval u ^ 2 else 0) := hswapx
      _ = ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            t2Cut c (t2Dot x u φ) * p.eval u ^ 2 := step4
  apply intervalIntegral.integral_congr_uIoo
  intro x hx
  have hxc : x ∈ Set.Ioo c 1 := by
    have hU : Set.uIoo c 1 = Set.Ioo c 1 := Set.uIoo_of_le hc1
    rw [← hU]
    exact hx
  exact key x hxc


end SphereLib.Slepian.Internal.TotalVariance.Radialize.Slices
