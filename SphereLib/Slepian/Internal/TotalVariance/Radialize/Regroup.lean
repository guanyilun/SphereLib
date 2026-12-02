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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! The proof of `TotalVariance.Radialize.Regroup`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Radialize.Regroup

theorem cut_bounds (c y : ℝ) :
    0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y ∧
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y ≤ 1 := by
  show 0 ≤ (if y < c then (1 : ℝ) else 0) ∧ (if y < c then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

theorem cut_measurable (c : ℝ) :
    Measurable (fun y : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y) := by
  show Measurable (fun y : ℝ => if y < c then (1 : ℝ) else 0)
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

theorem poly_abs_bound (p : Polynomial ℝ) :
    ∃ B : ℝ, ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ B := by
  have hcont : Continuous (fun u : ℝ => |p.eval u|) := by fun_prop
  have hcontOn : ContinuousOn (fun u : ℝ => |p.eval u|) (Set.Icc (-1 : ℝ) 1) :=
    hcont.continuousOn
  obtain ⟨x0, hx0, hmax⟩ := IsCompact.exists_isMaxOn isCompact_Icc
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcontOn
  exact ⟨|p.eval x0|, fun u hu => hmax hu⟩

theorem joint_measurable (c : ℝ) (p : Polynomial ℝ) :
    Measurable (Function.uncurry
      (fun (z : ℝ × ℝ) (φ : ℝ) =>
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot z.1 z.2 φ) * p.eval z.2 ^ 2)) := by
  have hcut : Measurable (fun y : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c y) :=
    cut_measurable c
  have hdot : Continuous (fun w : (ℝ × ℝ) × ℝ =>
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot w.1.1 w.1.2 w.2) := by
    fun_prop [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot,
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho]
  have h1 : Measurable (fun w : (ℝ × ℝ) × ℝ =>
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot w.1.1 w.1.2 w.2)) :=
    hcut.comp hdot.measurable
  have hpev : Measurable (fun w : (ℝ × ℝ) × ℝ => p.eval w.1.2) := by fun_prop
  have h2 : Measurable (fun w : (ℝ × ℝ) × ℝ => p.eval w.1.2 ^ 2) :=
    hpev.pow_const (2 : ℕ)
  exact h1.mul h2

theorem inner_bound (c : ℝ) (p : Polynomial ℝ) (B : ℝ)
    (hB : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ B)
    (x u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2| ≤
      2 * Real.pi * B ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB u hu)
  have hpow : p.eval u ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hB0]; exact hB u hu)
  have hpt : ∀ φ : ℝ,
      |SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2| ≤ B ^ 2 := by
    intro φ
    obtain ⟨hc0, hc1⟩ := cut_bounds c (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ)
    have h1 : |SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg (sq_nonneg (p.eval u))]
    have h2 : |SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ)| * p.eval u ^ 2 ≤ 1 * B ^ 2 :=
      mul_le_mul h1 hpow (sq_nonneg _) zero_le_one
    linarith
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun φ : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2)
    (a := 0) (b := 2 * Real.pi) (C := B ^ 2) (fun φ _ => by rw [Real.norm_eq_abs]; exact hpt φ)
  simp only [Real.norm_eq_abs] at hle
  have h2 : |(2 : ℝ) * Real.pi - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [h2] at hle
  have h3 : B ^ 2 * (2 * Real.pi) = 2 * Real.pi * B ^ 2 := by ring
  linarith

theorem regroup_pointwise (c : ℝ) (p : Polynomial ℝ) :
    ∀ r : ℝ,
      (∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ) *
            p.eval (Real.cos r) ^ 2) * Real.sin r =
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r * Real.sin r *
          p.eval (Real.cos r) ^ 2 := by
  intro r
  have hmul : ∀ x : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ) * p.eval (Real.cos r) ^ 2) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)) * p.eval (Real.cos r) ^ 2 :=
    fun x => intervalIntegral.integral_mul_const _ _
  have hf : (fun x : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ) * p.eval (Real.cos r) ^ 2) =
      (fun x : ℝ => (∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)) * p.eval (Real.cos r) ^ 2) :=
    funext hmul
  have hA : (∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ) * p.eval (Real.cos r) ^ 2) =
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r * p.eval (Real.cos r) ^ 2 := by
    rw [hf, intervalIntegral.integral_mul_const]
    rfl
  calc (∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ) * p.eval (Real.cos r) ^ 2) *
        Real.sin r
      = SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r * p.eval (Real.cos r) ^ 2 * Real.sin r := by
        rw [hA]
    _ = SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r * Real.sin r * p.eval (Real.cos r) ^ 2 := by
        ring

theorem main :
    SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs.radzParamMeasurable →
      SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs.radzBoxSwap →
      SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs.radzCosSubst →
      ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
        (∫ x in c..1, ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
              (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2) =
          ∫ r in (0 : ℝ)..Real.pi,
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r * Real.sin r * p.eval (Real.cos r) ^ 2 := by
  intro hPM hBS hCS c p hc
  obtain ⟨B, hB⟩ := poly_abs_bound p
  have hJ : Measurable (Function.uncurry
      (fun (x u : ℝ) => ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2)) :=
    hPM (ℝ × ℝ) (fun (z : ℝ × ℝ) (φ : ℝ) =>
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot z.1 z.2 φ) * p.eval z.2 ^ 2)
      0 (2 * Real.pi) (joint_measurable c p)
  have hswap : (∫ x in c..1, ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2) =
      (∫ u in (-1 : ℝ)..1, ∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2) :=
    hBS (fun (x u : ℝ) => ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2)
      c 1 (-1) 1 (2 * Real.pi * B ^ 2) hc.2 (by norm_num) hJ
      (fun x _ u hu => inner_bound c p B hB x u hu)
  have hKmeas : Measurable (fun u : ℝ => ∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2) := by
    have hprem : Measurable (Function.uncurry
        (fun (u x : ℝ) => ∫ φ in (0 : ℝ)..(2 * Real.pi),
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2)) := by
      have e : (Function.uncurry
            (fun (u x : ℝ) => ∫ φ in (0 : ℝ)..(2 * Real.pi),
              SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
                (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2)) =
          (Function.uncurry
            (fun (x u : ℝ) => ∫ φ in (0 : ℝ)..(2 * Real.pi),
              SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
                (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2)) ∘ Prod.swap := by
        funext w
        rfl
      rw [e]
      exact hJ.comp continuous_swap.measurable
    exact hPM ℝ (fun (u x : ℝ) => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2) c 1 hprem
  have hKbound : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2| ≤
        4 * Real.pi * B ^ 2 := by
    intro u hu
    have hinner : ∀ x ∈ Set.uIoc c 1,
        ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
              (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2‖ ≤
          2 * Real.pi * B ^ 2 := by
      intro x hx
      have hxx : |∫ φ in (0 : ℝ)..(2 * Real.pi),
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2| ≤
          2 * Real.pi * B ^ 2 := inner_bound c p B hB x u hu
      rwa [Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hinner
    simp only [Real.norm_eq_abs] at hle
    have habs : |1 - c| ≤ 2 := abs_le.mpr ⟨by linarith [hc.1, hc.2], by linarith [hc.1, hc.2]⟩
    have hpos : 0 ≤ 2 * Real.pi * B ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left habs hpos
    have h2 : (2 * Real.pi * B ^ 2) * 2 = 4 * Real.pi * B ^ 2 := by ring
    linarith
  have hcos : (∫ u in (-1 : ℝ)..1, ∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2) =
      (∫ r in (0 : ℝ)..Real.pi,
        (∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ) * p.eval (Real.cos r) ^ 2) *
        Real.sin r) :=
    hCS (fun u : ℝ => ∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x u φ) * p.eval u ^ 2)
      (4 * Real.pi * B ^ 2) hKmeas hKbound
  rw [hswap, hcos]
  exact intervalIntegral.integral_congr (fun r _ => regroup_pointwise c p r)


end SphereLib.Slepian.Internal.TotalVariance.Radialize.Regroup
