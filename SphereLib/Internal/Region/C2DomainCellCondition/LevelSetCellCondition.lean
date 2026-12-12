import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.RegionMeasurability
import SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeRegionMoment
import SphereLib.Internal.Region.C2DomainCellCondition.ShortAndLongBoundarySplit
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometry
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.Region.SeparatedUnionCellCondition
import SphereLib.Internal.Region.C2DomainCrossingBound
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs

/-! node C2CELLS2_whole assembled -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.LevelSetCellCondition

theorem long_pairs : ∀ (Ω : Set (ℝ × ℝ)) (P δ : ℝ), MeasurableSet Ω → 0 ≤ P → 0 < δ → δ ≤ 1 →
  SphereLib.Slepian.crossingBound Ω P →
  ∀ (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ),
    (∀ i, MeasurableSet (cell i)) → (∀ i, MeasurableSet (exc i)) →
    Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (1 : ℝ) 0) *
          (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨
              (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
      8 * P / δ * ∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
  classical
  intro Ω P δ hΩ hP hδ0 hδ1 hcb m e cell exc g hcm hem hg hg0 hgB
  obtain ⟨B, hB⟩ := hgB
  have hB0 : 0 ≤ B := le_trans (hg0 0) (hB 0)
  have habs : ∀ u, |g u| ≤ B := by
    intro u
    rw [abs_of_nonneg (hg0 u)]
    exact hB u
  have abs_le_one_mul : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := by
    intro x y hx hy
    rw [abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg y]
  have abs_le_one_mul3 : ∀ {x y z : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |x * y * z| ≤ 1 := by
    intro x y z hx hy hz
    exact abs_le_one_mul (abs_le_one_mul hx hy) hz
  have abs_le_one_mul4 : ∀ {x y z w : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |w| ≤ 1 → |x * y * z * w| ≤ 1 := by
    intro x y z w hx hy hz hw
    exact abs_le_one_mul (abs_le_one_mul3 hx hy hz) hw
  -- truncated test function
  have gcut_def : ∀ u, (if δ / 2 ≤ u then (1 : ℝ) else 0) * g u
      = (if δ / 2 ≤ u then (1 : ℝ) else 0) * g u := fun u => rfl
  have gcut_meas : Measurable (fun u => (if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) := by
    refine Measurable.mul ?_ hg
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  have gcut_nonneg : ∀ u, 0 ≤ (if δ / 2 ≤ u then (1 : ℝ) else 0) * g u := by
    intro u
    by_cases h : δ / 2 ≤ u <;> simp [h, hg0]
  have gcut_bound : ∀ u, (if δ / 2 ≤ u then (1 : ℝ) else 0) * g u ≤ B := by
    intro u
    by_cases h : δ / 2 ≤ u <;> simp [h, hB, hB0]
  have gcut_abs : ∀ u, |(if δ / 2 ≤ u then (1 : ℝ) else 0) * g u| ≤ B := by
    intro u
    rw [abs_of_nonneg (gcut_nonneg u)]
    exact gcut_bound u
  -- radial comparison on [0, π]
  have hrad : ∀ u ∈ Set.Icc (0 : ℝ) Real.pi,
      ((if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) * u * Real.sin u ≤
        (2 / δ) * (g u * u ^ 2 * Real.sin u) := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hupi : u ≤ Real.pi := hu.2
    have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_mem_Icc ⟨hu0, hupi⟩
    have hg' : 0 ≤ g u := hg0 u
    by_cases h : δ / 2 ≤ u
    · have hgr : 0 ≤ g u * Real.sin u := mul_nonneg hg' hsin
      have key : u ≤ u ^ 2 * (2 / δ) := by
        have h1 : (1:ℝ) ≤ 2 * u / δ := (le_div_iff₀ hδ0).mpr (by linarith)
        have h2 : u ^ 2 * (2 / δ) = u * (2 * u / δ) := by ring
        rw [h2]
        have := mul_le_mul_of_nonneg_left h1 hu0
        simpa using this
      simp only [if_pos h, one_mul]
      calc g u * u * Real.sin u = u * (g u * Real.sin u) := by ring
        _ ≤ (u ^ 2 * (2 / δ)) * (g u * Real.sin u) := mul_le_mul_of_nonneg_right key hgr
        _ = (2 / δ) * (g u * u ^ 2 * Real.sin u) := by ring
    · simp only [if_neg h, zero_mul]
      positivity
  -- measurability of the mask factor
  have mask_meas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
          (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1)) := by
    have s1 : MeasurableSet {w : (ℝ × ℝ) × (ℝ × ℝ) |
        (∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i)} := by
      have h1 : {w : (ℝ × ℝ) × (ℝ × ℝ) |
          (∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i)}
          = ⋃ i, ((cell i) ×ˢ (cell i)) := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod]
      rw [h1]
      exact MeasurableSet.iUnion fun i => (hcm i).prod (hcm i)
    have s2 : MeasurableSet {w : (ℝ × ℝ) × (ℝ × ℝ) |
        (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)} := by
      have h1 : {w : (ℝ × ℝ) × (ℝ × ℝ) |
          (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)}
          = ⋃ i, ((exc i) ×ˢ (exc i)) := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod]
      rw [h1]
      exact MeasurableSet.iUnion fun i => (hem i).prod (hem i)
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {w : (ℝ × ℝ) × (ℝ × ℝ) |
        ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
          (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i))}
        = {w : (ℝ × ℝ) × (ℝ × ℝ) | (∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i)} ∪
          {w : (ℝ × ℝ) × (ℝ × ℝ) | (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_union]
    rw [this]
    exact s1.union s2
  have base_meas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2))) := by fun_prop
  have cut_meas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0)) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const
      SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  have gdist_meas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) :=
    hg.comp SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  have sin1_meas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1) := by fun_prop
  have sin2_meas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1) := by fun_prop
  -- pointwise nonnegativity of the base integrand
  have hcore : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      w.1.1 ∈ Set.Icc (0 : ℝ) Real.pi → w.2.1 ∈ Set.Icc (0 : ℝ) Real.pi →
      (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0)) *
        (g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) ≥ 0 := by
    intro w h1 h2
    have hs1 : 0 ≤ Real.sin w.1.1 := Real.sin_nonneg_of_mem_Icc h1
    have hs2 : 0 ≤ Real.sin w.2.1 := Real.sin_nonneg_of_mem_Icc h2
    have hY : 0 ≤ Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) := by
      by_cases h : (w.1.1, w.1.2) ∈ Ω <;> by_cases h' : (w.2.1, w.2.2) ∈ Ω <;>
        simp [Set.indicator, h, h']
    have hZ : 0 ≤ (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1:ℝ) else 0) := by
      by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 <;> simp [h]
    have hg' := hg0 (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)
    positivity
  -- the integrands (explicit lambdas, statement order: base * cutoff * mask * g * sin * sin)
  have mFm : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
            (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) :=
    ((((base_meas.mul cut_meas).mul mask_meas).mul gdist_meas).mul sin1_meas).mul sin2_meas
  have mFu : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) :=
    (((base_meas.mul cut_meas).mul gdist_meas).mul sin1_meas).mul sin2_meas
  have bFm : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      |Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
            (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1| ≤ B := by
    intro w
    have i0 : |(@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
        (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1)| ≤ 1 := by
      by_cases h : (∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
          (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i) <;> simp [h]
    have i1 : |Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2)| ≤ 1 := by
      by_cases h : (w.1.1, w.1.2) ∈ Ω <;> simp [Set.indicator, h]
    have i2 : |1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)| ≤ 1 := by
      by_cases h : (w.2.1, w.2.2) ∈ Ω <;> simp [Set.indicator, h]
    have i3 : |(if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1:ℝ) else 0)| ≤ 1 := by
      by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 <;> simp [h]
    have i4 : |g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)| ≤ B := habs _
    have i5 : |Real.sin w.1.1| ≤ 1 := Real.abs_sin_le_one _
    have i6 : |Real.sin w.2.1| ≤ 1 := Real.abs_sin_le_one _
    have t1 : |Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1:ℝ) else 0) *
        (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
            (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1)| ≤ 1 :=
      abs_le_one_mul4 i1 i2 i3 i0
    have t2 : |(Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1:ℝ) else 0) *
        (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
            (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1)) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)| ≤ B := by
      rw [abs_mul]
      have := mul_le_mul t1 i4 (by positivity) (by norm_num)
      simpa using this
    have t3 : |Real.sin w.1.1 * Real.sin w.2.1| ≤ 1 := abs_le_one_mul i5 i6
    have hgoal : (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
            (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1)
        = ((Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
            (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1)) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) *
        (Real.sin w.1.1 * Real.sin w.2.1) := by ring
    rw [hgoal, abs_mul]
    have := mul_le_mul t2 t3 (by positivity) hB0
    simpa using this
  have bFu : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      |Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1| ≤ B := by
    intro w
    have i1 : |Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2)| ≤ 1 := by
      by_cases h : (w.1.1, w.1.2) ∈ Ω <;> simp [Set.indicator, h]
    have i2 : |1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)| ≤ 1 := by
      by_cases h : (w.2.1, w.2.2) ∈ Ω <;> simp [Set.indicator, h]
    have i3 : |(if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1:ℝ) else 0)| ≤ 1 := by
      by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 <;> simp [h]
    have i4 : |g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)| ≤ B := habs _
    have i5 : |Real.sin w.1.1| ≤ 1 := Real.abs_sin_le_one _
    have i6 : |Real.sin w.2.1| ≤ 1 := Real.abs_sin_le_one _
    have t1 : |Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1:ℝ) else 0)| ≤ 1 :=
      abs_le_one_mul3 i1 i2 i3
    have t2 : |(Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1:ℝ) else 0)) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)| ≤ B := by
      rw [abs_mul]
      have := mul_le_mul t1 i4 (by positivity) (by norm_num)
      simpa using this
    have t3 : |Real.sin w.1.1 * Real.sin w.2.1| ≤ 1 := abs_le_one_mul i5 i6
    have hgoal : (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1)
        = ((Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0)) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) *
        (Real.sin w.1.1 * Real.sin w.2.1) := by ring
    rw [hgoal, abs_mul]
    have := mul_le_mul t2 t3 (by positivity) hB0
    simpa using this
  -- pointwise comparison masked <= unmasked
  have hcmp : ∀ w : (ℝ × ℝ) × (ℝ × ℝ), w.1.1 ∈ Set.Icc (0 : ℝ) Real.pi →
      w.2.1 ∈ Set.Icc (0 : ℝ) Real.pi →
      (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
            (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) ≤
      (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) + 0 + 0 := by
    intro w h1 h2
    simp only [add_zero]
    have hcorew := hcore w h1 h2
    by_cases hm : (∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
        (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)
    · have hFm : (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
          (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
          (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
          (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
              (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) = 0 := by
        simp only [if_pos hm, mul_zero, zero_mul]
      have hFu : 0 ≤ (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
          (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
          (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) := by
        have : (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
            (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
            (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1)
            = (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
            (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
            (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0)) *
            (g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) := by ring
        rw [this]
        exact hcorew
      rw [hFm]
      exact hFu
    · have hFm : (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
          (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
          (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
          (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
              (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1)
          = (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
          (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
          (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) := by
        simp only [if_neg hm, mul_one]
      rw [hFm]
  have hle : SphereLib.Internal.Region.SeparatedUnionCellCondition.ucI4
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
            (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
            (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
            (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
                (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) ≤
      SphereLib.Internal.Region.SeparatedUnionCellCondition.ucI4
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
            (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
            (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) := by
    have h := SphereLib.Internal.Region.SeparatedUnionCellCondition.uc_i4_le mFm mFu
      measurable_const measurable_const bFm bFu
      (fun _ => by simpa using hB0) (fun _ => by simpa using hB0) hcmp
    have z1 : SphereLib.Internal.Region.SeparatedUnionCellCondition.ucI4 (fun _ => (0:ℝ)) = 0 := by
      simp [SphereLib.Internal.Region.SeparatedUnionCellCondition.ucI4]
    simpa [z1, add_zero] using h
  -- ========== assembly: long-range bound with the δ/2 distance cutoff ==========
  -- integrability helpers (measurable and bounded on [0, π])
  have meas_f1 : Measurable (fun u : ℝ => ((if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) * u * Real.sin u) := by
    refine Measurable.mul ?_ Real.continuous_sin.measurable
    exact Measurable.mul gcut_meas measurable_id
  have meas_f2 : Measurable (fun u : ℝ => g u * u ^ 2 * Real.sin u) := by
    refine Measurable.mul ?_ Real.continuous_sin.measurable
    exact Measurable.mul hg (continuous_id.pow 2).measurable
  have int_bdd : ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f →
      (∀ u ∈ Set.Icc (0:ℝ) Real.pi, |f u| ≤ M) →
      IntervalIntegrable f MeasureTheory.volume (0:ℝ) Real.pi := by
    intro f M hm hbd
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt Real.pi_pos)]
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) ?_ ?_ ?_
    · exact ne_of_lt measure_Ioc_lt_top
    · exact hm.aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs]
      exact hbd u (Set.Ioc_subset_Icc_self hu)
  have hfi1 : IntervalIntegrable (fun u : ℝ => ((if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) * u * Real.sin u)
      MeasureTheory.volume (0:ℝ) Real.pi := by
    refine int_bdd _ (B * Real.pi) meas_f1 ?_
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hupi : u ≤ Real.pi := hu.2
    have hgcut : |(if δ / 2 ≤ u then (1 : ℝ) else 0) * g u| ≤ B := gcut_abs u
    have hsin : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
    have hBpi : 0 ≤ B * Real.pi := mul_nonneg hB0 Real.pi_nonneg
    rw [abs_mul, abs_mul, abs_of_nonneg hu0]
    have h2 : |(if δ / 2 ≤ u then (1 : ℝ) else 0) * g u| * u ≤ B * Real.pi := by
      have e1 : |(if δ / 2 ≤ u then (1 : ℝ) else 0) * g u| * u ≤ B * u :=
        mul_le_mul_of_nonneg_right hgcut hu0
      have e2 : B * u ≤ B * Real.pi := mul_le_mul_of_nonneg_left hupi hB0
      linarith
    have := mul_le_mul h2 hsin (by positivity) hBpi
    simpa [mul_one] using this
  have hfi2 : IntervalIntegrable (fun u : ℝ => g u * u ^ 2 * Real.sin u)
      MeasureTheory.volume (0:ℝ) Real.pi := by
    refine int_bdd _ (B * Real.pi ^ 2) meas_f2 ?_
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hupi : u ≤ Real.pi := hu.2
    have hsin : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
    have hBpi2 : 0 ≤ B * Real.pi ^ 2 := mul_nonneg hB0 (sq_nonneg Real.pi)
    have hsq : u ^ 2 ≤ Real.pi ^ 2 := by
      have e1 : u * u ≤ Real.pi * u := mul_le_mul_of_nonneg_right hupi hu0
      have e2 : Real.pi * u ≤ Real.pi * Real.pi := mul_le_mul_of_nonneg_left hupi Real.pi_nonneg
      rw [sq, sq]
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
    have h1 : |g u| * u ^ 2 * |Real.sin u| ≤ |g u| * u ^ 2 :=
      (mul_le_mul_of_nonneg_left hsin (mul_nonneg (abs_nonneg _) (sq_nonneg u))).trans
        (le_of_eq (mul_one _))
    have h2 : |g u| * u ^ 2 ≤ B * Real.pi ^ 2 := by
      have e1 : |g u| * u ^ 2 ≤ B * u ^ 2 := mul_le_mul_of_nonneg_right (habs u) (sq_nonneg u)
      have e2 : B * u ^ 2 ≤ B * Real.pi ^ 2 := mul_le_mul_of_nonneg_left hsq hB0
      linarith
    linarith
  -- radial comparison integrated over [0, π]
  have hInt : (∫ u in (0:ℝ)..Real.pi, ((if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) * u * Real.sin u)
      ≤ (2 / δ) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
    have hmono : ∀ u ∈ Set.Icc (0:ℝ) Real.pi,
        ((if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) * u * Real.sin u ≤ (2 / δ) * (g u * u ^ 2 * Real.sin u) :=
      hrad
    have hpi0 : (0:ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    have h1 : (∫ u in (0:ℝ)..Real.pi, ((if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) * u * Real.sin u)
        ≤ ∫ u in (0:ℝ)..Real.pi, (2 / δ) * (g u * u ^ 2 * Real.sin u) :=
      intervalIntegral.integral_mono_on hpi0 hfi1
        (hfi2.const_mul (2 / δ)) hmono
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1
  -- the crossingBound hypothesis applied to the truncated test function
  have hcross : SphereLib.Internal.Region.SeparatedUnionCellCondition.ucI4
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
          (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
          ((if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) *
          Real.sin w.1.1 * Real.sin w.2.1) ≤
      4 * P * ∫ u in (0:ℝ)..Real.pi, ((if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) * u * Real.sin u := by
    exact hcb (fun u => (if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) gcut_meas gcut_nonneg ⟨B, gcut_bound⟩
  -- pointwise reassociation of the truncated integrand
  have hpt : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) =
      (Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
        (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
        ((if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) * Real.sin w.1.1 * Real.sin w.2.1) := by
    intro w
    ring
  have huc : SphereLib.Internal.Region.SeparatedUnionCellCondition.ucI4
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
          (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
          (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) =
      SphereLib.Internal.Region.SeparatedUnionCellCondition.ucI4
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
          (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
          ((if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) *
          Real.sin w.1.1 * Real.sin w.2.1) :=
    congrArg SphereLib.Internal.Region.SeparatedUnionCellCondition.ucI4 (funext hpt)
  -- final arithmetic: 4 P * (2/δ) = 8 P / δ
  have hmul : 4 * P * (∫ u in (0:ℝ)..Real.pi, ((if δ / 2 ≤ u then (1 : ℝ) else 0) * g u) * u * Real.sin u)
      ≤ 4 * P * ((2 / δ) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) :=
    mul_le_mul_of_nonneg_left hInt (by positivity : (0:ℝ) ≤ 4 * P)
  have harr : 4 * P * ((2 / δ) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u)
      = 8 * P / δ * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by ring
  rw [harr] at hmul
  -- bridge between the statement's nested integral and the masked integrand of `hle`
  have hLHS :
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
            (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (1 : ℝ) 0) *
            (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨
                (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') =
      SphereLib.Internal.Region.SeparatedUnionCellCondition.ucI4
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
            (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
            (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then (1 : ℝ) else 0) *
            (@ite ℝ ((∃ i, (w.1.1, w.1.2) ∈ cell i ∧ (w.2.1, w.2.2) ∈ cell i) ∨
                (∃ i, (w.1.1, w.1.2) ∈ exc i ∧ (w.2.1, w.2.2) ∈ exc i)) (Classical.propDecidable _) (0 : ℝ) 1) *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) := rfl
  rw [hLHS]
  refine le_trans hle (le_trans (le_of_eq huc) (le_trans hcross hmul))

/-- Six-factor absolute bound: five factors at most 1 and one at most `B`. -/

theorem c2_meas :
    ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → MeasurableSet {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.RegionMeasurability.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.RegionMeasurability.main <;> assumption)

theorem c2_pnonneg :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    let sg : (Fin 3 → ℝ) → ℝ := fun x =>
      Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)
    Filter.Tendsto
      (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
          sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
    0 ≤ P := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeRegionMoment.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeRegionMoment.main <;> assumption)

theorem c2_split :
    ∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω → 0 ≤ P → 0 ≤ κ → 0 ≤ C → 0 < τ →
    SphereLib.Slepian.crossingBound Ω P → c2ShortLayout Ω P κ τ C →
    ∃ τ' C' : ℝ, 0 < τ' ∧ SphereLib.Slepian.cellCondition Ω P κ τ' C' := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.ShortAndLongBoundarySplit.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.ShortAndLongBoundarySplit.main <;> assumption)

theorem c2_layout :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    let sg : (Fin 3 → ℝ) → ℝ := fun x =>
      Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)
    Filter.Tendsto
      (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
          sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
    ∃ κ τ C : ℝ, 0 ≤ κ ∧ 0 ≤ C ∧ 0 < τ ∧ c2ShortLayout {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} P κ τ C := by first | exact SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometry.main | (apply SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometry.main <;> assumption)

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    let sg : (Fin 3 → ℝ) → ℝ := fun x =>
      Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)
    Filter.Tendsto
      (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
          sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
    ∃ κ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition {p | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} P κ τ C := by
  intro f A B l P hf hl hbd htr sg hlim
  obtain ⟨κ, τ, C, hκ, hC, hτ, hL⟩ := c2_layout f A B l P hf hl hbd htr hlim
  have hcb := SphereLib.Internal.Region.C2DomainCrossingBound.main f A B l P hf hl hbd htr hlim
  have hP : 0 ≤ P := c2_pnonneg f A B l P hf hl hbd htr hlim
  have hm := c2_meas f hf.continuous
  obtain ⟨τ', C', hτ', hcc⟩ := c2_split _ P κ τ C hm hP hκ hC hτ hcb hL
  exact ⟨κ, τ', C', hτ', hcc⟩


end SphereLib.Internal.Region.C2DomainCellCondition.LevelSetCellCondition
