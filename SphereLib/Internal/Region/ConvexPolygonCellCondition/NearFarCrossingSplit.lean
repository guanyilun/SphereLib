import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
import SphereLib.Internal.CapMoments.RotatedCapMomentInvariance
import SphereLib.Internal.CapMoments.RegionPatchGramMatrix
import SphereLib.Internal.Crossing.HemisphereCellCondition
import SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula
import SphereLib.Internal.Region.UnionCrossingBound
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pg_split of blueprint POLYCELLS2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit

theorem pg_far (Ω : Set (ℝ × ℝ)) (P δ : ℝ) (g : ℝ → ℝ)
    (hcb : SphereLib.Slepian.crossingBound Ω P) (hΩ : MeasurableSet Ω) (hP : 0 ≤ P) (hδ : 0 < δ)
    (hd2 : δ / 2 ≤ Real.pi) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) (hgB : ∃ B, ∀ u, g u ≤ B) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          (if δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ * Real.sin θ') ≤
      8 * P / δ * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
  classical
  obtain ⟨B, hB⟩ := hgB
  have hB0 : 0 ≤ B := le_trans (hg0 0) (hB 0)
  have hgBd : ∀ u, |g u| ≤ B := fun u => abs_le.mpr ⟨by linarith [hg0 u, hB u], hB u⟩
  have hu2 : Measurable (fun u : ℝ => u ^ 2) := by fun_prop
  have hdM : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  have hd_mem (w : (ℝ × ℝ) × (ℝ × ℝ)) :
      0 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
        SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi := by
    simp only [SphereLib.Slepian.sphereDist]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hif (x : ℝ) : (if δ / 2 ≤ x then g x else 0)
      = g x * (Set.Ici (δ / 2)).indicator (fun _ => (1:ℝ)) x := by
    by_cases h : δ / 2 ≤ x <;> simp [h]
  have hif2 (x : ℝ) : (if δ / 2 ≤ x ∧ x ≤ Real.pi then (2 / δ) * x * g x else 0)
      = (2 / δ) * x * g x * (Set.Icc (δ / 2) Real.pi).indicator (fun _ => (1:ℝ)) x := by
    by_cases h : δ / 2 ≤ x ∧ x ≤ Real.pi <;> simp [h]
  have hg2M : Measurable (fun u => if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0) := by
    have heq : (fun u => if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0)
        = (fun u => (2 / δ) * u * g u * (Set.Icc (δ / 2) Real.pi).indicator (fun _ => (1:ℝ)) u) :=
      funext hif2
    rw [heq]
    exact (((measurable_const.mul measurable_id).mul hg).mul
      (Measurable.indicator measurable_const measurableSet_Icc))
  have hg20 : ∀ u, 0 ≤ (if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0) := by
    intro u
    by_cases h : δ / 2 ≤ u ∧ u ≤ Real.pi
    · simp [h]
      have hu0 : 0 ≤ u := le_of_lt (lt_of_lt_of_le (half_pos hδ) h.1)
      exact mul_nonneg (mul_nonneg (div_nonneg two_pos.le (le_of_lt hδ)) hu0) (hg0 u)
    · simp [h]
  have hg2Bd : ∀ u, |if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0|
      ≤ (2 / δ) * Real.pi * B := by
    intro u
    rw [abs_of_nonneg (hg20 u)]
    by_cases h : δ / 2 ≤ u ∧ u ≤ Real.pi
    · simp [h]
      have hu0 : 0 ≤ u := le_of_lt (lt_of_lt_of_le (half_pos hδ) h.1)
      have h1 : (0:ℝ) ≤ (2 / δ) * u :=
        mul_nonneg (div_nonneg two_pos.le (le_of_lt hδ)) hu0
      have h5 : (2 / δ) * u * g u ≤ (2 / δ) * u * B := mul_le_mul_of_nonneg_left (hB u) h1
      have h6 : (2 / δ) * u * B ≤ (2 / δ) * Real.pi * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h.2 (div_nonneg two_pos.le (le_of_lt hδ))) hB0
      exact h5.trans h6
    · simp [h]
      exact mul_nonneg (mul_nonneg (div_nonneg two_pos.le (le_of_lt hδ)) Real.pi_nonneg) hB0
  have hg2ex : ∃ C, ∀ u, (if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0) ≤ C :=
    ⟨(2 / δ) * Real.pi * B, fun u => le_trans (le_abs_self _) (hg2Bd u)⟩
  set F1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    (fun w => Ω.indicator (fun _ => (1:ℝ)) w.1 * (1 - Ω.indicator (fun _ => (1:ℝ)) w.2) *
      (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)) with hF1
  set F2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    (fun w => Ω.indicator (fun _ => (1:ℝ)) w.1 * (1 - Ω.indicator (fun _ => (1:ℝ)) w.2) *
      (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
          SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi then
        (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)) with hF2
  have hchiM : Measurable (Ω.indicator (fun _ => (1:ℝ))) :=
    Measurable.indicator measurable_const hΩ
  have hF1fac : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0) := by
    have heq : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)
        = (fun w => g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) *
            (Set.Ici (δ / 2)).indicator (fun _ => (1:ℝ))
              (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) :=
      funext (fun w => hif _)
    rw [heq]
    exact (hg.comp hdM).mul
      ((Measurable.indicator measurable_const measurableSet_Ici).comp hdM)
  have hF2fac : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
          SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi then
        (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0) := by
    have heq : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
            SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi then
          (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)
        = (fun w => (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) *
            (Set.Icc (δ / 2) Real.pi).indicator (fun _ => (1:ℝ))
              (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) :=
      funext (fun w => hif2 _)
    rw [heq]
    exact (((measurable_const.mul hdM).mul (hg.comp hdM)).mul
      ((Measurable.indicator measurable_const measurableSet_Icc).comp hdM))
  have hF1M : Measurable F1 := by
    rw [hF1]
    exact (((hchiM.comp measurable_fst).mul
      (measurable_const.sub (hchiM.comp measurable_snd))).mul hF1fac)
  have hF2M : Measurable F2 := by
    rw [hF2]
    exact (((hchiM.comp measurable_fst).mul
      (measurable_const.sub (hchiM.comp measurable_snd))).mul hF2fac)
  have hKle : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      |Ω.indicator (fun _ => (1:ℝ)) w.1 * (1 - Ω.indicator (fun _ => (1:ℝ)) w.2)| ≤ 1 := by
    intro w
    by_cases h1 : w.1 ∈ Ω <;> by_cases h2 : w.2 ∈ Ω <;> simp [h1, h2]
  have hfac1 : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      |(if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)| ≤ B := by
    intro w
    by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2
    · simp [h]
      exact hgBd _
    · simp [h]
      exact hB0
  have hfac2 : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      |(if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
          SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi then
        (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)|
      ≤ (2 / δ) * Real.pi * B := by
    intro w
    have hd0 := (hd_mem w).1
    have hdpi := (hd_mem w).2
    by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
        SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi
    · have h1 : 0 ≤ (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 :=
        mul_nonneg (div_nonneg two_pos.le (le_of_lt hδ)) hd0
      have hpos : 0 ≤ (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) :=
        mul_nonneg h1 (hg0 _)
      rw [if_pos h, abs_of_nonneg hpos]
      exact (mul_le_mul_of_nonneg_left (hB _) h1).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdpi (div_nonneg two_pos.le (le_of_lt hδ))) hB0)
    · rw [if_neg h, abs_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg two_pos.le (le_of_lt hδ))
        Real.pi_nonneg) hB0
  have hF1B : ∀ w, |F1 w| ≤ B := by
    intro w
    have h1 : F1 w = (Ω.indicator (fun _ => (1:ℝ)) w.1 * (1 - Ω.indicator (fun _ => (1:ℝ)) w.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0) := by
      rw [hF1]
    rw [h1, abs_mul]
    calc |Ω.indicator (fun _ => (1:ℝ)) w.1 * (1 - Ω.indicator (fun _ => (1:ℝ)) w.2)| *
        |(if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)|
        ≤ (1:ℝ) * |(if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)| :=
          mul_le_mul_of_nonneg_right (hKle w) (abs_nonneg _)
      _ ≤ (1:ℝ) * B := mul_le_mul_of_nonneg_left (hfac1 w) (by norm_num)
      _ = B := one_mul B
  have hF2B : ∀ w, |F2 w| ≤ (2 / δ) * Real.pi * B := by
    intro w
    have h1 : F2 w = (Ω.indicator (fun _ => (1:ℝ)) w.1 * (1 - Ω.indicator (fun _ => (1:ℝ)) w.2)) *
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
            SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi then
          (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0) := by
      rw [hF2]
    rw [h1, abs_mul]
    calc |Ω.indicator (fun _ => (1:ℝ)) w.1 * (1 - Ω.indicator (fun _ => (1:ℝ)) w.2)| *
        |(if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
            SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi then
          (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)|
        ≤ (1:ℝ) * |(if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
            SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi then
          (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)| :=
          mul_le_mul_of_nonneg_right (hKle w) (abs_nonneg _)
      _ ≤ (1:ℝ) * ((2 / δ) * Real.pi * B) := mul_le_mul_of_nonneg_left (hfac2 w) (by norm_num)
      _ = (2 / δ) * Real.pi * B := one_mul _

  have hle_w : ∀ w : (ℝ × ℝ) × (ℝ × ℝ), F1 w ≤ F2 w := by
    intro w
    have hK : 0 ≤ Ω.indicator (fun _ => (1:ℝ)) w.1 *
        (1 - Ω.indicator (fun _ => (1:ℝ)) w.2) := by
      by_cases h1 : w.1 ∈ Ω <;> by_cases h2 : w.2 ∈ Ω <;> simp [h1, h2]
    have hc : (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0) ≤
        (if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
            SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi then
          (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 *
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0) := by
      have hd0 := (hd_mem w).1
      have hdπ := (hd_mem w).2
      by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2
      · have hcond : δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
            SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi := ⟨h, hdπ⟩
        rw [if_pos h, if_pos hcond]
        have h1 : (1:ℝ) ≤ (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 := by
          have h2 : (2 / δ) * (δ / 2) = (1:ℝ) := by
            have h3 : δ ≠ 0 := ne_of_gt hδ
            field_simp [h3]
          have h4 : (2 / δ) * (δ / 2) ≤
              (2 / δ) * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 :=
            mul_le_mul_of_nonneg_left h (div_nonneg two_pos.le (le_of_lt hδ))
          rw [h2] at h4
          exact h4
        exact le_mul_of_one_le_left (hg0 _) h1
      · have hcond : ¬(δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ∧
            SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 ≤ Real.pi) := fun hh => h hh.1
        rw [if_neg h, if_neg hcond]
    exact mul_le_mul_of_nonneg_left hc hK
  have hμ : MeasureTheory.IsFiniteMeasure
      (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng) :=
    @MeasureTheory.Measure.prod.instIsFiniteMeasure _ _ _ _
      SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng
      SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng
      SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_finite
      SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_finite
  haveI := hμ
  have hF1int : MeasureTheory.Integrable F1
      (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng) :=
    MeasureTheory.Integrable.of_bound hF1M.aestronglyMeasurable B
      (Filter.Eventually.of_forall hF1B)
  have hF2int : MeasureTheory.Integrable F2
      (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng) :=
    MeasureTheory.Integrable.of_bound hF2M.aestronglyMeasurable ((2 / δ) * Real.pi * B)
      (Filter.Eventually.of_forall hF2B)
  have hbr1 : (∫ p, F1 p ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) =
      SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4R
        (fun θ φ θ' φ' => F1 ((θ,φ),(θ',φ')) * Real.sin θ * Real.sin θ') :=
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_bridge_gen F1 hF1M hF1B
  have hbr2 : (∫ p, F2 p ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) =
      SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4R
        (fun θ φ θ' φ' => F2 ((θ,φ),(θ',φ')) * Real.sin θ * Real.sin θ') :=
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_bridge_gen F2 hF2M hF2B
  have hcross := hcb (fun u => if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0)
    hg2M hg20 hg2ex
  have hL1 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          (if δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ * Real.sin θ') =
      (∫ p, F1 p ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) := by
    rw [hbr1, hF1]
    rfl
  have hL2 : (∫ p, F2 p ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) =
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            (if δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' ∧
                SphereLib.Slepian.sphereDist θ φ θ' φ' ≤ Real.pi then
              (2 / δ) * SphereLib.Slepian.sphereDist θ φ θ' φ' *
                g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
            Real.sin θ * Real.sin θ') := by
    rw [hbr2, hF2]
    rfl
  have hA : (∫ u in (0:ℝ)..Real.pi,
        (if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0) * u * Real.sin u) ≤
      (2 / δ) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
    have hA' : (∫ u in (0:ℝ)..Real.pi,
          (if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0) * u * Real.sin u) ≤
        (∫ u in (0:ℝ)..Real.pi, (2 / δ) * (g u * u ^ 2 * Real.sin u)) := by
      have hpt : ∀ u ∈ Set.Icc (0:ℝ) Real.pi,
          (if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0) * u * Real.sin u ≤
            (2 / δ) * (g u * u ^ 2 * Real.sin u) := by
        intro u hu
        by_cases h : δ / 2 ≤ u ∧ u ≤ Real.pi
        · simp [h]
          have key : ((2:ℝ) / δ) * u * g u * u * Real.sin u
              = (2 / δ) * (g u * u ^ 2 * Real.sin u) := by ring
          rw [key]
        · simp [h]
          have hu0 : 0 ≤ u := hu.1
          exact mul_nonneg (div_nonneg two_pos.le (le_of_lt hδ))
            (mul_nonneg (mul_nonneg (hg0 u) (sq_nonneg u))
              (Real.sin_nonneg_of_nonneg_of_le_pi hu0 hu.2))
      refine intervalIntegral.integral_mono_on Real.pi_nonneg ?_ ?_ hpt
      · refine SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _ ?_
          ((2 / δ) * Real.pi * B * Real.pi) ?_ 0 Real.pi
        · exact (hg2M.mul measurable_id).mul Real.continuous_sin.measurable
        · intro u
          have h0 : 0 ≤
              (if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0) * u * Real.sin u := by
            by_cases h : δ / 2 ≤ u ∧ u ≤ Real.pi
            · have hu0 : 0 ≤ u := le_of_lt (lt_of_lt_of_le (half_pos hδ) h.1)
              simp [h]
              exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                (div_nonneg two_pos.le (le_of_lt hδ)) hu0) (hg0 u)) hu0)
                (Real.sin_nonneg_of_nonneg_of_le_pi hu0 h.2)
            · simp [h]
          rw [abs_of_nonneg h0]
          by_cases h : δ / 2 ≤ u ∧ u ≤ Real.pi
          · have hu0 : 0 ≤ u := le_of_lt (lt_of_lt_of_le (half_pos hδ) h.1)
            simp [h]
            have h2 : (2 / δ) * u * g u ≤ (2 / δ) * Real.pi * B := by
              have := hg2Bd u
              rw [if_pos h, abs_of_nonneg (mul_nonneg
                (mul_nonneg (div_nonneg two_pos.le (le_of_lt hδ)) hu0) (hg0 u))] at this
              exact this
            have h3 : u ≤ Real.pi := h.2
            have h4 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 h.2
            have h5 : (2 / δ) * u * g u * u ≤ ((2 / δ) * Real.pi * B) * Real.pi :=
              mul_le_mul h2 h3 (by positivity : (0:ℝ) ≤ u)
                (mul_nonneg (mul_nonneg (div_nonneg two_pos.le (le_of_lt hδ))
                  Real.pi_nonneg) hB0)
            have h6 : ((2 / δ) * Real.pi * B) * Real.pi * Real.sin u
                ≤ ((2 / δ) * Real.pi * B) * Real.pi :=
              mul_le_of_le_one_right
                (by positivity : (0:ℝ) ≤ (2 / δ) * Real.pi * B * Real.pi) (Real.sin_le_one u)
            have h8 : (2 / δ) * u * g u * u * Real.sin u
                = ((2 / δ) * u * g u * u) * Real.sin u := by ring
            rw [h8]
            exact (mul_le_mul_of_nonneg_right h5 h4).trans h6
          · simp [h]
            exact mul_nonneg (mul_nonneg (mul_nonneg
              (div_nonneg two_pos.le (le_of_lt hδ)) Real.pi_nonneg) hB0) Real.pi_nonneg
      · refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
        have hs : MeasureTheory.volume (Set.uIcc (0:ℝ) Real.pi) ≠ ⊤ := by
          rw [Set.uIcc_of_le Real.pi_nonneg, Real.volume_Icc]
          exact ENNReal.ofReal_ne_top
        have hfm : MeasureTheory.AEStronglyMeasurable
            (fun u => (2 / δ) * (g u * u ^ 2 * Real.sin u))
            (MeasureTheory.volume.restrict (Set.uIcc (0:ℝ) Real.pi)) :=
          (measurable_const.mul ((hg.mul (hu2)).mul
            Real.continuous_sin.measurable)).aestronglyMeasurable
        have hbound : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIcc (0:ℝ) Real.pi)),
            ‖(2 / δ) * (g x * x ^ 2 * Real.sin x)‖ ≤ (2 / δ) * B * Real.pi ^ 2 := by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIcc] with u hu
          have hu' : u ∈ Set.Icc (0:ℝ) Real.pi := by
            rwa [← Set.uIcc_of_le Real.pi_nonneg]
          have h1 : |g u * u ^ 2 * Real.sin u| = |g u| * u ^ 2 * |Real.sin u| := by
            rw [abs_mul, abs_mul, abs_pow, sq_abs]
          have h2 : |g u| ≤ B := hgBd u
          have h3 : u ^ 2 ≤ Real.pi ^ 2 := by
            have : |u| ≤ |Real.pi| := by
              rw [abs_of_nonneg hu'.1, abs_of_nonneg Real.pi_nonneg]
              exact hu'.2
            exact sq_le_sq.mpr this
          have h4 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
          have h5 : |g u| * u ^ 2 ≤ B * Real.pi ^ 2 :=
            (mul_le_mul_of_nonneg_right h2 (sq_nonneg u)).trans
              (mul_le_mul_of_nonneg_left h3 hB0)
          have h6 : |g u| * u ^ 2 * |Real.sin u| ≤ |g u| * u ^ 2 :=
            mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg u)) h4
          have h7 : |g u * u ^ 2 * Real.sin u| ≤ B * Real.pi ^ 2 := by
            rw [h1]
            exact h6.trans h5
          have h8 : ‖(2 / δ) * (g u * u ^ 2 * Real.sin u)‖
              = (2 / δ) * |g u * u ^ 2 * Real.sin u| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
              (div_nonneg two_pos.le (le_of_lt hδ))]
          rw [h8]
          have h9 : (2 / δ) * |g u * u ^ 2 * Real.sin u|
              ≤ (2 / δ) * (B * Real.pi ^ 2) :=
            mul_le_mul_of_nonneg_left h7 (div_nonneg two_pos.le (le_of_lt hδ))
          have h10 : ((2:ℝ) / δ) * (B * Real.pi ^ 2) = (2 / δ) * B * Real.pi ^ 2 := by ring
          rw [h10] at h9
          exact h9
        exact MeasureTheory.IntegrableOn.of_bound (lt_of_le_of_ne le_top hs) hfm _ hbound
    have hconst : (∫ u in (0:ℝ)..Real.pi, (2 / δ) * (g u * u ^ 2 * Real.sin u))
        = (2 / δ) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u :=
      intervalIntegral.integral_const_mul _ _
    rw [hconst] at hA'
    exact hA'
  have hmono : (∫ p, F1 p ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) ≤
      (∫ p, F2 p ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) :=
    MeasureTheory.integral_mono_ae hF1int hF2int
      (Filter.Eventually.of_forall (fun w => hle_w w))
  calc (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          (if δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ * Real.sin θ') =
      (∫ p, F1 p ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) := hL1
    _ ≤ (∫ p, F2 p ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) := hmono
    _ = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            (if δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' ∧
                SphereLib.Slepian.sphereDist θ φ θ' φ' ≤ Real.pi then
              (2 / δ) * SphereLib.Slepian.sphereDist θ φ θ' φ' *
                g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
            Real.sin θ * Real.sin θ') := hL2
    _ ≤ 4 * P * ∫ u in (0:ℝ)..Real.pi,
        (if δ / 2 ≤ u ∧ u ≤ Real.pi then (2 / δ) * u * g u else 0) * u * Real.sin u := hcross
    _ ≤ 4 * P * ((2 / δ) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) hP)
    _ = 8 * P / δ * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by ring

lemma pg_nswap {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) {B : ℝ} (hB : ∀ x y, |f x y| ≤ B) :
    (∫ x in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..Real.pi, f x y) =
      (∫ y in (0:ℝ)..Real.pi, ∫ x in (0:ℝ)..Real.pi, f x y) := by
  classical
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) Real.pi) with hμ
  haveI hfin : MeasureTheory.IsFiniteMeasure μ := by
    refine (MeasureTheory.isFiniteMeasure_restrict).mpr ?_
    simp
  have hm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2) (μ.prod μ) := by
    have h1 : (fun p : ℝ × ℝ => f p.1 p.2)
        = Function.uncurry f ∘ (fun p : ℝ × ℝ => (p.1, p.2)) := by
      funext p
      rfl
    rw [h1]
    exact (hf.comp (Measurable.prod measurable_fst measurable_snd)).aestronglyMeasurable
  have hbd : ∀ p : ℝ × ℝ, ‖f p.1 p.2‖ ≤ |B| := by
    intro p
    rw [Real.norm_eq_abs]
    exact le_trans (hB p.1 p.2) (le_abs_self B)
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2 p.1) (μ.prod μ) := by
    have h1 : (fun p : ℝ × ℝ => f p.2 p.1)
        = Function.uncurry f ∘ (fun p : ℝ × ℝ => (p.2, p.1)) := by
      funext p
      rfl
    rw [h1]
    exact (hf.comp (Measurable.prod measurable_snd measurable_fst)).aestronglyMeasurable
  have hbd2 : ∀ p : ℝ × ℝ, ‖f p.2 p.1‖ ≤ |B| := fun p => hbd (p.2, p.1)
  have hI1 : MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.1 p.2) (μ.prod μ) :=
    MeasureTheory.Integrable.of_bound hm (|B|) (Filter.Eventually.of_forall hbd)
  have hI2 : MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.2 p.1) (μ.prod μ) :=
    MeasureTheory.Integrable.of_bound hmeas (|B|) (Filter.Eventually.of_forall hbd2)
  have hp1 : (∫ x in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..Real.pi, f x y)
      = ∫ x in Set.Ioc (0:ℝ) Real.pi, ∫ y in Set.Ioc (0:ℝ) Real.pi, f x y := by
    have i1 : ∀ x : ℝ, (∫ y in (0:ℝ)..Real.pi, f x y)
        = (∫ y in Set.Ioc (0:ℝ) Real.pi, f x y) := fun x =>
      intervalIntegral.integral_of_le Real.pi_nonneg
    have a1 : (∫ x in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..Real.pi, f x y)
        = (∫ x in (0:ℝ)..Real.pi, ∫ y in Set.Ioc (0:ℝ) Real.pi, f x y) :=
      intervalIntegral.integral_congr (fun x _ => i1 x)
    have a2 : (∫ x in (0:ℝ)..Real.pi, ∫ y in Set.Ioc (0:ℝ) Real.pi, f x y)
        = (∫ x in Set.Ioc (0:ℝ) Real.pi, ∫ y in Set.Ioc (0:ℝ) Real.pi, f x y) :=
      intervalIntegral.integral_of_le Real.pi_nonneg
    exact a1.trans a2
  have hp2 : (∫ y in (0:ℝ)..Real.pi, ∫ x in (0:ℝ)..Real.pi, f x y)
      = ∫ y in Set.Ioc (0:ℝ) Real.pi, ∫ x in Set.Ioc (0:ℝ) Real.pi, f x y := by
    have i1 : ∀ y : ℝ, (∫ x in (0:ℝ)..Real.pi, f x y)
        = (∫ x in Set.Ioc (0:ℝ) Real.pi, f x y) := fun y =>
      intervalIntegral.integral_of_le Real.pi_nonneg
    have a1 : (∫ y in (0:ℝ)..Real.pi, ∫ x in (0:ℝ)..Real.pi, f x y)
        = (∫ y in (0:ℝ)..Real.pi, ∫ x in Set.Ioc (0:ℝ) Real.pi, f x y) :=
      intervalIntegral.integral_congr (fun y _ => i1 y)
    have a2 : (∫ y in (0:ℝ)..Real.pi, ∫ x in Set.Ioc (0:ℝ) Real.pi, f x y)
        = (∫ y in Set.Ioc (0:ℝ) Real.pi, ∫ x in Set.Ioc (0:ℝ) Real.pi, f x y) :=
      intervalIntegral.integral_of_le Real.pi_nonneg
    exact a1.trans a2
  have hmid1 : (∫ x in Set.Ioc (0:ℝ) Real.pi, ∫ y in Set.Ioc (0:ℝ) Real.pi, f x y)
      = ∫ p : ℝ × ℝ, f p.1 p.2 ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod (fun p : ℝ × ℝ => f p.1 p.2) hI1).symm
  have hmid2 : (∫ y in Set.Ioc (0:ℝ) Real.pi, ∫ x in Set.Ioc (0:ℝ) Real.pi, f x y)
      = ∫ p : ℝ × ℝ, f p.2 p.1 ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod (fun p : ℝ × ℝ => f p.2 p.1) hI2).symm
  have hswap : (∫ p : ℝ × ℝ, f p.1 p.2 ∂(μ.prod μ))
      = ∫ p : ℝ × ℝ, f p.2 p.1 ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod_swap (μ := μ) (ν := μ)
      (fun p : ℝ × ℝ => f p.1 p.2)).symm
  calc (∫ x in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..Real.pi, f x y)
      = ∫ x in Set.Ioc (0:ℝ) Real.pi, ∫ y in Set.Ioc (0:ℝ) Real.pi, f x y := hp1
    _ = ∫ p : ℝ × ℝ, f p.1 p.2 ∂(μ.prod μ) := hmid1
    _ = ∫ p : ℝ × ℝ, f p.2 p.1 ∂(μ.prod μ) := hswap
    _ = ∫ y in Set.Ioc (0:ℝ) Real.pi, ∫ x in Set.Ioc (0:ℝ) Real.pi, f x y := hmid2.symm
    _ = ∫ y in (0:ℝ)..Real.pi, ∫ x in (0:ℝ)..Real.pi, f x y := hp2.symm

lemma pg_near_one (θ₀ φ₀ : ℝ) (g : ℝ → ℝ) (hθ0 : 0 < θ₀) (hθ0π : θ₀ < Real.pi)
    (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) (hgB : ∃ B, ∀ u, g u ≤ B) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
        Real.sin θ * Real.sin θ') ≤
      18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by

  classical
  obtain ⟨B, hB⟩ := hgB
  have hB0 : 0 ≤ B := le_trans (hg0 0) (hB 0)
  have hgBd : ∀ u, |g u| ≤ B := fun u => abs_le.mpr ⟨by linarith [hg0 u, hB u], hB u⟩
  have hle3 : ∀ r w : ℝ, (r ≤ 3 * w) ↔ (r / 3 ≤ w) := by
    intro r w
    constructor
    · intro h
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr (by linarith)
    · intro h
      have h2 : r ≤ w * 3 := (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mp h
      linarith
  -- radial weight
  have hifm : ∀ r : ℝ, Measurable (fun w : ℝ => if r ≤ 3 * w then g w else 0) := by
    intro r
    have h1 : (fun w : ℝ => if r ≤ 3 * w then g w else 0)
        = fun w => if w ∈ Set.Ici (r / 3) then g w else 0 := by
      funext w
      by_cases h : r ≤ 3 * w
      · have hw : w ∈ Set.Ici (r / 3) := (hle3 r w).mp h
        simp [h, hw]
      · have hw : ¬ w ∈ Set.Ici (r / 3) := by
          intro hh
          exact h ((hle3 r w).mpr hh)
        simp [h, hw]
    rw [h1]
    exact Measurable.ite measurableSet_Ici hg measurable_const
  have hifbB : ∀ r w : ℝ, |(if r ≤ 3 * w then g w else 0)| ≤ B := by
    intro r w
    by_cases h : r ≤ 3 * w
    · simp [h]
      exact hgBd w
    · simp [h]
      exact hB0
  have hifb : ∀ r : ℝ, ∃ C : ℝ, ∀ w, |(if r ≤ 3 * w then g w else 0)| ≤ C :=
    fun r => ⟨B, fun w => hifbB r w⟩
  -- G r = 2π ∫ (if r ≤ 3w then g w else 0) sin w
  set G : ℝ → ℝ := (fun r => 2 * Real.pi * ∫ w in (0:ℝ)..Real.pi,
      (if r ≤ 3 * w then g w else 0) * Real.sin w) with hGe
  have hGeq : ∀ r : ℝ, G r = 2 * Real.pi * ∫ w in (0:ℝ)..Real.pi,
      (if r ≤ 3 * w then g w else 0) * Real.sin w := fun r => rfl
  have hGbd : ∃ C : ℝ, ∀ r, |G r| ≤ C := by
    refine ⟨2 * Real.pi * B * Real.pi, fun r => ?_⟩
    have hne : IntervalIntegrable (fun w : ℝ => (if r ≤ 3 * w then g w else 0) * Real.sin w)
        MeasureTheory.volume 0 Real.pi :=
      SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _
        ((hifm r).mul Real.continuous_sin.measurable) B (fun w => by
          show |(if r ≤ 3 * w then g w else 0) * Real.sin w| ≤ B
          rw [abs_mul]
          have h1 : |(if r ≤ 3 * w then g w else 0)| ≤ B := hifbB r w
          have h2 : |Real.sin w| ≤ 1 := Real.abs_sin_le_one w
          have h3 : |(if r ≤ 3 * w then g w else 0)| * |Real.sin w| ≤ B * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
          simpa using h3) 0 Real.pi
    have hneabs : IntervalIntegrable (fun w : ℝ => |(if r ≤ 3 * w then g w else 0) * Real.sin w|)
        MeasureTheory.volume 0 Real.pi := hne.abs
    have hpt : ∀ w ∈ Set.Icc (0:ℝ) Real.pi,
        |(if r ≤ 3 * w then g w else 0) * Real.sin w| ≤ B := by
      intro w _
      rw [abs_mul]
      have h1 : |(if r ≤ 3 * w then g w else 0)| ≤ B := hifbB r w
      have h2 : |Real.sin w| ≤ 1 := Real.abs_sin_le_one w
      have h3 : |(if r ≤ 3 * w then g w else 0)| * |Real.sin w| ≤ B * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      simpa using h3
    have hneC : IntervalIntegrable (fun _ : ℝ => B) MeasureTheory.volume 0 Real.pi :=
      SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _
        measurable_const B (fun u => by
          show |B| ≤ B
          exact le_of_eq (abs_of_nonneg hB0)) 0 Real.pi
    have hconst : ∫ w in (0:ℝ)..Real.pi,
        |(if r ≤ 3 * w then g w else 0) * Real.sin w| ≤ B * Real.pi := by
      have hle : (∫ w in (0:ℝ)..Real.pi, |(if r ≤ 3 * w then g w else 0) * Real.sin w|)
          ≤ (∫ w in (0:ℝ)..Real.pi, B) :=
        intervalIntegral.integral_mono_on Real.pi_nonneg hneabs hneC hpt
      have hc : (∫ w in (0:ℝ)..Real.pi, B) = B * Real.pi := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      rw [hc] at hle
      exact hle
    have habs : |∫ w in (0:ℝ)..Real.pi, (if r ≤ 3 * w then g w else 0) * Real.sin w|
        ≤ ∫ w in (0:ℝ)..Real.pi, |(if r ≤ 3 * w then g w else 0) * Real.sin w| := by
      have h := intervalIntegral.norm_integral_le_integral_norm
        (f := fun w : ℝ => (if r ≤ 3 * w then g w else 0) * Real.sin w)
        (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := Real.pi) Real.pi_nonneg
      simp only [Real.norm_eq_abs] at h
      exact h
    have key : |∫ w in (0:ℝ)..Real.pi, (if r ≤ 3 * w then g w else 0) * Real.sin w| ≤ B * Real.pi :=
      le_trans habs hconst
    rw [hGeq]
    calc |2 * Real.pi * ∫ w in (0:ℝ)..Real.pi, (if r ≤ 3 * w then g w else 0) * Real.sin w|
        = 2 * Real.pi * |∫ w in (0:ℝ)..Real.pi, (if r ≤ 3 * w then g w else 0) * Real.sin w| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg two_pos.le Real.pi_nonneg)]
      _ ≤ 2 * Real.pi * (B * Real.pi) := mul_le_mul_of_nonneg_left key (mul_nonneg two_pos.le Real.pi_nonneg)
      _ = 2 * Real.pi * B * Real.pi := by ring
  have hGanti : Antitone G := by
    intro r r' hrr'
    show G r' ≤ G r
    rw [hGeq, hGeq]
    have hpt : ∀ w ∈ Set.Icc (0:ℝ) Real.pi,
        (if r' ≤ 3 * w then g w else 0) * Real.sin w ≤ (if r ≤ 3 * w then g w else 0) * Real.sin w := by
      intro w hw
      have hs : 0 ≤ Real.sin w :=
        Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2
      by_cases h : r' ≤ 3 * w
      · have h2 : r ≤ 3 * w := le_trans hrr' h
        simp [h, h2]
      · have hz : (if r' ≤ 3 * w then g w else 0) * Real.sin w = 0 := by simp [h]
        rw [hz]
        by_cases h3 : r ≤ 3 * w
        · simp [h3]
          exact mul_nonneg (hg0 w) hs
        · simp [h3]
    have hf : IntervalIntegrable (fun w : ℝ => (if r' ≤ 3 * w then g w else 0) * Real.sin w)
        MeasureTheory.volume 0 Real.pi :=
      SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _
        ((hifm r').mul Real.continuous_sin.measurable) B (fun w => by
          show |(if r' ≤ 3 * w then g w else 0) * Real.sin w| ≤ B
          rw [abs_mul]
          have h1 : |(if r' ≤ 3 * w then g w else 0)| ≤ B := hifbB r' w
          have h2 : |Real.sin w| ≤ 1 := Real.abs_sin_le_one w
          have h3 : |(if r' ≤ 3 * w then g w else 0)| * |Real.sin w| ≤ B * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
          simpa using h3) 0 Real.pi
    have hg' : IntervalIntegrable (fun w : ℝ => (if r ≤ 3 * w then g w else 0) * Real.sin w)
        MeasureTheory.volume 0 Real.pi :=
      SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _
        ((hifm r).mul Real.continuous_sin.measurable) B (fun w => by
          show |(if r ≤ 3 * w then g w else 0) * Real.sin w| ≤ B
          rw [abs_mul]
          have h1 : |(if r ≤ 3 * w then g w else 0)| ≤ B := hifbB r w
          have h2 : |Real.sin w| ≤ 1 := Real.abs_sin_le_one w
          have h3 : |(if r ≤ 3 * w then g w else 0)| * |Real.sin w| ≤ B * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
          simpa using h3) 0 Real.pi
    have hmono : (∫ w in (0:ℝ)..Real.pi, (if r' ≤ 3 * w then g w else 0) * Real.sin w)
        ≤ (∫ w in (0:ℝ)..Real.pi, (if r ≤ 3 * w then g w else 0) * Real.sin w) :=
      intervalIntegral.integral_mono_on Real.pi_nonneg hf hg' hpt
    exact mul_le_mul_of_nonneg_left hmono (mul_nonneg two_pos.le Real.pi_nonneg)
  have hGm : Measurable G := hGanti.measurable
  -- inner radial identity
  have hinner : ∀ (θ φ : ℝ), 0 < θ → θ < Real.pi →
      (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) * Real.sin θ')
      = G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ) := by
    intro θ φ hθ hθ'
    have hm := SphereLib.Internal.Crossing.HemisphereCellCondition.master θ φ hθ hθ'
      (fun w => if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤ 3 * w then g w else 0)
      (hifm _) (hifb _)
    have hG : G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ)
        = 2 * Real.pi * ∫ w in (0:ℝ)..Real.pi,
          (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤ 3 * w then g w else 0) * Real.sin w :=
      hGeq _
    exact hm.trans hG.symm
  -- outer radial identity (master at (θ₀, φ₀))
  have houter : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ) * Real.sin θ)
      = 2 * Real.pi * ∫ w in (0:ℝ)..Real.pi, G w * Real.sin w :=
    SphereLib.Internal.Crossing.HemisphereCellCondition.master θ₀ φ₀ hθ0 hθ0π G hGm hGbd
  -- factoring sin θ out of the inner three integrals
  set A : ℝ → ℝ := (fun θ => ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
        Real.sin θ * Real.sin θ') with hAe
  have hAeq : ∀ θ : ℝ, A θ = ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
        Real.sin θ * Real.sin θ' := fun θ => rfl
  have hfact : ∀ θ : ℝ, A θ = Real.sin θ * (∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
        Real.sin θ') := by
    intro θ
    have k2 : ∀ (φ θ' : ℝ),
        (∫ φ' in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
              3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ * Real.sin θ')
        = Real.sin θ * (∫ φ' in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
              3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ') := by
      intro φ θ'
      have kk : ∀ φ' : ℝ,
          (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
              3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ * Real.sin θ'
          = Real.sin θ * ((if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
              3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) * Real.sin θ') := by
        intro φ'
        ring
      rw [intervalIntegral.integral_congr (fun φ' _ => kk φ'),
        intervalIntegral.integral_const_mul]
    have k1 : ∀ φ : ℝ,
        (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
              3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ * Real.sin θ')
        = Real.sin θ * (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
              3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ') := by
      intro φ
      rw [intervalIntegral.integral_congr (fun θ' _ => k2 φ θ'),
        intervalIntegral.integral_const_mul]
    rw [hAeq, intervalIntegral.integral_congr (fun φ _ => k1 φ),
      intervalIntegral.integral_const_mul]
  have hPsi : ∀ θ ∈ Set.uIcc (0:ℝ) Real.pi, A θ
      = Real.sin θ * (∫ φ in (0:ℝ)..(2 * Real.pi),
          G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ)) := by
    intro θ hθ
    have hs : A θ = Real.sin θ * (∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
              3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ') := hfact θ
    by_cases h0 : θ = 0
    · subst h0
      simp [hs, Real.sin_zero, zero_mul]
    by_cases hπ : θ = Real.pi
    · subst hπ
      simp [hs, Real.sin_pi, zero_mul]
    have hθo : 0 < θ ∧ θ < Real.pi := by
      have hθ2 : θ ∈ Set.Icc (0:ℝ) Real.pi := by rwa [← Set.uIcc_of_le Real.pi_nonneg]
      have h1 : 0 ≤ θ := hθ2.1
      have h2 : θ ≤ Real.pi := hθ2.2
      exact ⟨lt_of_le_of_ne h1 (Ne.symm h0), lt_of_le_of_ne h2 hπ⟩
    rw [hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro φ _
    exact hinner θ φ hθo.1 hθo.2
  have hL2 : (∫ θ in (0:ℝ)..Real.pi, A θ)
      = ∫ θ in (0:ℝ)..Real.pi, Real.sin θ * (∫ φ in (0:ℝ)..(2 * Real.pi),
          G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ)) :=
    intervalIntegral.integral_congr hPsi
  have hL3 : (∫ θ in (0:ℝ)..Real.pi, Real.sin θ * (∫ φ in (0:ℝ)..(2 * Real.pi),
        G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ)))
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ) * Real.sin θ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    show Real.sin θ * (∫ φ in (0:ℝ)..(2 * Real.pi),
        G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ))
      = (∫ φ in (0:ℝ)..(2 * Real.pi),
          G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ) * Real.sin θ)
    rw [intervalIntegral.integral_mul_const]
    ring
  -- F2
  set F2 : ℝ → ℝ → ℝ := (fun a b => (if a ≤ 3 * b then g b else 0) * Real.sin b * Real.sin a) with hF2e
  have hF2eq : ∀ a b : ℝ, F2 a b = (if a ≤ 3 * b then g b else 0) * Real.sin b * Real.sin a :=
    fun a b => rfl
  have hF2m : Measurable (Function.uncurry F2) := by
    have hs : MeasurableSet ((fun p : ℝ × ℝ => p.1 - 3 * p.2) ⁻¹' Set.Iic (0:ℝ)) :=
      MeasurableSet.preimage measurableSet_Iic
        (measurable_fst.sub (measurable_const.mul measurable_snd))
    have hbase : Measurable (fun p : ℝ × ℝ => if p.1 ≤ 3 * p.2 then g p.2 else 0) := by
      have h2 : (fun p : ℝ × ℝ => if p.1 ≤ 3 * p.2 then g p.2 else 0)
          = fun p : ℝ × ℝ => if p ∈ ((fun p : ℝ × ℝ => p.1 - 3 * p.2) ⁻¹' Set.Iic (0:ℝ))
            then g p.2 else 0 := by
        funext p
        by_cases h : p.1 ≤ 3 * p.2
        · have hp : p ∈ (fun p : ℝ × ℝ => p.1 - 3 * p.2) ⁻¹' Set.Iic (0:ℝ) := by
            simp [h]
          simp [h, hp]
        · have hp : ¬ p ∈ (fun p : ℝ × ℝ => p.1 - 3 * p.2) ⁻¹' Set.Iic (0:ℝ) := by
            intro hh
            simp at hh
            exact h (by linarith)
          simp [h, hp]
      rw [h2]
      exact Measurable.ite hs (hg.comp measurable_snd) measurable_const
    have hall : Measurable (fun p : ℝ × ℝ =>
        (if p.1 ≤ 3 * p.2 then g p.2 else 0) * Real.sin p.2 * Real.sin p.1) :=
      (hbase.mul (Real.continuous_sin.measurable.comp measurable_snd)).mul
        (Real.continuous_sin.measurable.comp measurable_fst)
    show Measurable (Function.uncurry F2)
    exact hall
  have hF2b : ∀ a b : ℝ, |F2 a b| ≤ B := by
    intro a b
    rw [hF2eq, abs_mul, abs_mul]
    have h1 : |(if a ≤ 3 * b then g b else 0)| ≤ B := hifbB a b
    have h2 : |Real.sin b| ≤ 1 := Real.abs_sin_le_one b
    have h3 : |Real.sin a| ≤ 1 := Real.abs_sin_le_one a
    have h4 : |(if a ≤ 3 * b then g b else 0)| * |Real.sin b| ≤ B := by
      have e1 : |(if a ≤ 3 * b then g b else 0)| * |Real.sin b|
          ≤ |(if a ≤ 3 * b then g b else 0)| :=
        mul_le_of_le_one_right (abs_nonneg _) h2
      exact le_trans e1 h1
    have h5 : |(if a ≤ 3 * b then g b else 0)| * |Real.sin b| * |Real.sin a| ≤ B := by
      have e1 : |(if a ≤ 3 * b then g b else 0)| * |Real.sin b| * |Real.sin a|
          ≤ |(if a ≤ 3 * b then g b else 0)| * |Real.sin b| :=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h3
      exact le_trans e1 h4
    exact h5
  -- step: 2π ∫ G w sin w = 4π² ∫∫ F2
  have hGw : ∀ w : ℝ, G w * Real.sin w
      = 2 * Real.pi * (∫ w' in (0:ℝ)..Real.pi, F2 w w') := by
    intro w
    have hkey : (∫ w' in (0:ℝ)..Real.pi, F2 w w')
        = ∫ w' in (0:ℝ)..Real.pi, ((if w ≤ 3 * w' then g w' else 0) * Real.sin w') * Real.sin w := by
      apply intervalIntegral.integral_congr
      intro w' _
      exact hF2eq w w'
    rw [hGeq, hkey, intervalIntegral.integral_mul_const]
    ring
  have hL5 : (2 * Real.pi * ∫ w in (0:ℝ)..Real.pi, G w * Real.sin w)
      = (2 * Real.pi) ^ 2 * (∫ w in (0:ℝ)..Real.pi, ∫ w' in (0:ℝ)..Real.pi, F2 w w') := by
    rw [intervalIntegral.integral_congr (fun w _ => hGw w),
      intervalIntegral.integral_const_mul]
    ring
  have hL6 : ((2 * Real.pi) ^ 2 * (∫ w in (0:ℝ)..Real.pi, ∫ w' in (0:ℝ)..Real.pi, F2 w w'))
      = (2 * Real.pi) ^ 2 * (∫ w' in (0:ℝ)..Real.pi, ∫ w in (0:ℝ)..Real.pi, F2 w w') := by
    rw [pg_nswap hF2m hF2b]
  -- inner integral in w
  have hI0neg : ∀ w' : ℝ, w' < 0 →
      (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)) = 0 := by
    intro w' hneg
    have h3w : 3 * w' < (0:ℝ) := by nlinarith
    have hc : Set.EqOn (fun w : ℝ => if w ≤ 3 * w' then Real.sin w else 0)
        (fun w : ℝ => (0:ℝ)) (Set.uIcc (0:ℝ) Real.pi) := by
      intro w hw
      have hw' : w ∈ Set.Icc (0:ℝ) Real.pi := by rwa [← Set.uIcc_of_le Real.pi_nonneg]
      have h4 : ¬ w ≤ 3 * w' := by
        intro hh
        have h0 : (0:ℝ) ≤ w := hw'.1
        nlinarith
      simp [h4]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  have hI0pos : ∀ w' : ℝ, 0 ≤ w' →
      (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0))
      = 1 - Real.cos (min (3 * w') Real.pi) := by
    intro w' hw'0
    set m : ℝ := min (3 * w') Real.pi with hm
    have hm0 : 0 ≤ m := by
      rw [hm]
      exact le_min (by nlinarith) Real.pi_nonneg
    have hmπ : m ≤ Real.pi := by
      rw [hm]
      exact min_le_right _ _
    have hm3 : m ≤ 3 * w' := by
      rw [hm]
      exact min_le_left _ _
    have hXm : Measurable (fun w : ℝ => if w ≤ 3 * w' then Real.sin w else 0) := by
      have h1 : (fun w : ℝ => if w ≤ 3 * w' then Real.sin w else 0)
          = fun w => if w ∈ Set.Iic (3 * w') then Real.sin w else 0 := by
        funext w
        by_cases h : w ≤ 3 * w' <;> simp [h]
      rw [h1]
      exact Measurable.ite measurableSet_Iic Real.continuous_sin.measurable measurable_const
    have hXb : ∀ w : ℝ, |(if w ≤ 3 * w' then Real.sin w else 0)| ≤ 1 := by
      intro w
      by_cases h : w ≤ 3 * w'
      · simp [h]
        exact Real.abs_sin_le_one w
      · simp [h]
    have hii : IntervalIntegrable (fun w : ℝ => if w ≤ 3 * w' then Real.sin w else 0)
        MeasureTheory.volume 0 m :=
      SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _ hXm 1 hXb 0 m
    have hii2 : IntervalIntegrable (fun w : ℝ => if w ≤ 3 * w' then Real.sin w else 0)
        MeasureTheory.volume m Real.pi :=
      SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _ hXm 1 hXb m Real.pi
    have hsplit : (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0))
        = (∫ w in (0:ℝ)..m, (if w ≤ 3 * w' then Real.sin w else 0))
          + (∫ w in m..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)) :=
      (intervalIntegral.integral_add_adjacent_intervals hii hii2).symm
    have hfirst : (∫ w in (0:ℝ)..m, (if w ≤ 3 * w' then Real.sin w else 0))
        = 1 - Real.cos m := by
      have hc : Set.EqOn (fun w : ℝ => if w ≤ 3 * w' then Real.sin w else 0)
          (fun w : ℝ => Real.sin w) (Set.uIcc (0:ℝ) m) := by
        intro w hw
        have hw' : w ∈ Set.Icc (0:ℝ) m := by rwa [← Set.uIcc_of_le hm0]
        have hw2 : w ≤ 3 * w' := le_trans hw'.2 hm3
        simp [hw2]
      rw [intervalIntegral.integral_congr hc, integral_sin, Real.cos_zero]
    have hsecond : (∫ w in m..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)) = 0 := by
      by_cases h3 : 3 * w' ≤ Real.pi
      · have hm3w : m = 3 * w' := by
          rw [hm]
          exact min_eq_left h3
        have hc : Set.EqOn (fun w : ℝ => if w ≤ 3 * w' then Real.sin w else 0)
            (fun w : ℝ => (0:ℝ)) (Set.uIoo m Real.pi) := by
          intro w hw
          have hw' : w ∈ Set.Ioo m Real.pi := by rwa [← Set.uIoo_of_le hmπ]
          have hw2 : m < w := hw'.1
          have h4 : ¬ w ≤ 3 * w' := by
            intro hh
            have : w ≤ m := by rw [hm3w]; exact hh
            exact lt_irrefl _ (lt_of_lt_of_le hw2 this)
          simp [h4]
        rw [intervalIntegral.integral_congr_uIoo hc, intervalIntegral.integral_zero]
      · have hmπ2 : m = Real.pi := by
          rw [hm]
          exact min_eq_right (le_of_not_ge h3)
        rw [hmπ2, intervalIntegral.integral_same]
    rw [hsplit, hfirst, hsecond, add_zero]
  have hI0 : ∀ w' : ℝ, 0 ≤ w' →
      (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)) ≤ 9 * w' ^ 2 / 2 := by
    intro w' hw'0
    rw [hI0pos w' hw'0]
    have hcos : 1 - Real.cos (min (3 * w') Real.pi)
        = 2 * Real.sin (min (3 * w') Real.pi / 2) ^ 2 := by
      have h := Real.sin_sq_eq_half_sub (min (3 * w') Real.pi / 2)
      have key : (2:ℝ) * (min (3 * w') Real.pi / 2) = min (3 * w') Real.pi := by ring
      rw [key] at h
      nlinarith
    have hsin2 : Real.sin (min (3 * w') Real.pi / 2) ^ 2
        ≤ (min (3 * w') Real.pi / 2) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := min (3 * w') Real.pi / 2)
      exact sq_le_sq.mpr h
    have hm2 : (min (3 * w') Real.pi) ^ 2 ≤ (3 * w') ^ 2 := by
      have h1 : 0 ≤ 3 * w' := by nlinarith
      have h2 : 0 ≤ min (3 * w') Real.pi := le_min h1 Real.pi_nonneg
      exact pow_le_pow_left₀ h2 (min_le_left _ _) 2
    have h9 : (3 * w') ^ 2 = 9 * w' ^ 2 := by ring
    nlinarith
  have hL7 : (∫ w' in (0:ℝ)..Real.pi, ∫ w in (0:ℝ)..Real.pi, F2 w w')
      = ∫ w' in (0:ℝ)..Real.pi,
          (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)) := by
    apply intervalIntegral.integral_congr
    intro w' _
    show (∫ w in (0:ℝ)..Real.pi, F2 w w')
      = (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0))
    have hk : ∀ w : ℝ, F2 w w'
        = (g w' * Real.sin w') * (if w ≤ 3 * w' then Real.sin w else 0) := by
      intro w
      rw [hF2eq]
      by_cases h : w ≤ 3 * w'
      · simp [h]
      · simp [h]
    rw [intervalIntegral.integral_congr (fun w _ => hk w),
      intervalIntegral.integral_const_mul]
  -- final comparison
  have hpt2 : ∀ w' ∈ Set.Icc (0:ℝ) Real.pi,
      (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0))
        ≤ (9 / 2) * (g w' * w' ^ 2 * Real.sin w') := by
    intro w' hw'
    have hw'0 : 0 ≤ w' := hw'.1
    have hw'π : w' ≤ Real.pi := hw'.2
    have hsnn : 0 ≤ Real.sin w' := Real.sin_nonneg_of_nonneg_of_le_pi hw'0 hw'π
    have hI := hI0 w' hw'0
    have hgnn : 0 ≤ g w' := hg0 w'
    have h92 : (9:ℝ) / 2 * w' ^ 2 = 9 * w' ^ 2 / 2 := by ring
    have hkey : (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0))
        ≤ (g w' * Real.sin w') * (9 * w' ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hI (mul_nonneg hgnn hsnn)
    have hre : (g w' * Real.sin w') * (9 * w' ^ 2 / 2) = (9 / 2) * (g w' * w' ^ 2 * Real.sin w') := by
      ring
    rw [hre] at hkey
    exact hkey
  have hI0abs : ∀ w' : ℝ,
      |∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)| ≤ Real.pi := by
    intro w'
    have hXm : Measurable (fun w : ℝ => if w ≤ 3 * w' then Real.sin w else 0) := by
      have h1 : (fun w : ℝ => if w ≤ 3 * w' then Real.sin w else 0)
          = fun w => if w ∈ Set.Iic (3 * w') then Real.sin w else 0 := by
        funext w
        by_cases h : w ≤ 3 * w' <;> simp [h]
      rw [h1]
      exact Measurable.ite measurableSet_Iic Real.continuous_sin.measurable measurable_const
    have hXb : ∀ w : ℝ, |(if w ≤ 3 * w' then Real.sin w else 0)| ≤ 1 := by
      intro w
      by_cases h : w ≤ 3 * w'
      · simp [h]
        exact Real.abs_sin_le_one w
      · simp [h]
    have hne : IntervalIntegrable (fun w : ℝ => |(if w ≤ 3 * w' then Real.sin w else 0)|)
        MeasureTheory.volume 0 Real.pi :=
      (SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _
        hXm 1 hXb 0 Real.pi).abs
    have hpt : ∀ w ∈ Set.Icc (0:ℝ) Real.pi,
        |(if w ≤ 3 * w' then Real.sin w else 0)| ≤ 1 := fun w _ => hXb w
    have hconst : ∫ w in (0:ℝ)..Real.pi, |(if w ≤ 3 * w' then Real.sin w else 0)| ≤ Real.pi := by
      have hle : (∫ w in (0:ℝ)..Real.pi, |(if w ≤ 3 * w' then Real.sin w else 0)|)
          ≤ (∫ w in (0:ℝ)..Real.pi, 1) :=
        intervalIntegral.integral_mono_on Real.pi_nonneg hne
          (SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _
            measurable_const 1 (fun u => by simp) 0 Real.pi) hpt
      have hc : (∫ w in (0:ℝ)..Real.pi, (1:ℝ)) = Real.pi := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      rw [hc] at hle
      exact hle
    have habs : |∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)|
        ≤ ∫ w in (0:ℝ)..Real.pi, |(if w ≤ 3 * w' then Real.sin w else 0)| := by
      have h := intervalIntegral.norm_integral_le_integral_norm
        (f := fun w : ℝ => (if w ≤ 3 * w' then Real.sin w else 0))
        (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := Real.pi) Real.pi_nonneg
      simp only [Real.norm_eq_abs] at h
      exact h
    exact le_trans habs hconst
  have hI0fun : (fun w' : ℝ =>
      (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)))
      = fun w' : ℝ => (if 0 ≤ w' then
          (g w' * Real.sin w') * (1 - Real.cos (min (3 * w') Real.pi)) else 0) := by
    funext w'
    by_cases h : 0 ≤ w'
    · rw [if_pos h, hI0pos w' h]
    · rw [if_neg h, hI0neg w' (lt_of_not_ge h), mul_zero]
  have hfL : IntervalIntegrable (fun w' : ℝ =>
      (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)))
      MeasureTheory.volume 0 Real.pi := by
    have hme : Measurable (fun w' : ℝ =>
        (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0))) := by
      rw [hI0fun]
      refine Measurable.ite measurableSet_Ici ?_ measurable_const
      have hmin : Continuous (fun w' : ℝ => min (3 * w') Real.pi) :=
        (continuous_const.mul continuous_id).min continuous_const
      exact (hg.mul Real.continuous_sin.measurable).mul
        (measurable_const.sub (Real.continuous_cos.measurable.comp hmin.measurable))
    have hbd : ∀ w' : ℝ, |(g w' * Real.sin w') *
        (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0))| ≤ Real.pi * B := by
      intro w'
      rw [abs_mul, abs_mul]
      have h1 : |g w'| ≤ B := hgBd w'
      have h2 : |Real.sin w'| ≤ 1 := Real.abs_sin_le_one w'
      have hI : |∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)| ≤ Real.pi :=
        hI0abs w'
      have h3 : |g w'| * |Real.sin w'| ≤ B := by
        have h : |g w'| * |Real.sin w'| ≤ B * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
        simpa using h
      have h4 : |g w'| * |Real.sin w'| * |∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)|
          ≤ B * Real.pi :=
        mul_le_mul h3 hI (abs_nonneg _) hB0
      have h5 : B * Real.pi = Real.pi * B := by ring
      rw [h5] at h4
      exact h4
    exact SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _
      hme (Real.pi * B) hbd 0 Real.pi
  have hgL : IntervalIntegrable (fun w' : ℝ => (9 / 2) * (g w' * w' ^ 2 * Real.sin w'))
      MeasureTheory.volume 0 Real.pi := by
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    have hs : MeasureTheory.volume (Set.uIcc (0:ℝ) Real.pi) ≠ ⊤ := by
      rw [Set.uIcc_of_le Real.pi_nonneg, Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hme : Measurable (fun w' : ℝ => (9 / 2) * (g w' * w' ^ 2 * Real.sin w')) := by
      refine measurable_const.mul ?_
      exact (hg.mul (by fun_prop : Measurable fun w' : ℝ => w' ^ 2)).mul
        Real.continuous_sin.measurable
    have hfm : MeasureTheory.AEStronglyMeasurable
        (fun w' : ℝ => (9 / 2) * (g w' * w' ^ 2 * Real.sin w'))
        (MeasureTheory.volume.restrict (Set.uIcc (0:ℝ) Real.pi)) :=
      hme.aestronglyMeasurable
    have hbound : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIcc (0:ℝ) Real.pi)),
        ‖(9 / 2) * (g x * x ^ 2 * Real.sin x)‖ ≤ (9 / 2) * B * Real.pi ^ 2 := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIcc] with u hu
      have hu' : u ∈ Set.Icc (0:ℝ) Real.pi := by rwa [← Set.uIcc_of_le Real.pi_nonneg]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9 / 2)]
      have h1 : |g u| ≤ B := hgBd u
      have h2 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
      have h3 : |u| ≤ Real.pi := by rw [abs_of_nonneg hu'.1]; exact hu'.2
      have h4 : |u| ^ 2 ≤ Real.pi ^ 2 := by
        have hnn : 0 ≤ |u| := abs_nonneg u
        nlinarith
      have h5 : |g u| * |u| ^ 2 ≤ B * Real.pi ^ 2 := by
        have e1 : |g u| * |u| ^ 2 ≤ B * |u| ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        exact e1.trans (mul_le_mul_of_nonneg_left h4 hB0)
      have h6 : |g u| * |u| ^ 2 * |Real.sin u| ≤ B * Real.pi ^ 2 := by
        have e1 : |g u| * |u| ^ 2 * |Real.sin u| ≤ |g u| * |u| ^ 2 :=
          mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg _)) h2
        exact e1.trans h5
      have h7 : (9 / 2) * (|g u| * |u| ^ 2 * |Real.sin u|) ≤ (9 / 2) * (B * Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left h6 (by norm_num)
      have h8 : (9 / 2) * (B * Real.pi ^ 2) = (9 / 2) * B * Real.pi ^ 2 := by ring
      rw [h8] at h7
      exact h7
    exact MeasureTheory.IntegrableOn.of_bound (lt_of_le_of_ne le_top hs) hfm _ hbound
  have hmono2 : (∫ w' in (0:ℝ)..Real.pi,
        (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0)))
      ≤ (∫ w' in (0:ℝ)..Real.pi, (9 / 2) * (g w' * w' ^ 2 * Real.sin w')) :=
    intervalIntegral.integral_mono_on Real.pi_nonneg hfL hgL hpt2
  have hconst2 : (∫ w' in (0:ℝ)..Real.pi, (9 / 2) * (g w' * w' ^ 2 * Real.sin w'))
      = (9 / 2) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u :=
    intervalIntegral.integral_const_mul _ _
  have hnn2 : (0:ℝ) ≤ (2 * Real.pi) ^ 2 := by positivity
  have hfin2 : ((2 * Real.pi) ^ 2 * (∫ w' in (0:ℝ)..Real.pi,
        (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0))))
      ≤ ((2 * Real.pi) ^ 2 * ((9 / 2) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u)) := by
    rw [hconst2] at hmono2
    exact mul_le_mul_of_nonneg_left hmono2 hnn2
  have hL : (2 * Real.pi) ^ 2 * ((9 / 2) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u)
      = 18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
    ring
  calc (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
        Real.sin θ * Real.sin θ') = (∫ θ in (0:ℝ)..Real.pi, A θ) := rfl
    _ = ∫ θ in (0:ℝ)..Real.pi, Real.sin θ * (∫ φ in (0:ℝ)..(2 * Real.pi),
          G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ)) := hL2
    _ = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          G (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ) * Real.sin θ := hL3
    _ = 2 * Real.pi * ∫ w in (0:ℝ)..Real.pi, G w * Real.sin w := houter
    _ = (2 * Real.pi) ^ 2 * (∫ w in (0:ℝ)..Real.pi, ∫ w' in (0:ℝ)..Real.pi, F2 w w') := hL5
    _ = (2 * Real.pi) ^ 2 * (∫ w' in (0:ℝ)..Real.pi, ∫ w in (0:ℝ)..Real.pi, F2 w w') := hL6
    _ = (2 * Real.pi) ^ 2 * (∫ w' in (0:ℝ)..Real.pi,
          (g w' * Real.sin w') * (∫ w in (0:ℝ)..Real.pi, (if w ≤ 3 * w' then Real.sin w else 0))) := by
        rw [hL7]
    _ ≤ (2 * Real.pi) ^ 2 * ((9 / 2) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) := hfin2
    _ = 18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := hL


-- Union bound over N cut feet: pairs within 3 * d of one of N base points carry at most
-- N * 18 * pi^2 * int g u^2 sin u.  This is the near half of the discarded-pairs budget
-- once a cut-feet covering statement is available.
theorem pg_near_sum (N : ℕ) (p : Fin N → ℝ × ℝ) (g : ℝ → ℝ)
    (hp : ∀ k, 0 < (p k).1 ∧ (p k).1 < Real.pi) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u)
    (hgB : ∃ B, ∀ u, g u ≤ B) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
        Real.sin θ * Real.sin θ') ≤
      (N : ℝ) * 18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
  classical
  obtain ⟨B, hB⟩ := hgB
  have hB0 : 0 ≤ B := le_trans (hg0 0) (hB 0)
  have hgBd : ∀ u, |g u| ≤ B := fun u => abs_le.mpr ⟨by linarith [hg0 u, hB u], hB u⟩
  set Gsum : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := (fun w => ∑ k : Fin N,
      (if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
          3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)) with hGe
  set Fk : Fin N → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := (fun k w =>
      (if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
          3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)) with hFe
  have hGsum : ∀ w, Gsum w = ∑ k : Fin N, Fk k w := fun w => rfl
  have hFkmeas : ∀ k : Fin N, Measurable (Fk k) := by
    intro k
    have hd : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) :=
      SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
    have hd0 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2) := by
      have hφ : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ((p k), w.1)) :=
        Measurable.prod
          (by exact (measurable_const : Measurable fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (p k)))
          measurable_fst
      have hcomp : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2)
          = (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
            SphereLib.Slepian.sphereDist q.1.1 q.1.2 q.2.1 q.2.2) ∘
            (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ((p k), w.1)) := by
        funext w
        rfl
      rw [hcomp]
      exact hd.comp hφ
    have h : (Fk k) = fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
            3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0 := rfl
    rw [h]
    have hs : MeasurableSet ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 -
          3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) ⁻¹' Set.Iic (0:ℝ)) :=
      MeasurableSet.preimage measurableSet_Iic (hd0.sub (measurable_const.mul hd))
    have h2 : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
            3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)
        = fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          if w ∈ ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
              SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 -
                3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) ⁻¹' Set.Iic (0:ℝ))
            then g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0 := by
      funext w
      by_cases h : SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
          3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2
      · have hp : w ∈ ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
            SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 -
              3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) ⁻¹' Set.Iic (0:ℝ)) := by
          simp [h]
        simp [h, hp]
      · have hp : ¬ w ∈ ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
            SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 -
              3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) ⁻¹' Set.Iic (0:ℝ)) := by
          intro hh
          simp at hh
          exact h (by linarith)
        simp [h, hp]
    rw [h2]
    exact Measurable.ite hs (hg.comp hd) measurable_const
  have hFkb : ∀ k : Fin N, ∀ w, |Fk k w| ≤ B := by
    intro k w
    by_cases h : SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
        3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2
    · simp [Fk, h]
      exact hgBd _
    · simp [Fk, h]
      exact hB0
  have hGmeas : Measurable Gsum := by
    rw [hGe]
    have h : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ∑ k : Fin N, Fk k w)
        = (∑ k : Fin N, Fk k) := by
      funext w
      exact (Finset.sum_apply w (Finset.univ : Finset (Fin N)) (fun k => Fk k)).symm
    rw [h]
    exact (Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin N))
      (fun k _ => (hFkmeas k).stronglyMeasurable)).measurable
  have hGbd : ∀ w, |Gsum w| ≤ (N : ℝ) * B := by
    intro w
    rw [hGsum]
    have h1 : |∑ k : Fin N, Fk k w| ≤ ∑ k : Fin N, |Fk k w| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k : Fin N, |Fk k w| ≤ ∑ k : Fin N, B :=
      Finset.sum_le_sum (fun k _ => hFkb k w)
    have h3 : ∑ k : Fin N, B = (N : ℝ) * B := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h3] at h2
    exact le_trans h1 h2
  have hμ : MeasureTheory.IsFiniteMeasure
      (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng) :=
    @MeasureTheory.Measure.prod.instIsFiniteMeasure _ _ _ _
      SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng
      SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng
      SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_finite
      SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_finite
  haveI := hμ
  have hGint : MeasureTheory.Integrable Gsum
      (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng) :=
    MeasureTheory.Integrable.of_bound hGmeas.aestronglyMeasurable ((N : ℝ) * B)
      (Filter.Eventually.of_forall hGbd)
  have hFint : ∀ k : Fin N, MeasureTheory.Integrable (Fk k)
      (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng) := fun k =>
    MeasureTheory.Integrable.of_bound (hFkmeas k).aestronglyMeasurable B
      (Filter.Eventually.of_forall (hFkb k))
  have hsum : (∫ w, Gsum w ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng))
      = ∑ k : Fin N, (∫ w, Fk k w ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) := by
    rw [MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin N))
      (f := fun k w => Fk k w) (fun k _ => hFint k)]
  have hbr : (∫ w, Gsum w ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng))
      = SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4R
        (fun θ φ θ' φ' => Gsum ((θ,φ),(θ',φ')) * Real.sin θ * Real.sin θ') :=
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_bridge_gen Gsum hGmeas hGbd
  have hLHS : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
        Real.sin θ * Real.sin θ')
      = (∫ w, Gsum w ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)) := by
    rw [hbr, hGe]
    rfl
  have hterm : ∀ k : Fin N, (∫ w, Fk k w ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng))
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
            (if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
                3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
              g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
            Real.sin θ * Real.sin θ') := by
    intro k
    have h := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_bridge_gen (Fk k)
      (hFkmeas k) (hFkb k)
    rw [h]
    rfl
  have hle : ∀ k : Fin N, (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
              3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
          Real.sin θ * Real.sin θ')
      ≤ 18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
    intro k
    exact pg_near_one (p k).1 (p k).2 g (hp k).1 (hp k).2 hg hg0 ⟨B, hB⟩
  have hsumle : (∑ k : Fin N, (∫ w, Fk k w ∂(SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng.prod
        SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgAng)))
      ≤ ∑ k : Fin N, (18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) :=
    Finset.sum_le_sum (fun k _ => (hterm k).trans_le (hle k))
  have hconst : (∑ k : Fin N, (18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u))
      = (N : ℝ) * 18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hLHS, hsum]
  exact hsumle.trans (le_of_eq hconst)

-- ===================== integrands for pg_split =====================

noncomputable def subSmall (Ω : Set (ℝ × ℝ)) (S : Set ((ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ → ℝ)
    (θ φ θ' φ' : ℝ) : ℝ :=
  Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
    (1 - S.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
    g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ'

noncomputable def subFar (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (δ : ℝ) (θ φ θ' φ' : ℝ) : ℝ :=
  Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
    (if δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' then
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
    Real.sin θ * Real.sin θ'

noncomputable def subNear (N : ℕ) (p : Fin N → ℝ × ℝ) (g : ℝ → ℝ) (θ φ θ' φ' : ℝ) : ℝ :=
  (∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
      3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
    g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) * Real.sin θ * Real.sin θ'

theorem sub_ind_one_le_one {α : Type} (A : Set α) (x : α) :
    A.indicator (fun _ => (1:ℝ)) x ≤ 1 := by
  by_cases h : x ∈ A
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem sub_one_sub_ind_nonneg {α : Type} (A : Set α) (x : α) :
    0 ≤ 1 - A.indicator (fun _ => (1:ℝ)) x := by
  have h := sub_ind_one_le_one A x
  linarith

theorem sub_ind_nonneg {α : Type} (A : Set α) (x : α) :
    0 ≤ A.indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ∈ A
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem sub_ind_abs_le_one {α : Type} (A : Set α) (x : α) :
    |A.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ A
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem sub_one_sub_ind_abs_le_one {α : Type} (A : Set α) (x : α) :
    |1 - A.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ A
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

-- ===================== monotonicity of the 4-fold iterated interval integral =====================

theorem sub_ii_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Set.Ioc a b, 0 ≤ f x) :
    0 ≤ ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_nonneg_of_ae
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc h)

theorem sub_ii_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hnn : ∀ x ∈ Set.Ioc a b, 0 ≤ f x) (hle : ∀ x ∈ Set.Ioc a b, f x ≤ g x)
    (hg : MeasureTheory.IntegrableOn g (Set.Ioc a b)) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.setIntegral_mono_of_nonneg hnn hle hg

theorem sub_mono4 {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hMG : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2))
    (MG : ℝ) (hBG : ∀ θ φ θ' φ' : ℝ, |G θ φ θ' φ'| ≤ MG)
    (hnn : ∀ θ φ θ' φ' : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → θ' ∈ Set.Icc (0:ℝ) Real.pi → 0 ≤ F θ φ θ' φ')
    (hle : ∀ θ φ θ' φ' : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → θ' ∈ Set.Icc (0:ℝ) Real.pi →
      F θ φ θ' φ' ≤ G θ φ θ' φ') :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), F θ φ θ' φ') ≤
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), G θ φ θ' φ') := by
  have hpi : (0:ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have memθ : ∀ x ∈ Set.Ioc (0:ℝ) Real.pi, x ∈ Set.Icc (0:ℝ) Real.pi := fun x hx =>
    Set.Ioc_subset_Icc_self hx
  have memφ : ∀ x ∈ Set.Ioc (0:ℝ) (2 * Real.pi), x ∈ Set.Icc (0:ℝ) (2 * Real.pi) := fun x hx =>
    Set.Ioc_subset_Icc_self hx
  have mGsec : ∀ θ φ d, Measurable (fun a : ℝ => G θ φ d a) := fun θ φ d =>
    SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.mF4_sec
      (F4 := fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2) hMG θ φ d
  have iG1 : ∀ θ φ d, MeasureTheory.IntegrableOn (fun a : ℝ => G θ φ d a) (Set.Ioc 0 (2 * Real.pi)) :=
    fun θ φ d => (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.ii_bdd
      (fun a : ℝ => G θ φ d a) (mGsec θ φ d) MG (fun x => hBG θ φ d x) 0 (2 * Real.pi)).1
  have bnd1 : ∀ θ φ d, |∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a| ≤ MG * (2 * Real.pi - 0) :=
    fun θ φ d => SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.abs_ii_le
      (fun a => G θ φ d a) MG (fun x => hBG θ φ d x) 0 (2 * Real.pi) h2pi
  have mG2 : ∀ θ φ, Measurable (fun d : ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) := fun θ φ =>
    SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.paramMeas
      (fun d a : ℝ => G θ φ d a) 0 (2 * Real.pi)
      (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.mF4_pair
        (F4 := fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2) hMG θ φ)
  have iG2 : ∀ θ φ, MeasureTheory.IntegrableOn
      (fun d : ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) (Set.Ioc 0 Real.pi) :=
    fun θ φ => (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.ii_bdd
      (fun d : ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) (mG2 θ φ)
      (MG * (2 * Real.pi - 0)) (fun x => bnd1 θ φ x) 0 Real.pi).1
  have bnd2 : ∀ θ φ, |∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a|
      ≤ (MG * (2 * Real.pi - 0)) * (Real.pi - 0) :=
    fun θ φ => SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.abs_ii_le
      (fun d => ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) (MG * (2 * Real.pi - 0))
      (fun x => bnd1 θ φ x) 0 Real.pi hpi
  have mG3 : ∀ θ, Measurable (fun φ : ℝ => ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) := fun θ =>
    SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.paramMeas
      (fun φ d : ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) 0 Real.pi
      (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.mF4_pair2
        (F4 := fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2) hMG θ)
  have iG3 : ∀ θ, MeasureTheory.IntegrableOn
      (fun φ : ℝ => ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a)
      (Set.Ioc 0 (2 * Real.pi)) :=
    fun θ => (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.ii_bdd
      (fun φ : ℝ => ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) (mG3 θ)
      ((MG * (2 * Real.pi - 0)) * (Real.pi - 0)) (fun x => bnd2 θ x) 0 (2 * Real.pi)).1
  have bnd3 : ∀ θ, |∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a|
      ≤ ((MG * (2 * Real.pi - 0)) * (Real.pi - 0)) * (2 * Real.pi - 0) :=
    fun θ => SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.abs_ii_le
      (fun φ => ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a)
      ((MG * (2 * Real.pi - 0)) * (Real.pi - 0)) (fun x => bnd2 θ x) 0 (2 * Real.pi) h2pi
  have mG4 : Measurable (fun θ : ℝ => ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) :=
    SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.paramMeas
      (fun θ φ : ℝ => ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) 0 (2 * Real.pi)
      (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.mF4_pair4
        (F4 := fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2) hMG)
  have iG4 : MeasureTheory.IntegrableOn
      (fun θ : ℝ => ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi,
        ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) (Set.Ioc 0 Real.pi) :=
    (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.ii_bdd
      (fun θ : ℝ => ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi,
        ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a) mG4
      ((MG * (2 * Real.pi - 0)) * (Real.pi - 0) * (2 * Real.pi - 0))
      (fun x => bnd3 x) 0 Real.pi).1
  have s4 : ∀ θ φ d, θ ∈ Set.Icc (0:ℝ) Real.pi → d ∈ Set.Icc (0:ℝ) Real.pi →
      (∫ a in (0:ℝ)..(2 * Real.pi), F θ φ d a) ≤ ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a := by
    intro θ φ d hθ hd
    exact sub_ii_mono h2pi (fun a _ => hnn θ φ d a hθ hd) (fun a _ => hle θ φ d a hθ hd) (iG1 θ φ d)
  have n4 : ∀ θ φ d, θ ∈ Set.Icc (0:ℝ) Real.pi → d ∈ Set.Icc (0:ℝ) Real.pi →
      0 ≤ ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ d a := by
    intro θ φ d hθ hd
    exact sub_ii_nonneg h2pi (fun a _ => hnn θ φ d a hθ hd)
  have s3 : ∀ θ φ, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      (∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ d a) ≤
        ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a := by
    intro θ φ hθ hφ
    exact sub_ii_mono hpi (fun d hd => n4 θ φ d hθ (memθ d hd)) (fun d hd => s4 θ φ d hθ (memθ d hd))
      (iG2 θ φ)
  have n3 : ∀ θ φ, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      0 ≤ ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ d a := by
    intro θ φ hθ hφ
    exact sub_ii_nonneg hpi (fun d hd => n4 θ φ d hθ (memθ d hd))
  have s2 : ∀ θ, θ ∈ Set.Icc (0:ℝ) Real.pi →
      (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ d a) ≤
        ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G θ φ d a := by
    intro θ hθ
    exact sub_ii_mono h2pi (fun φ hφ => n3 θ φ hθ (memφ φ hφ)) (fun φ hφ => s3 θ φ hθ (memφ φ hφ))
      (iG3 θ)
  have n2 : ∀ θ, θ ∈ Set.Icc (0:ℝ) Real.pi →
      0 ≤ ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ d a := by
    intro θ hθ
    exact sub_ii_nonneg h2pi (fun φ hφ => n3 θ φ hθ (memφ φ hφ))
  exact sub_ii_mono hpi (fun θ hθ => n2 θ (memθ θ hθ)) (fun θ hθ => s2 θ (memθ θ hθ)) iG4

-- ===================== pointwise bound =====================

theorem sub_pt (Ω : Set (ℝ × ℝ)) (S : Set ((ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ → ℝ) (δ : ℝ)
    (N : ℕ) (p : Fin N → ℝ × ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (hcover : ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ Ω →
      (θ', φ') ∉ Ω → SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 → ((θ, φ), (θ', φ')) ∉ S →
      ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ')
    (θ φ θ' φ' : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) (hθ' : θ' ∈ Set.Icc (0:ℝ) Real.pi) :
    0 ≤ subSmall Ω S g θ φ θ' φ' ∧
      subSmall Ω S g θ φ θ' φ' ≤ subFar Ω g δ θ φ θ' φ' + subNear N p g θ φ θ' φ' := by
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hs' : 0 ≤ Real.sin θ' := Real.sin_nonneg_of_mem_Icc hθ'
  have hss : 0 ≤ Real.sin θ * Real.sin θ' := mul_nonneg hs hs'
  set d := SphereLib.Slepian.sphereDist θ φ θ' φ' with hd
  have hgd : 0 ≤ g d := by rw [hd]; exact hg0 _
  have hnear0 : 0 ≤ subNear N p g θ φ θ' φ' := by
    have hsum0 : (0:ℝ) ≤ ∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
        3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0 := by
      refine Finset.sum_nonneg (fun k _ => ?_)
      by_cases h : SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
          3 * SphereLib.Slepian.sphereDist θ φ θ' φ' <;> simp [h, hg0]
    have hs0 : 0 ≤ Real.sin θ * Real.sin θ' := hss
    simp only [subNear, mul_assoc]
    exact mul_nonneg hsum0 hs0
  have hfar0 : 0 ≤ subFar Ω g δ θ φ θ' φ' := by
    have hA : 0 ≤ Ω.indicator (fun _ => (1:ℝ)) (θ, φ) := sub_ind_nonneg Ω (θ, φ)
    have hB : 0 ≤ 1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ') := sub_one_sub_ind_nonneg Ω (θ', φ')
    have hC : 0 ≤ (if δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' then
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) := by
      by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' <;> simp [h, hg0]
    simp only [subFar, mul_assoc]
    exact mul_nonneg hA (mul_nonneg hB (mul_nonneg hC hss))
  have hsmall0 : 0 ≤ subSmall Ω S g θ φ θ' φ' := by
    have hA : 0 ≤ Ω.indicator (fun _ => (1:ℝ)) (θ, φ) := sub_ind_nonneg Ω (θ, φ)
    have hB : 0 ≤ 1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ') := sub_one_sub_ind_nonneg Ω (θ', φ')
    have hC : 0 ≤ 1 - S.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ')) :=
      sub_one_sub_ind_nonneg S ((θ, φ), (θ', φ'))
    simp only [subSmall, mul_assoc]
    exact mul_nonneg hA (mul_nonneg hB (mul_nonneg hC (mul_nonneg hgd hss)))
  refine ⟨hsmall0, ?_⟩
  by_cases hx : (θ, φ) ∈ Ω
  · by_cases hy : (θ', φ') ∈ Ω
    · have h0 : subSmall Ω S g θ φ θ' φ' = 0 := by
        simp [subSmall, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
      rw [h0]
      exact add_nonneg hfar0 hnear0
    · by_cases hS : ((θ, φ), (θ', φ')) ∈ S
      · have h0 : subSmall Ω S g θ φ θ' φ' = 0 := by
          simp [subSmall, Set.indicator_of_mem hx, Set.indicator_of_notMem hy,
            Set.indicator_of_mem hS]
        rw [h0]
        exact add_nonneg hfar0 hnear0
      · have hsmall : subSmall Ω S g θ φ θ' φ' =
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' := by
          simp [subSmall, Set.indicator_of_mem hx, Set.indicator_of_notMem hy,
            Set.indicator_of_notMem hS]
        rw [hsmall]
        by_cases hdf : δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ'
        · have hfar : subFar Ω g δ θ φ θ' φ' =
              g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' := by
            simp [subFar, Set.indicator_of_mem hx, Set.indicator_of_notMem hy, hdf]
          rw [hfar]
          exact le_add_of_nonneg_right hnear0
        · have hfar : subFar Ω g δ θ φ θ' φ' = 0 := by
            simp [subFar, Set.indicator_of_mem hx, Set.indicator_of_notMem hy, hdf]
          rw [hfar, zero_add]
          obtain ⟨k, hk⟩ := hcover θ φ θ' φ'
            (Set.mem_Icc.mp hθ).1 (Set.mem_Icc.mp hθ).2
            (Set.mem_Icc.mp hθ').1 (Set.mem_Icc.mp hθ').2
            hx hy (by linarith) hS
          have hsum : g (SphereLib.Slepian.sphereDist θ φ θ' φ') ≤
              ∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
                3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
                  g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0 := by
            have hnonneg : ∀ i : Fin N, (0:ℝ) ≤
                (if SphereLib.Slepian.sphereDist (p i).1 (p i).2 θ φ ≤
                    3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
                  g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) := by
              intro i
              by_cases h : SphereLib.Slepian.sphereDist (p i).1 (p i).2 θ φ ≤
                  3 * SphereLib.Slepian.sphereDist θ φ θ' φ' <;> simp [h, hg0]
            have hterm : (if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
                3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
                  g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0)
                = g (SphereLib.Slepian.sphereDist θ φ θ' φ') := if_pos hk
            have h2 := Finset.single_le_sum
              (f := fun i : Fin N => if SphereLib.Slepian.sphereDist (p i).1 (p i).2 θ φ ≤
                  3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
                g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0)
              (fun i _ => hnonneg i) (Finset.mem_univ k)
            rw [hterm] at h2
            exact h2
          have hnear : subNear N p g θ φ θ' φ' =
              (∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
                  3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
                g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0) *
                Real.sin θ * Real.sin θ' := rfl
          rw [hnear, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right hsum hss
  · have h0 : subSmall Ω S g θ φ θ' φ' = 0 := by
      simp [subSmall, Set.indicator_of_notMem hx]
    rw [h0]
    exact add_nonneg hfar0 hnear0

-- ===================== measurability and bounds of the two integrands =====================

theorem sub_term_meas (N : ℕ) (p : Fin N → ℝ × ℝ) (g : ℝ → ℝ) (hg : Measurable g) (k : Fin N) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
          3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0) := by
  classical
  have hd : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  have hd0 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2) := by
    have hφ : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ((p k), w.1)) :=
      Measurable.prod
        (by exact (measurable_const : Measurable fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (p k)))
        measurable_fst
    have hcomp : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2)
        = (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          SphereLib.Slepian.sphereDist q.1.1 q.1.2 q.2.1 q.2.2) ∘
          (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ((p k), w.1)) := by
      funext w
      rfl
    rw [hcomp]
    exact hd.comp hφ
  have hs : MeasurableSet ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 -
        3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) ⁻¹' Set.Iic (0:ℝ)) :=
    MeasurableSet.preimage measurableSet_Iic (hd0.sub (measurable_const.mul hd))
  have h2 : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
          3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)
      = fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        if w ∈ ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
            SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 -
              3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) ⁻¹' Set.Iic (0:ℝ))
          then g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0 := by
    funext w
    by_cases h : SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
        3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2
    · have hp : w ∈ ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 -
            3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) ⁻¹' Set.Iic (0:ℝ)) := by
        simp [h]
      simp [h, hp]
    · have hp : ¬ w ∈ ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 -
            3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) ⁻¹' Set.Iic (0:ℝ)) := by
        intro hh
        simp at hh
        exact h (by linarith)
      simp [h, hp]
  rw [h2]
  exact Measurable.ite hs (hg.comp hd) measurable_const

theorem sub_near_meas (N : ℕ) (p : Fin N → ℝ × ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => subNear N p g w.1.1 w.1.2 w.2.1 w.2.2) := by
  have hd : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  have h1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
          3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)) := by
    have h : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        (∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
            3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0))
        = (∑ k : Fin N, fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
            if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
                3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
              g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0) := by
      funext w
      exact (Finset.sum_apply w (Finset.univ : Finset (Fin N)) (fun k =>
        fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          if SphereLib.Slepian.sphereDist (p k).1 (p k).2 w.1.1 w.1.2 ≤
              3 * SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
            g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)).symm
    rw [h]
    exact (Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin N))
      (fun k _ => (sub_term_meas N p g hg k).stronglyMeasurable)).measurable
  have h4 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1) := by fun_prop
  have h5 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1) := by fun_prop
  simp only [subNear]
  exact ((h1.mul h4).mul h5)

theorem sub_far_meas (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (δ : ℝ) (hg : Measurable g)
    (hΩ : MeasurableSet Ω) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => subFar Ω g δ w.1.1 w.1.2 w.2.1 w.2.2) := by
  have hchiM : Measurable (Ω.indicator (fun _ => (1:ℝ))) :=
    Measurable.indicator measurable_const hΩ
  have hdM : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  have hif : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
        g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0) := by
    have heq : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        if δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2 then
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) else 0)
        = (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) *
            (Set.Ici (δ / 2)).indicator (fun _ => (1:ℝ))
              (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) := by
      funext w
      by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2
      · simp [h, Set.indicator_of_mem]
      · simp [h, Set.indicator_of_notMem]
    rw [heq]
    exact (hg.comp hdM).mul
      ((Measurable.indicator measurable_const measurableSet_Ici).comp hdM)
  have h1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Ω.indicator (fun _ => (1:ℝ)) (w.1.1, w.1.2)) :=
    hchiM.comp measurable_fst
  have h2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (1 - Ω.indicator (fun _ => (1:ℝ)) (w.2.1, w.2.2))) :=
    measurable_const.sub (hchiM.comp measurable_snd)
  have h4 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1) := by fun_prop
  have h5 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1) := by fun_prop
  simp only [subFar]
  exact ((((h1.mul h2).mul hif).mul h4).mul h5)

theorem sub_far_bnd (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (δ : ℝ) (B : ℝ)
    (hgB : ∀ u, |g u| ≤ B) (hB : 0 ≤ B) (θ φ θ' φ' : ℝ) :
    |subFar Ω g δ θ φ θ' φ'| ≤ B := by
  have h1 : |Ω.indicator (fun _ => (1:ℝ)) (θ, φ)| ≤ 1 := sub_ind_abs_le_one Ω (θ, φ)
  have h2 : |1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')| ≤ 1 := sub_one_sub_ind_abs_le_one Ω (θ', φ')
  have h3 : |(if δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' then
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0)| ≤ B := by
    by_cases h : δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ'
    · simp [h]
      exact hgB _
    · simp [h]
      exact hB
  have h4 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have h5 : |Real.sin θ'| ≤ 1 := Real.abs_sin_le_one θ'
  simp only [subFar]
  exact SphereLib.Internal.Crossing.ComplementCrossingBound.comp_abs5 h1 h2 h3 h4 h5 hB

theorem sub_near_bnd (N : ℕ) (p : Fin N → ℝ × ℝ) (g : ℝ → ℝ) (B : ℝ)
    (hgB : ∀ u, |g u| ≤ B) (hB : 0 ≤ B) (θ φ θ' φ' : ℝ) :
    |subNear N p g θ φ θ' φ'| ≤ (N:ℝ) * B := by
  have hterm : ∀ k : Fin N,
      |(if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
          3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0)| ≤ B := by
    intro k
    by_cases h : SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
        3 * SphereLib.Slepian.sphereDist θ φ θ' φ'
    · simp [h]
      exact hgB _
    · simp [h]
      exact hB
  have hsum : |∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
      3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0| ≤ (N:ℝ) * B := by
    have h1 : |∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
        3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0|
        ≤ ∑ k : Fin N, |if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
              g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k : Fin N, |if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
        3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0| ≤ ∑ k : Fin N, B :=
      Finset.sum_le_sum (fun k _ => hterm k)
    have h3 : (∑ k : Fin N, B) = (N:ℝ) * B := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h3] at h2
    exact le_trans h1 h2
  have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hs2 : |Real.sin θ'| ≤ 1 := Real.abs_sin_le_one θ'
  have h6 : |Real.sin θ| * |Real.sin θ'| ≤ 1 := by
    have h1 : |Real.sin θ| * |Real.sin θ'| ≤ |Real.sin θ| * 1 :=
      mul_le_mul_of_nonneg_left hs2 (abs_nonneg (Real.sin θ))
    have h2 : |Real.sin θ| * 1 = |Real.sin θ| := mul_one _
    rw [h2] at h1
    exact le_trans h1 hs1
  simp only [subNear, abs_mul, mul_assoc]
  calc |∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
        3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0| * (|Real.sin θ| * |Real.sin θ'|)
        ≤ |∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
            3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
              g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0| * 1 :=
      mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    _ = |∑ k : Fin N, if SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤
        3 * SphereLib.Slepian.sphereDist θ φ θ' φ' then
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') else 0| := mul_one _
    _ ≤ (N:ℝ) * B := hsum

-- ===================== assembly =====================

theorem sub_far_stat (Ω : Set (ℝ × ℝ)) (P δ : ℝ) (g : ℝ → ℝ)
    (hcb : SphereLib.Slepian.crossingBound Ω P) (hΩ : MeasurableSet Ω) (hP : 0 ≤ P) (hδ : 0 < δ)
    (hd2 : δ / 2 ≤ Real.pi) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) (hgB : ∃ B, ∀ u, g u ≤ B) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), subFar Ω g δ θ φ θ' φ') ≤
      8 * P / δ * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u :=
  pg_far Ω P δ g hcb hΩ hP hδ hd2 hg hg0 hgB

theorem sub_near_stat (N : ℕ) (p : Fin N → ℝ × ℝ) (g : ℝ → ℝ)
    (hp : ∀ k, 0 < (p k).1 ∧ (p k).1 < Real.pi) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u)
    (hgB : ∃ B, ∀ u, g u ≤ B) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), subNear N p g θ φ θ' φ') ≤
      (N : ℝ) * 18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u :=
  pg_near_sum N p g hp hg hg0 hgB

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (P δ : ℝ) (g : ℝ → ℝ) (N : ℕ) (p : Fin N → ℝ × ℝ) (S : Set ((ℝ × ℝ) × (ℝ × ℝ))),
      SphereLib.Slepian.crossingBound Ω P → MeasurableSet Ω → 0 ≤ P → 0 < δ → δ / 2 ≤ Real.pi →
      Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
      (∀ k, 0 < (p k).1 ∧ (p k).1 < Real.pi) →
      (∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
        SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 → ((θ, φ), (θ', φ')) ∉ S →
        ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ') →
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            (1 - S.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
        (8 * P / δ + (N : ℝ) * 18 * Real.pi ^ 2) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
  intro Ω P δ g N p S hcb hΩ hP hδ hd2 hg hg0 hgB hp hcover
  obtain ⟨B, hB⟩ := hgB
  have hB0 : 0 ≤ B := le_trans (hg0 0) (hB 0)
  have hgBd : ∀ u, |g u| ≤ B := fun u => abs_le.mpr ⟨by linarith [hg0 u, hB u], hB u⟩
  have hGmeas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      subFar Ω g δ w.1.1 w.1.2 w.2.1 w.2.2 + subNear N p g w.1.1 w.1.2 w.2.1 w.2.2) :=
    (sub_far_meas Ω g δ hg hΩ).add (sub_near_meas N p g hg)
  have hBG : ∀ θ φ θ' φ' : ℝ,
      |subFar Ω g δ θ φ θ' φ' + subNear N p g θ φ θ' φ'| ≤ B + (N:ℝ) * B := by
    intro θ φ θ' φ'
    have h1 := sub_far_bnd Ω g δ B hgBd hB0 θ φ θ' φ'
    have h2 := sub_near_bnd N p g B hgBd hB0 θ φ θ' φ'
    exact abs_add_le (subFar Ω g δ θ φ θ' φ') (subNear N p g θ φ θ' φ') |>.trans
      (add_le_add h1 h2)
  have hmono : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          (1 - S.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          subFar Ω g δ θ φ θ' φ' + subNear N p g θ φ θ' φ') := by
    refine sub_mono4
      (F := fun θ φ θ' φ' => subSmall Ω S g θ φ θ' φ')
      (G := fun θ φ θ' φ' => subFar Ω g δ θ φ θ' φ' + subNear N p g θ φ θ' φ')
      hGmeas (B + (N:ℝ) * B) hBG ?_ ?_
    · intro θ φ θ' φ' hθ hθ'
      exact (sub_pt Ω S g δ N p hg0 hcover θ φ θ' φ' hθ hθ').1
    · intro θ φ θ' φ' hθ hθ'
      exact (sub_pt Ω S g δ N p hg0 hcover θ φ θ' φ' hθ hθ').2
  have hsplit : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        subFar Ω g δ θ φ θ' φ' + subNear N p g θ φ θ' φ') =
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), subFar Ω g δ θ φ θ' φ') +
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), subNear N p g θ φ θ' φ') := by
    exact SphereLib.Internal.Region.UnionCrossingBound.uc_int4_add
      (F := fun θ φ θ' φ' => subFar Ω g δ θ φ θ' φ')
      (G := fun θ φ θ' φ' => subNear N p g θ φ θ' φ')
      (sub_far_meas Ω g δ hg hΩ) (sub_near_meas N p g hg) B ((N:ℝ) * B)
      (fun θ φ θ' φ' => sub_far_bnd Ω g δ B hgBd hB0 θ φ θ' φ')
      (fun θ φ θ' φ' => sub_near_bnd N p g B hgBd hB0 θ φ θ' φ')
  have hfar : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), subFar Ω g δ θ φ θ' φ') ≤
      8 * P / δ * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u :=
    sub_far_stat Ω P δ g hcb hΩ hP hδ hd2 hg hg0 ⟨B, hB⟩
  have hnear : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi), subNear N p g θ φ θ' φ') ≤
      (N : ℝ) * 18 * Real.pi ^ 2 * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u :=
    sub_near_stat N p g hp hg hg0 ⟨B, hB⟩
  have hfin : (8 * P / δ) * (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) +
      ((N : ℝ) * 18 * Real.pi ^ 2) * (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) =
      (8 * P / δ + (N : ℝ) * 18 * Real.pi ^ 2) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
    ring
  have h1 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        subFar Ω g δ θ φ θ' φ' + subNear N p g θ φ θ' φ') ≤
      (8 * P / δ) * (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) +
      ((N : ℝ) * 18 * Real.pi ^ 2) * (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) := by
    rw [hsplit]
    exact add_le_add hfar hnear
  have h2 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          (1 - S.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
      (8 * P / δ) * (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) +
      ((N : ℝ) * 18 * Real.pi ^ 2) * (∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) :=
    le_trans hmono h1
  rw [← hfin]
  exact h2


end SphereLib.Internal.Region.ConvexPolygonCellCondition.NearFarCrossingSplit
