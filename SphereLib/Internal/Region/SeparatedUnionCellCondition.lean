import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.Crossing.RotationInvariantCrossingBound
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
import SphereLib.Internal.Region.UnionCrossingBound
import SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion
import SphereLib.Internal.Region.MaskedTraceMomentBound
import SphereLib.Internal.Crossing.ComplementCellCondition
import SphereLib.Internal.Crossing.SubshellMomentMassBound
open Matrix

/-! leaf UNIONCELLS_whole of blueprint UNIONCELLS -/

namespace SphereLib.Internal.Region.SeparatedUnionCellCondition

-- chunk A of the rotated-cell area lower bound (uses SPHROT invariance)

theorem ts0 (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 0 = Real.sin θ * Real.cos φ := rfl
theorem ts1 (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 1 = Real.sin θ * Real.sin φ := rfl
theorem ts2 (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 2 = Real.cos θ := rfl

theorem arcsin_cos' (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi) :
    Real.arcsin (Real.cos x) = Real.pi / 2 - x := by
  have h1 : Real.cos x = Real.sin (Real.pi / 2 - x) := (Real.sin_pi_div_two_sub x).symm
  rw [h1]
  have hlo : -(Real.pi / 2) ≤ Real.pi / 2 - x := by
    have : Real.pi / 2 ≤ Real.pi := by
      have hpi : (0:ℝ) < Real.pi := Real.pi_pos
      linarith
    linarith
  have hhi : Real.pi / 2 - x ≤ Real.pi / 2 := by linarith
  exact Real.arcsin_sin hlo hhi

theorem refcell_mem (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (θ φ : ℝ)
    (hθ : θ ∈ Set.Ioo (Real.pi / 2 - δ / 2) (Real.pi / 2)) (hφ : φ ∈ Set.Ioo 0 (δ / 2)) :
    SphereLib.Slepian.toSphere θ φ ∈ SphereLib.Slepian.refCell δ 1 := by
  have hθ1 : Real.pi / 2 - δ / 2 < θ := hθ.1
  have hθ2 : θ < Real.pi / 2 := hθ.2
  have hφ1 : 0 < φ := hφ.1
  have hφ2 : φ < δ / 2 := hφ.2
  have hpi3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hθlo : 0 < θ := by
    have : Real.pi / 2 - δ / 2 ≥ Real.pi / 2 - 1 / 2 := by
      have h1 : δ / 2 ≤ 1 / 2 := by nlinarith [hδ]
      linarith
    have : (0:ℝ) < Real.pi / 2 - 1 / 2 := by linarith
    linarith
  have hθhi : θ < Real.pi := by linarith
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθlo, hθhi⟩
  have hφhi : φ < Real.pi / 2 := by
    have : δ / 2 ≤ 1 / 2 := by nlinarith [hδ]
    linarith
  have hφneg : -(Real.pi / 2) < φ := by linarith
  have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨hφneg, hφhi⟩
  have hx0 : 0 < Real.sin θ * Real.cos φ := mul_pos hsθ hcφ
  have hdiv : (Real.sin θ * Real.sin φ) / (Real.sin θ * Real.cos φ) = Real.sin φ / Real.cos φ :=
    mul_div_mul_left (Real.sin φ) (Real.cos φ) (ne_of_gt hsθ)
  have htan : Real.sin φ / Real.cos φ = Real.tan φ := (Real.tan_eq_sin_div_cos φ).symm
  have harr : Real.arctan (Real.sin φ / Real.cos φ) = φ := by
    rw [htan]
    exact Real.arctan_tan hφneg hφhi
  have habs : |Real.arctan ((Real.sin θ * Real.sin φ) / (Real.sin θ * Real.cos φ))| < δ / 2 := by
    rw [hdiv, harr]
    have : |φ| = φ := abs_of_nonneg (le_of_lt hφ1)
    rw [this]
    exact hφ2
  have harcsin : Real.arcsin (Real.cos θ) = Real.pi / 2 - θ :=
    arcsin_cos' θ (le_of_lt hθlo) (le_of_lt hθhi)
  have hcosθ : 0 < Real.pi / 2 - θ := by linarith
  have hsmall : Real.pi / 2 - θ < δ := by
    have h1 : Real.pi / 2 - δ / 2 < θ := hθ1
    have h2 : δ / 2 < δ := by nlinarith [hδ]
    linarith
  show |Real.arctan (SphereLib.Slepian.toSphere θ φ 1 / SphereLib.Slepian.toSphere θ φ 0)| < δ / 2 ∧
    0 < SphereLib.Slepian.toSphere θ φ 0 ∧
    0 < (1:ℝ) * Real.arcsin (SphereLib.Slepian.toSphere θ φ 2) ∧
    (1:ℝ) * Real.arcsin (SphereLib.Slepian.toSphere θ φ 2) < δ
  rw [ts0, ts1, ts2]
  refine ⟨habs, hx0, ?_, ?_⟩
  · rw [harcsin]
    have : (1:ℝ) * (Real.pi / 2 - θ) = Real.pi / 2 - θ := by ring
    rw [this]
    exact hcosθ
  · rw [harcsin]
    have : (1:ℝ) * (Real.pi / 2 - θ) = Real.pi / 2 - θ := by ring
    rw [this]
    exact hsmall

theorem refcell_meas (δ : ℝ) : MeasurableSet (SphereLib.Slepian.refCell δ 1) := by
  have p0 : Measurable (fun x : Fin 3 → ℝ => x 0) := measurable_pi_apply 0
  have p1 : Measurable (fun x : Fin 3 → ℝ => x 1) := measurable_pi_apply 1
  have p2 : Measurable (fun x : Fin 3 → ℝ => x 2) := measurable_pi_apply 2
  have hdiv : Measurable (fun x : Fin 3 → ℝ => x 1 / x 0) := p1.div p0
  have harctan : Measurable (fun x : Fin 3 → ℝ => Real.arctan (x 1 / x 0)) :=
    Real.continuous_arctan.measurable.comp hdiv
  have habs : Measurable (fun x : Fin 3 → ℝ => |Real.arctan (x 1 / x 0)|) := harctan.abs
  have harcsin : Measurable (fun x : Fin 3 → ℝ => Real.arcsin (x 2)) :=
    Real.continuous_arcsin.measurable.comp p2
  have s1 : MeasurableSet {x : Fin 3 → ℝ | |Real.arctan (x 1 / x 0)| < δ / 2} := by
    have : {x : Fin 3 → ℝ | |Real.arctan (x 1 / x 0)| < δ / 2}
        = (fun x : Fin 3 → ℝ => |Real.arctan (x 1 / x 0)|) ⁻¹' Set.Iio (δ / 2) := by
      ext x; simp
    rw [this]
    exact MeasurableSet.preimage measurableSet_Iio habs
  have s2 : MeasurableSet {x : Fin 3 → ℝ | 0 < x 0} := by
    have : {x : Fin 3 → ℝ | 0 < x 0} = (fun x : Fin 3 → ℝ => x 0) ⁻¹' Set.Ioi 0 := by
      ext x; simp
    rw [this]
    exact MeasurableSet.preimage measurableSet_Ioi p0
  have s3 : MeasurableSet {x : Fin 3 → ℝ | 0 < (1:ℝ) * Real.arcsin (x 2)} := by
    have : {x : Fin 3 → ℝ | 0 < (1:ℝ) * Real.arcsin (x 2)}
        = (fun x : Fin 3 → ℝ => (1:ℝ) * Real.arcsin (x 2)) ⁻¹' Set.Ioi 0 := by
      ext x; simp
    rw [this]
    exact MeasurableSet.preimage measurableSet_Ioi (measurable_const.mul harcsin)
  have s4 : MeasurableSet {x : Fin 3 → ℝ | (1:ℝ) * Real.arcsin (x 2) < δ} := by
    have : {x : Fin 3 → ℝ | (1:ℝ) * Real.arcsin (x 2) < δ}
        = (fun x : Fin 3 → ℝ => (1:ℝ) * Real.arcsin (x 2)) ⁻¹' Set.Iio δ := by
      ext x; simp
    rw [this]
    exact MeasurableSet.preimage measurableSet_Iio (measurable_const.mul harcsin)
  show MeasurableSet {x : Fin 3 → ℝ |
    |Real.arctan (x 1 / x 0)| < δ / 2 ∧ 0 < x 0 ∧
      0 < (1:ℝ) * Real.arcsin (x 2) ∧ (1:ℝ) * Real.arcsin (x 2) < δ}
  have e : ({x : Fin 3 → ℝ |
      |Real.arctan (x 1 / x 0)| < δ / 2 ∧ 0 < x 0 ∧
        0 < (1:ℝ) * Real.arcsin (x 2) ∧ (1:ℝ) * Real.arcsin (x 2) < δ})
      = {x : Fin 3 → ℝ | |Real.arctan (x 1 / x 0)| < δ / 2} ∩ {x : Fin 3 → ℝ | 0 < x 0}
        ∩ ({x : Fin 3 → ℝ | 0 < (1:ℝ) * Real.arcsin (x 2)}
          ∩ {x : Fin 3 → ℝ | (1:ℝ) * Real.arcsin (x 2) < δ}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [e]
  exact MeasurableSet.inter (MeasurableSet.inter s1 s2) (MeasurableSet.inter s3 s4)

theorem transpose_SO (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    U.transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hU ⊢
  obtain ⟨hU1, hU2⟩ := hU
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := U)).mp hU1
  have hTU : Uᵀ * U = 1 := mul_eq_one_comm.2 hUU
  have hd : U.transpose.det = 1 := by
    rw [Matrix.det_transpose]
    exact hU2
  exact ⟨(Matrix.mem_orthogonalGroup_iff (A := U.transpose)).mpr (by
    have : Uᵀ * (Uᵀ)ᵀ = Uᵀ * U := by rw [Matrix.transpose_transpose]
    rw [this]
    exact hTU), hd⟩

theorem sin_ge_half (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (Real.pi / 2 - δ / 2) (Real.pi / 2 - δ / 4)) :
    (1:ℝ) / 2 ≤ Real.sin θ := by
  have hθlo : Real.pi / 2 - δ / 2 < θ := hθ.1
  have hθhi : θ < Real.pi / 2 - δ / 4 := hθ.2
  have hpi3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hcos : Real.sin θ = Real.cos (Real.pi / 2 - θ) := by
    have h := Real.sin_pi_div_two_sub (Real.pi / 2 - θ)
    rw [show (Real.pi / 2 - (Real.pi / 2 - θ)) = θ by ring] at h
    exact h
  rw [hcos]
  have hxp : 0 < Real.pi / 2 - θ := by
    have : δ / 4 < θ - (Real.pi / 2 - δ / 4) + (Real.pi / 2 - δ / 4) := by linarith
    have : δ / 4 > 0 := by nlinarith [hδ]
    linarith
  have hxle : Real.pi / 2 - θ ≤ 1 / 2 := by
    have : δ / 2 ≤ 1 / 2 := by nlinarith [hδ]
    linarith
  have hcos1 : Real.cos (1 / 2) ≤ Real.cos (Real.pi / 2 - θ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hxp) (by
      have : (1:ℝ) / 2 ≤ Real.pi := by linarith
      linarith) hxle
  have h1 : (1:ℝ) / 2 ≤ Real.pi / 3 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    have : (1:ℝ) / 2 * 3 = 3 / 2 := by ring
    rw [this]
    have hpi3 : (3:ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hcos2 : Real.cos (Real.pi / 3) ≤ Real.cos (1 / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by
      have : (Real.pi / 3) ≤ Real.pi := by
        have hpi : (0:ℝ) < Real.pi := Real.pi_pos
        linarith
      exact this) h1
  have hcos3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  linarith

theorem rot_area (δ : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    δ ^ 2 / 32 ≤ SphereLib.Slepian.regionArea (SphereLib.Slepian.rotCell δ 1 U) := by
  set G : (Fin 3 → ℝ) → ℝ := (SphereLib.Slepian.refCell δ 1).indicator (fun _ => (1 : ℝ)) with hG
  set A : Set ℝ := Set.Ioo (Real.pi / 2 - δ / 2) (Real.pi / 2 - δ / 4) with hA
  set B : Set ℝ := Set.Ioo (δ / 8) (3 * δ / 8) with hB
  have mG : Measurable G := by
    rw [hG]
    exact Measurable.indicator measurable_const (refcell_meas δ)
  have bG : ∀ x, |G x| ≤ 1 := by
    intro x
    rw [hG]
    by_cases hx : x ∈ SphereLib.Slepian.refCell δ 1
    · rw [Set.indicator_of_mem hx (fun _ => (1 : ℝ))]
      norm_num
    · rw [Set.indicator_of_notMem hx (fun _ => (1 : ℝ))]
      norm_num
  have hUtr : U.transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := transpose_SO U hU
  -- the invariance step (SPHROT)
  have hRA : SphereLib.Slepian.regionArea (SphereLib.Slepian.rotCell δ 1 U)
      = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          G (Matrix.mulVec U.transpose (SphereLib.Slepian.toSphere θ φ)) * Real.sin θ := rfl
  have hinv := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.main U.transpose G hUtr mG ⟨1, bG⟩
  -- integrands
  set K1 : ℝ → ℝ → ℝ := (fun θ φ => G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) with hK1
  set KR : ℝ → ℝ → ℝ :=
    (fun θ φ => ((1:ℝ) / 2) * (A.indicator (fun _ => (1 : ℝ)) θ * B.indicator (fun _ => (1 : ℝ)) φ))
    with hKR
  have mK1 : Measurable (fun w : ℝ × ℝ => K1 w.1 w.2) := by
    rw [hK1]
    have h1 : Measurable (fun w : ℝ × ℝ => SphereLib.Slepian.toSphere w.1 w.2) :=
      SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere.measurable
    have h2 : Measurable (fun w : ℝ × ℝ => G (SphereLib.Slepian.toSphere w.1 w.2)) := mG.comp h1
    have h3 : Measurable (fun w : ℝ × ℝ => Real.sin w.1) := by fun_prop
    exact h2.mul h3
  have mKR : Measurable (fun w : ℝ × ℝ => KR w.1 w.2) := by
    rw [hKR]
    have h1 : Measurable (fun w : ℝ × ℝ => (A.indicator (fun _ => (1 : ℝ)) w.1)) :=
      (Measurable.indicator measurable_const (by
        rw [hA]; exact measurableSet_Ioo)).comp measurable_fst
    have h2 : Measurable (fun w : ℝ × ℝ => (B.indicator (fun _ => (1 : ℝ)) w.2)) :=
      (Measurable.indicator measurable_const (by
        rw [hB]; exact measurableSet_Ioo)).comp measurable_snd
    have h3 : Measurable (fun w : ℝ × ℝ => ((1:ℝ) / 2) * (A.indicator (fun _ => (1 : ℝ)) w.1 *
        B.indicator (fun _ => (1 : ℝ)) w.2)) := (measurable_const.mul (h1.mul h2))
    exact h3
  have bK1 : ∀ θ φ, |K1 θ φ| ≤ 1 := by
    intro θ φ
    rw [hK1]
    rw [abs_mul]
    have h1 : |G (SphereLib.Slepian.toSphere θ φ)| ≤ 1 := bG _
    have h2 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    simpa using this
  have bKR : ∀ θ φ, |KR θ φ| ≤ 1 := by
    intro θ φ
    rw [hKR]
    have h1 : 0 ≤ A.indicator (fun _ => (1 : ℝ)) θ * B.indicator (fun _ => (1 : ℝ)) φ :=
      mul_nonneg (Set.indicator_nonneg (fun a _ => zero_le_one) θ)
        (Set.indicator_nonneg (fun a _ => zero_le_one) φ)
    have h2 : A.indicator (fun _ => (1 : ℝ)) θ * B.indicator (fun _ => (1 : ℝ)) φ ≤ 1 := by
      by_cases h : A.indicator (fun _ => (1 : ℝ)) θ = 0
      · rw [h, zero_mul]; norm_num
      · have : A.indicator (fun _ => (1 : ℝ)) θ = 1 := by
          by_cases ha : θ ∈ A
          · rw [Set.indicator_of_mem ha (fun _ => (1 : ℝ))]
          · rw [Set.indicator_of_notMem ha (fun _ => (1 : ℝ))] at h
            exact absurd rfl h
        rw [this, one_mul]
        by_cases hb : φ ∈ B
        · rw [Set.indicator_of_mem hb (fun _ => (1 : ℝ))]
          try norm_num
        · rw [Set.indicator_of_notMem hb (fun _ => (1 : ℝ))]
          try norm_num
    have : |((1:ℝ) / 2) * (A.indicator (fun _ => (1 : ℝ)) θ * B.indicator (fun _ => (1 : ℝ)) φ)|
        = (1 / 2) * (A.indicator (fun _ => (1 : ℝ)) θ * B.indicator (fun _ => (1 : ℝ)) φ) :=
      abs_of_nonneg (mul_nonneg (by norm_num) h1)
    rw [this]
    nlinarith
  -- convert the 2-fold integrals to product integrals over the box
  set μ : MeasureTheory.Measure (ℝ × ℝ) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM with hμ
  have iK1 : MeasureTheory.Integrable (fun w : ℝ × ℝ => K1 w.1 w.2) μ := by
    rw [hμ]
    exact SphereLib.Internal.Crossing.ComplementCrossingBound.comp_box2
      (fun θ φ => K1 θ φ) (by
        show Measurable (Function.uncurry fun θ φ => K1 θ φ)
        have : (Function.uncurry fun (θ φ : ℝ) => K1 θ φ)
            = (fun w : ℝ × ℝ => K1 w.1 w.2) := by funext w; rfl
        rw [this]; exact mK1) 1 bK1
  have iKR : MeasureTheory.Integrable (fun w : ℝ × ℝ => KR w.1 w.2) μ := by
    rw [hμ]
    exact SphereLib.Internal.Crossing.ComplementCrossingBound.comp_box2
      (fun θ φ => KR θ φ) (by
        show Measurable (Function.uncurry fun θ φ => KR θ φ)
        have : (Function.uncurry fun (θ φ : ℝ) => KR θ φ)
            = (fun w : ℝ × ℝ => KR w.1 w.2) := by funext w; rfl
        rw [this]; exact mKR) 1 bKR
  have eK1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), K1 θ φ)
      = ∫ w : ℝ × ℝ, K1 w.1 w.2 ∂μ := by
    rw [← SphereLib.Internal.Crossing.ComplementCrossingBound.comp_outer2
      (fun w : ℝ × ℝ => K1 w.1 w.2) iK1]
  have eKR : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), KR θ φ)
      = ∫ w : ℝ × ℝ, KR w.1 w.2 ∂μ := by
    rw [← SphereLib.Internal.Crossing.ComplementCrossingBound.comp_outer2
      (fun w : ℝ × ℝ => KR w.1 w.2) iKR]
  -- pointwise comparison on the box
  have hae : (fun w : ℝ × ℝ => KR w.1 w.2) ≤ᵐ[μ] (fun w : ℝ × ℝ => K1 w.1 w.2) := by
    rw [hμ]
    have hconv : (SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM : MeasureTheory.Measure (ℝ × ℝ))
        = MeasureTheory.Measure.prod (MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi))
          (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := rfl
    rw [hconv, MeasureTheory.Measure.prod_restrict (Set.Ioc 0 Real.pi) (Set.Ioc 0 (2 * Real.pi))]
    refine MeasureTheory.ae_restrict_of_forall_mem
      (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc) ?_
    intro w hw
    have hw1 := Set.mem_prod.mp hw
    have hθ0 : 0 < w.1 := hw1.1.1
    have hθπ : w.1 ≤ Real.pi := hw1.1.2
    have hsθ : 0 ≤ Real.sin w.1 :=
      Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hθ0, hθπ⟩
    have hθA' : w.1 ∈ Set.Ioo (Real.pi / 2 - δ / 2) (Real.pi / 2 - δ / 4) →
        w.1 ∈ Set.Ioo (Real.pi / 2 - δ / 2) (Real.pi / 2) := by
      intro hx
      refine ⟨hx.1, ?_⟩
      have h1 : w.1 < Real.pi / 2 - δ / 4 := hx.2
      have h2 : (0:ℝ) < δ / 4 := by nlinarith [hδ]
      linarith
    by_cases hmem : w.1 ∈ A ∧ w.2 ∈ B
    · have hθX : w.1 ∈ Set.Ioo (Real.pi / 2 - δ / 2) (Real.pi / 2 - δ / 4) := by
        rw [← hA]; exact hmem.1
      have hφX : w.2 ∈ Set.Ioo (δ / 8) (3 * δ / 8) := by
        rw [← hB]; exact hmem.2
      have hθA : w.1 ∈ Set.Ioo (Real.pi / 2 - δ / 2) (Real.pi / 2) := hθA' hθX
      have hφB : w.2 ∈ Set.Ioo 0 (δ / 2) := by
        have hφlo : (δ / 8 : ℝ) < w.2 := hφX.1
        have hφhi : w.2 < 3 * δ / 8 := hφX.2
        have hpos : (0:ℝ) < δ / 8 := by nlinarith [hδ]
        have hq : (3:ℝ) * δ / 8 < δ / 2 := by nlinarith [hδ]
        exact ⟨by linarith, by linarith⟩
      have hinc : SphereLib.Slepian.toSphere w.1 w.2 ∈ SphereLib.Slepian.refCell δ 1 :=
        refcell_mem δ hδ hδ1 w.1 w.2 hθA hφB
      have hG1 : G (SphereLib.Slepian.toSphere w.1 w.2) = 1 := by
        rw [hG]
        exact Set.indicator_of_mem hinc (fun _ => (1 : ℝ))
      have hsin : (1:ℝ) / 2 ≤ Real.sin w.1 := sin_ge_half δ hδ hδ1 w.1 hθX
      have hR : KR w.1 w.2 = 1 / 2 := by
        show ((1:ℝ) / 2) * (A.indicator (fun _ => (1 : ℝ)) w.1 * B.indicator (fun _ => (1 : ℝ)) w.2) = 1 / 2
        rw [Set.indicator_of_mem hmem.1 (fun _ => (1 : ℝ)),
          Set.indicator_of_mem hmem.2 (fun _ => (1 : ℝ))]
        norm_num
      show KR w.1 w.2 ≤ K1 w.1 w.2
      rw [hR]
      show ((1:ℝ) / 2) ≤ G (SphereLib.Slepian.toSphere w.1 w.2) * Real.sin w.1
      rw [hG1]
      linarith
    · have hR : KR w.1 w.2 = 0 := by
        show ((1:ℝ) / 2) * (A.indicator (fun _ => (1 : ℝ)) w.1 * B.indicator (fun _ => (1 : ℝ)) w.2) = 0
        have : A.indicator (fun _ => (1 : ℝ)) w.1 * B.indicator (fun _ => (1 : ℝ)) w.2 = 0 := by
          by_cases ha : w.1 ∈ A
          · have hb : w.2 ∉ B := by
              intro hb
              exact hmem ⟨ha, hb⟩
            rw [Set.indicator_of_notMem hb (fun _ => (1 : ℝ)), mul_zero]
          · rw [Set.indicator_of_notMem ha (fun _ => (1 : ℝ)), zero_mul]
        rw [this, mul_zero]
      show KR w.1 w.2 ≤ K1 w.1 w.2
      rw [hR, hK1]
      have hnn : 0 ≤ G (SphereLib.Slepian.toSphere w.1 w.2) * Real.sin w.1 :=
        mul_nonneg (by
          rw [hG]
          exact Set.indicator_nonneg (fun a _ => zero_le_one) _) hsθ
      linarith
  have mono : (∫ w : ℝ × ℝ, KR w.1 w.2 ∂μ) ≤ ∫ w : ℝ × ℝ, K1 w.1 w.2 ∂μ :=
    MeasureTheory.integral_mono_ae iKR iK1 hae
  -- the rectangle integral
  have mA : MeasurableSet A := by rw [hA]; exact measurableSet_Ioo
  have mB : MeasurableSet B := by rw [hB]; exact measurableSet_Ioo
  have hsubA : A ⊆ Set.Ioc 0 Real.pi := by
    rw [hA]
    intro x hx
    have hxlo : Real.pi / 2 - δ / 2 < x := hx.1
    have hxhi : x < Real.pi / 2 - δ / 4 := hx.2
    refine ⟨?_, ?_⟩
    · have h1 : (0:ℝ) < Real.pi / 2 - δ / 2 := by
        have h2 : δ / 2 ≤ 1 / 2 := by nlinarith [hδ]
        have h3 : (1:ℝ) / 2 < Real.pi / 2 := by
          have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
          linarith
        linarith
      linarith
    · have h3 : (0:ℝ) < δ / 4 := by nlinarith [hδ]
      have h2 : Real.pi / 2 < Real.pi := by
        have hpi : (0:ℝ) < Real.pi := Real.pi_pos
        linarith
      linarith
  have hsubB : B ⊆ Set.Ioc 0 (2 * Real.pi) := by
    rw [hB]
    intro x hx
    have hxlo : (δ / 8 : ℝ) < x := hx.1
    have hxhi : x < 3 * δ / 8 := hx.2
    refine ⟨?_, ?_⟩
    · have h1 : (0:ℝ) < δ / 8 := by nlinarith [hδ]
      linarith
    · have h2 : (3:ℝ) * δ / 8 ≤ 3 / 8 := by nlinarith [hδ]
      have h3 : (3:ℝ) / 8 < 2 * Real.pi := by
        have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
        nlinarith
      linarith
  have hlenA : (MeasureTheory.volume A).toReal = δ / 4 := by
    rw [hA, Real.volume_Ioo]
    have h1 : (Real.pi / 2 - δ / 4) - (Real.pi / 2 - δ / 2) = δ / 4 := by ring
    rw [h1]
    have h2 : 0 ≤ δ / 4 := by nlinarith [hδ]
    exact ENNReal.toReal_ofReal h2
  have hlenB : (MeasureTheory.volume B).toReal = δ / 4 := by
    rw [hB, Real.volume_Ioo]
    have h1 : (3 * δ / 8) - (δ / 8) = δ / 4 := by ring
    rw [h1]
    have h2 : 0 ≤ δ / 4 := by nlinarith [hδ]
    exact ENNReal.toReal_ofReal h2
  have hrect : (∫ w : ℝ × ℝ, KR w.1 w.2 ∂μ) = δ ^ 2 / 32 := by
    rw [hKR, hμ]
    have hconv : (SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM : MeasureTheory.Measure (ℝ × ℝ))
        = MeasureTheory.Measure.prod (MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi))
          (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := rfl
    rw [hconv]
    have hs : (fun w : ℝ × ℝ => ((1:ℝ) / 2) *
        (A.indicator (fun _ => (1 : ℝ)) w.1 * B.indicator (fun _ => (1 : ℝ)) w.2))
        = (fun w : ℝ × ℝ => (((1:ℝ) / 2) * A.indicator (fun _ => (1 : ℝ)) w.1) *
            B.indicator (fun _ => (1 : ℝ)) w.2) := by
      funext w
      ring
    rw [hs]
    rw [MeasureTheory.integral_prod_mul
      (fun x => ((1:ℝ) / 2) * A.indicator (fun _ => (1 : ℝ)) x)
      (fun y => B.indicator (fun _ => (1 : ℝ)) y)]
    have hAint : (∫ x : ℝ, ((1:ℝ) / 2) * A.indicator (fun _ => (1 : ℝ)) x
        ∂(MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi))) = δ / 8 := by
      rw [MeasureTheory.integral_const_mul]
      have hi : (∫ x : ℝ, A.indicator (fun _ => (1 : ℝ)) x
          ∂(MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)))
          = ((MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)).real A) := by
        rw [MeasureTheory.integral_indicator mA, MeasureTheory.setIntegral_const (1:ℝ)]
        simp
      rw [hi]
      have h3 : ((MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)).real A)
          = (MeasureTheory.volume A).toReal := by
        show (MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi) A).toReal
          = (MeasureTheory.volume A).toReal
        rw [MeasureTheory.Measure.restrict_apply mA, Set.inter_eq_left.mpr hsubA]
      rw [h3, hlenA]
      have h4 : (1:ℝ) / 2 * (δ / 4) = δ / 8 := by ring
      rw [h4]
    have hBint : (∫ y : ℝ, B.indicator (fun _ => (1 : ℝ)) y
        ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))) = δ / 4 := by
      have hi : (∫ y : ℝ, B.indicator (fun _ => (1 : ℝ)) y
          ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))))
          = ((MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))).real B) := by
        rw [MeasureTheory.integral_indicator mB, MeasureTheory.setIntegral_const (1:ℝ)]
        simp
      rw [hi]
      have h3 : ((MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))).real B)
          = (MeasureTheory.volume B).toReal := by
        show (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)) B).toReal
          = (MeasureTheory.volume B).toReal
        rw [MeasureTheory.Measure.restrict_apply mB, Set.inter_eq_left.mpr hsubB]
      rw [h3, hlenB]
    rw [hAint, hBint]
    have h5 : (δ / 8 : ℝ) * (δ / 4) = δ ^ 2 / 32 := by ring
    rw [h5]
  -- assemble
  have hgoal2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), KR θ φ)
      ≤ (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), K1 θ φ) := by
    rw [eKR, eK1]
    exact mono
  have hfinal : δ ^ 2 / 32 ≤ (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), K1 θ φ) := by
    rw [← hrect, ← eKR]
    exact hgoal2
  rw [hRA, hinv]
  show δ ^ 2 / 32 ≤ (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), K1 θ φ)
  exact hfinal

abbrev UCPt := ℝ × ℝ
abbrev UCVec := Fin 3 → ℝ

noncomputable def ucDist (p q : UCPt) : ℝ :=
  SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2

noncomputable def ucVec (p : UCPt) : UCVec := SphereLib.Slepian.toSphere p.1 p.2

noncomputable def ucChord (p q : UCPt) : ℝ :=
  dist (WithLp.toLp 2 (ucVec p) : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (ucVec q))

theorem uc_unit (p : UCPt) : (∑ i : Fin 3, ucVec p i ^ 2) = 1 := by
  simp [Fin.sum_univ_three, ucVec, SphereLib.Slepian.toSphere]
  nlinarith [Real.sin_sq_add_cos_sq p.1,
    congrArg (fun z : ℝ => Real.sin p.1 ^ 2 * z) (Real.sin_sq_add_cos_sq p.2)]

theorem uc_norm_sq (x : UCVec) : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
    ∑ i : Fin 3, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

theorem uc_chord_sq (p q : UCPt) : ucChord p q ^ 2 = 2 - 2 * Real.cos (ucDist p q) := by
  unfold ucChord
  rw [dist_eq_norm]
  change ‖(WithLp.toLp 2 (ucVec p - ucVec q) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = _
  rw [uc_norm_sq]
  have h := SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_dot p.1 p.2 q.1 q.2
  have hc := SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_cos_sphereDist p.1 p.2 q.1 q.2
  change Real.cos (ucDist p q) = _ at hc
  rw [hc, ← h]
  have hp := uc_unit p
  have hq := uc_unit q
  change _ = 2 - 2 * (ucVec p ⬝ᵥ ucVec q)
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hp hq ⊢
  linear_combination hp + hq

theorem uc_chord_bounds (p q : UCPt) : ucChord p q ≤ ucDist p q ∧ ucDist p q ≤ 2 * ucChord p q := by
  have h0 : 0 ≤ ucDist p q := Real.arccos_nonneg _
  have hπ : ucDist p q ≤ Real.pi := Real.arccos_le_pi _
  have hs : 0 ≤ Real.sin (ucDist p q / 2) := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc0 : 0 ≤ ucChord p q := dist_nonneg
  have he : ucChord p q = 2 * Real.sin (ucDist p q / 2) := by
    apply (sq_eq_sq₀ hc0 (by positivity)).mp
    rw [uc_chord_sq]
    conv_lhs => rw [← show 2 * (ucDist p q / 2) = ucDist p q by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (ucDist p q / 2)]
  rw [he]
  constructor
  · have h := Real.sin_le (show 0 ≤ ucDist p q / 2 by linarith)
    linarith
  · have h := Real.mul_le_sin (x := ucDist p q / 2) (by linarith) (by linarith)
    have h' : ucDist p q ≤ Real.sin (ucDist p q / 2) * Real.pi := by
      calc
        ucDist p q = (2 / Real.pi * (ucDist p q / 2)) * Real.pi := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h Real.pi_pos.le
    nlinarith [mul_nonneg hs (sub_nonneg.mpr Real.pi_lt_four.le)]

theorem uc_ref_norm (δ s : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : s = 1 ∨ s = -1)
    (x : UCVec) (hx : x ∈ SphereLib.Slepian.refCell δ s) (hn : (∑ i : Fin 3, x i ^ 2) = 1) :
    ‖(WithLp.toLp 2 (x - ![1,0,0]) : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 * δ := by
  change |Real.arctan (x 1 / x 0)| < δ / 2 ∧ 0 < x 0 ∧
    0 < s * Real.arcsin (x 2) ∧ s * Real.arcsin (x 2) < δ at hx
  obtain ⟨ha, hx0, hl, hu⟩ := hx
  simp only [Fin.sum_univ_three] at hn
  have h0le : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2mem : x 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h2 : |x 2| ≤ δ := by
    rw [← Real.sin_arcsin' h2mem]
    apply Real.abs_sin_le_abs.trans
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hl hu <;> rw [abs_le] <;> constructor <;> linarith
  set a := Real.arctan (x 1 / x 0) with ea
  have hapi : |a| ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hc : 1 / 2 ≤ Real.cos a := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a)
      (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hapi
    simpa only [Real.cos_abs, Real.cos_pi_div_three] using h
  have hc0 : 0 < Real.cos a := by linarith
  have he : x 1 = Real.tan a * x 0 := by rw [ea, Real.tan_arctan, div_mul_cancel₀ _ hx0.ne']
  have ht : |Real.tan a| ≤ δ := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    nlinarith [Real.abs_sin_le_abs (x := a), mul_nonneg hδ.le (sub_nonneg.mpr hc)]
  have h1 : |x 1| ≤ δ := by
    rw [he, abs_mul, abs_of_pos hx0]
    simpa using mul_le_mul ht h0le hx0.le hδ.le
  have h1sq := (sq_le_sq).2 (h1.trans (le_abs_self δ))
  have h2sq := (sq_le_sq).2 (h2.trans (le_abs_self δ))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [uc_norm_sq]
  simp only [Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, sub_zero]
  simp only [Matrix.head_cons, Matrix.tail_cons, sub_zero]
  nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h0le)]

theorem uc_rot_close (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p q : UCPt) (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hp : p ∈ SphereLib.Slepian.rotCell δ s U) (hq : q ∈ SphereLib.Slepian.rotCell δ t U) :
    ucChord p q ≤ 4 * δ := by
  have hU' : U.transpose.transpose * U.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff (A := U)).mp ((Matrix.mem_specialOrthogonalGroup_iff (A := U)).mp hU).1
  obtain ⟨R, hR⟩ := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_iso U.transpose hU'
  have he (z : UCPt) : R (WithLp.toLp 2 (ucVec z)) = WithLp.toLp 2 (U.transpose *ᵥ ucVec z) := by
    apply (WithLp.equiv 2 UCVec).injective
    exact hR (ucVec z)
  have hb (z : UCPt) (v : ℝ) (hv : v = 1 ∨ v = -1)
      (hz : z ∈ SphereLib.Slepian.rotCell δ v U) :
      dist (R (WithLp.toLp 2 (ucVec z))) (WithLp.toLp 2 (![1,0,0] : UCVec)) ≤ 2 * δ := by
    rw [he, dist_eq_norm]
    apply uc_ref_norm δ v hδ hδ1 hv _ hz
    rw [SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_dot U.transpose hU']
    exact uc_unit z
  have h := dist_triangle (R (WithLp.toLp 2 (ucVec p))) (WithLp.toLp 2 (![1,0,0] : UCVec))
    (R (WithLp.toLp 2 (ucVec q)))
  rw [R.dist_map, dist_comm (WithLp.toLp 2 (![1,0,0] : UCVec))] at h
  change ucChord p q ≤ _ at h
  linarith [hb p s hs hp, hb q t ht hq]

-- partial result for UNIONCELLS_whole: the far-pair part of the discarded-pair budget.
-- Statement: scratch/far_stmt.lean (my own formulation of this step).

theorem far_pt (ρ : ℝ) (g : ℝ → ℝ) (hg0 : ∀ u, 0 ≤ g u) (hρ : 0 < ρ) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    ((Set.Ici (ρ / 5)).indicator (fun u => g u) u) * u * Real.sin u ≤
      (5 / ρ) * (g u * u ^ 2 * Real.sin u) := by
  have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_mem_Icc hu
  have hu0 : 0 ≤ u := hu.1
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  by_cases h : u ∈ Set.Ici (ρ / 5)
  · rw [Set.indicator_of_mem h (fun u => g u)]
    have hpos : 0 ≤ 5 / ρ := by positivity
    have hone : (1:ℝ) ≤ (5 / ρ) * u := by
      have h1 : (5 / ρ) * (ρ / 5) = (1:ℝ) := by field_simp [hρ0]
      have h2 : (5 / ρ) * (ρ / 5) ≤ (5 / ρ) * u := mul_le_mul_of_nonneg_left h hpos
      rw [h1] at h2
      exact h2
    have key : 0 ≤ g u * u * Real.sin u * ((5 / ρ) * u - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hg0 u) hu0) hs) (sub_nonneg.mpr hone)
    have hre : g u * u * Real.sin u * ((5 / ρ) * u - 1) =
        (5 / ρ) * (g u * u ^ 2 * Real.sin u) - g u * u * Real.sin u := by ring
    linarith
  · rw [Set.indicator_of_notMem h (fun u => g u)]
    have hre : (0:ℝ) * u * Real.sin u = 0 := by ring
    rw [hre]
    have : 0 ≤ (5 / ρ) * (g u * u ^ 2 * Real.sin u) :=
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hg0 u) (sq_nonneg u)) hs)
    linarith

theorem uc_far (Ω₁ Ω₂ : Set (ℝ × ℝ)) (P₁ P₂ ρ : ℝ) (g : ℝ → ℝ) :
    MeasurableSet Ω₁ → MeasurableSet Ω₂ → 0 < ρ → 0 ≤ P₁ → 0 ≤ P₂ →
    Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
    SphereLib.Slepian.crossingBound Ω₁ P₁ → SphereLib.Slepian.crossingBound Ω₂ P₂ →
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        (Ω₁ ∪ Ω₂).indicator (fun _ => (1 : ℝ)) (θ, φ) *
          (1 - (Ω₁ ∪ Ω₂).indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          ((Set.Ici (ρ / 5)).indicator (fun u => g u) (SphereLib.Slepian.sphereDist θ φ θ' φ')) *
          Real.sin θ * Real.sin θ') ≤
      20 * (P₁ + P₂) / ρ * (∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) := by
  intro hΩ₁ hΩ₂ hρ hP₁ hP₂ hgM hg0 hgB cb₁ cb₂
  obtain ⟨B, hBg⟩ := hgB
  have hBpos : 0 ≤ B := le_trans (hg0 0) (hBg 0)
  set G : ℝ → ℝ := (Set.Ici (ρ / 5)).indicator (fun u => g u) with hG
  have gM : Measurable G := by
    rw [hG]
    exact Measurable.indicator hgM measurableSet_Ici
  have g0 : ∀ u, 0 ≤ G u := by
    intro u
    rw [hG]
    exact Set.indicator_nonneg (fun u _ => hg0 u) u
  have gB : ∀ u, G u ≤ B := by
    intro u
    by_cases hu : u ∈ Set.Ici (ρ / 5)
    · rw [hG, Set.indicator_of_mem hu (fun u => g u)]
      exact hBg u
    · rw [hG, Set.indicator_of_notMem hu (fun u => g u)]
      exact le_trans (hg0 0) (hBg 0)
  have cbU : SphereLib.Slepian.crossingBound (Ω₁ ∪ Ω₂) (P₁ + P₂) :=
    SphereLib.Internal.Region.UnionCrossingBound.main Ω₁ Ω₂ P₁ P₂ hΩ₁ hΩ₂ cb₁ cb₂
  have key := cbU G gM g0 ⟨B, gB⟩
  -- interval integrability of the two radial integrands
  have smg : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => G u * u * Real.sin u)
      (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) Real.pi)) := by
    have h1 : Measurable (fun u : ℝ => G u) := gM
    have h2 : Measurable (fun u : ℝ => u) := by fun_prop
    have h3 : Measurable (fun u : ℝ => Real.sin u) := by fun_prop
    have heq2 : (fun u : ℝ => G u * u) = (fun u : ℝ => G u) * (fun u : ℝ => u) := by
      funext u; rfl
    have heq : (fun u : ℝ => G u * u * Real.sin u)
        = (fun u : ℝ => G u * u) * (fun u : ℝ => Real.sin u) := by funext u; rfl
    rw [heq, heq2]
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  have ii1 : IntervalIntegrable (fun u => G u * u * Real.sin u) MeasureTheory.volume
      (0 : ℝ) Real.pi :=
    SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.ii_of_bdd Real.pi_pos.le smg
      (M := |B| * Real.pi) (by
        intro x hx
        rw [Real.norm_eq_abs]
        have hx0 : 0 ≤ x := le_of_lt hx.1
        have hxπ : x ≤ Real.pi := hx.2
        have hGx : |G x| ≤ |B| := by
          have h1 : 0 ≤ G x := g0 x
          have h2 : G x ≤ B := gB x
          rw [abs_of_nonneg h1, abs_of_nonneg (le_trans (hg0 0) (hBg 0))]
          exact h2
        have hxs : |x * Real.sin x| ≤ Real.pi := by
          rw [abs_mul]
          have e1 : |x| = x := abs_of_nonneg hx0
          rw [e1]
          have h2 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
          have h3 : x * |Real.sin x| ≤ Real.pi * 1 :=
            mul_le_mul hxπ h2 (abs_nonneg (Real.sin x)) (le_of_lt Real.pi_pos)
          simpa using h3
        have h5 : |G x * x * Real.sin x| = |G x| * |x * Real.sin x| := by
          rw [mul_assoc, abs_mul]
        rw [h5]
        have := mul_le_mul_of_nonneg_left hxs (abs_nonneg (G x))
        have h6 : |G x| * Real.pi ≤ |B| * Real.pi :=
          mul_le_mul_of_nonneg_right hGx (by positivity)
        nlinarith)
  have smg2 : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => g u * u ^ 2 * Real.sin u)
      (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) Real.pi)) := by
    have h1 : Measurable (fun u : ℝ => g u) := hgM
    have h2 : Measurable (fun u : ℝ => u ^ 2) := by fun_prop
    have h3 : Measurable (fun u : ℝ => Real.sin u) := by fun_prop
    have heq2 : (fun u : ℝ => g u * u ^ 2) = (fun u : ℝ => g u) * (fun u : ℝ => u ^ 2) := by
      funext u; rfl
    have heq : (fun u : ℝ => g u * u ^ 2 * Real.sin u)
        = (fun u : ℝ => g u * u ^ 2) * (fun u : ℝ => Real.sin u) := by funext u; rfl
    rw [heq, heq2]
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  have ii2 : IntervalIntegrable (fun u => g u * u ^ 2 * Real.sin u) MeasureTheory.volume
      (0 : ℝ) Real.pi :=
    SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.ii_of_bdd Real.pi_pos.le smg2
      (M := |B| * Real.pi ^ 2) (by
        intro x hx
        rw [Real.norm_eq_abs]
        have hx0 : 0 ≤ x := le_of_lt hx.1
        have hxπ : x ≤ Real.pi := hx.2
        have hGx : |g x| ≤ |B| := by
          have h1 : 0 ≤ g x := hg0 x
          have h2 : g x ≤ B := hBg x
          rw [abs_of_nonneg h1, abs_of_nonneg (le_trans (hg0 0) (hBg 0))]
          exact h2
        have hxs : |x ^ 2 * Real.sin x| ≤ Real.pi ^ 2 := by
          rw [abs_mul]
          have e1 : |x ^ 2| = x ^ 2 := abs_of_nonneg (sq_nonneg x)
          rw [e1]
          have h2 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
          have h3 : x ^ 2 * |Real.sin x| ≤ Real.pi ^ 2 * 1 := by
            have hx2 : x ^ 2 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_pos]
            exact mul_le_mul hx2 h2 (abs_nonneg (Real.sin x)) (by positivity)
          simpa using h3
        have h5 : |g x * x ^ 2 * Real.sin x| = |g x| * |x ^ 2 * Real.sin x| := by
          rw [mul_assoc, abs_mul]
        rw [h5]
        have := mul_le_mul_of_nonneg_left hxs (abs_nonneg (g x))
        have h6 : |g x| * Real.pi ^ 2 ≤ |B| * Real.pi ^ 2 :=
          mul_le_mul_of_nonneg_right hGx (by positivity)
        nlinarith)
  have ii2c : IntervalIntegrable (fun u => (5 / ρ) * (g u * u ^ 2 * Real.sin u))
      MeasureTheory.volume (0 : ℝ) Real.pi :=
    IntervalIntegrable.const_mul ii2 (5 / ρ)
  -- pointwise comparison of the radial integrands
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) Real.pi,
      G u * u * Real.sin u ≤ (5 / ρ) * (g u * u ^ 2 * Real.sin u) := by
    intro u hu
    have := far_pt ρ g hg0 hρ u hu
    rw [hG]
    exact this
  have mono : (∫ u in (0 : ℝ)..Real.pi, G u * u * Real.sin u) ≤
      ∫ u in (0 : ℝ)..Real.pi, (5 / ρ) * (g u * u ^ 2 * Real.sin u) :=
    intervalIntegral.integral_mono_on Real.pi_pos.le ii1 ii2c hpt
  have hconst : (∫ u in (0 : ℝ)..Real.pi, (5 / ρ) * (g u * u ^ 2 * Real.sin u)) =
      (5 / ρ) * (∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) :=
    intervalIntegral.integral_const_mul (5 / ρ) (fun u => g u * u ^ 2 * Real.sin u)
  have hnn : 0 ≤ 4 * (P₁ + P₂) := by nlinarith
  have hmono' : 4 * (P₁ + P₂) * (∫ u in (0 : ℝ)..Real.pi, G u * u * Real.sin u) ≤
      4 * (P₁ + P₂) * ((5 / ρ) * (∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u)) :=
    mul_le_mul_of_nonneg_left (le_trans mono (le_of_eq hconst)) hnn
  have h3 : 4 * (P₁ + P₂) * (5 / ρ) = 20 * (P₁ + P₂) / ρ := by
    field_simp [ne_of_gt hρ]
    ring
  have h12 : 4 * (P₁ + P₂) * ((5 / ρ) * (∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u)) =
      20 * (P₁ + P₂) / ρ * (∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) := by
    rw [← mul_assoc, h3]
  exact le_trans key (le_trans hmono' (le_of_eq h12))
noncomputable def ucN (Ω : Set UCPt) (r : ℝ) : Set UCPt :=
  {p | ∃ q ∈ Ω, ucChord p q < r}

theorem uc_N_meas (Ω : Set UCPt) (r : ℝ) : MeasurableSet (ucN Ω r) := by
  apply IsOpen.measurableSet
  have e : ucN Ω r = ⋃ q : Ω, {p : UCPt | ucChord p q.val < r} := by
    ext p
    simp [ucN]
  rw [e]
  apply isOpen_iUnion
  intro q
  have hc : Continuous (fun p : UCPt => (WithLp.toLp 2 (ucVec p) : EuclideanSpace ℝ (Fin 3))) :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 => ℝ)).comp
      SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere
  exact isOpen_lt (hc.dist continuous_const) continuous_const

theorem uc_N_self {Ω : Set UCPt} {r : ℝ} (hr : 0 < r) : Ω ⊆ ucN Ω r := by
  intro p hp
  exact ⟨p, hp, by simpa [ucChord] using hr⟩

theorem uc_N_disjoint {Ω₁ Ω₂ : Set UCPt} {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ p ∈ Ω₁, ∀ q ∈ Ω₂, ρ ≤ ucDist p q) :
    Disjoint (ucN Ω₁ (ρ/5)) (ucN Ω₂ (ρ/5)) := by
  refine Set.disjoint_left.mpr ?_
  intro p hp₁ hp₂
  obtain ⟨q, hq, hqp⟩ := hp₁
  obtain ⟨z, hz, hzp⟩ := hp₂
  have ht : ucChord q z ≤ ucChord p q + ucChord p z := by
    unfold ucChord
    rw [dist_comm _ (WithLp.toLp 2 (ucVec q))]
    exact dist_triangle _ _ _
  linarith [hsep q hq z hz, (uc_chord_bounds q z).2]

theorem uc_area_nonneg (A : Set UCPt) : 0 ≤ SphereLib.Slepian.regionArea A :=
  SphereLib.Internal.Region.MaskedTraceMomentBound.mt_area_nonneg A

theorem uc_area_mono {A B : Set UCPt} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A ⊆ B) : SphereLib.Slepian.regionArea A ≤ SphereLib.Slepian.regionArea B := by
  have hE : A ∪ (B \ A) = B := by ext p; specialize @h p; simp; tauto
  have hD : Disjoint A (B \ A) := Set.disjoint_left.mpr (fun _ hp hq => hq.2 hp)
  have he : SphereLib.Slepian.regionArea (A ∪ (B \ A)) =
      SphereLib.Slepian.regionArea A + SphereLib.Slepian.regionArea (B \ A) :=
    SphereLib.Internal.Region.MaskedTraceMomentBound.mt_area_add A (B \ A) hA (hB.diff hA) hD
  rw [hE] at he
  linarith [uc_area_nonneg (B \ A)]

theorem uc_rot_meas (δ s : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    MeasurableSet (SphereLib.Slepian.rotCell δ s U) := by
  have hc (i : Fin 3) : Continuous (fun p : UCPt => (U.transpose *ᵥ ucVec p) i) := by
    unfold Matrix.mulVec dotProduct
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul
      ((continuous_apply j).comp SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere))
  have m0 := (hc 0).measurable
  have m1 := (hc 1).measurable
  have m2 := (hc 2).measurable
  have ma := (Real.continuous_arctan.measurable.comp (m1.div m0)).abs
  have mb := measurable_const.mul (Real.continuous_arcsin.measurable.comp m2) (f := fun _ : UCPt => s)
  exact (measurableSet_lt ma measurable_const).inter
    ((measurableSet_lt measurable_const m0).inter
      ((measurableSet_lt measurable_const mb).inter (measurableSet_lt mb measurable_const)))

theorem uc_mask_restrict {A R N : Set UCPt} (h : R ⊆ N) :
    symmDiff (A ∩ N) R ⊆ symmDiff A R := by
  intro p hp
  specialize @h p
  simp [symmDiff_def] at hp ⊢
  tauto

theorem uc_inter_region {Ω Ω' A N : Set UCPt} (h : ∀ p ∈ N, p ∈ Ω' ↔ p ∈ Ω) :
    Ω' ∩ (A ∩ N) = (Ω ∩ A) ∩ N := by
  ext p
  simp only [Set.mem_inter_iff]
  by_cases hp : p ∈ N
  · simp [hp, h p hp]
  · simp [hp] 

theorem uc_local_mask {Ω Ω' A : Set UCPt} {r δ E : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 4 * δ < r) (hE : E < δ ^ 2 / 32)
    (hΩ : MeasurableSet Ω) (hA : MeasurableSet A)
    (hagree : ∀ p ∈ ucN Ω r, p ∈ Ω' ↔ p ∈ Ω)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hm : SphereLib.Slepian.regionArea (symmDiff (Ω ∩ A) (SphereLib.Slepian.rotCell δ 1 U)) +
      SphereLib.Slepian.regionArea (symmDiff (Ωᶜ ∩ A) (SphereLib.Slepian.rotCell δ (-1) U)) ≤ E) :
    SphereLib.Slepian.regionArea (symmDiff (Ω' ∩ (A ∩ ucN Ω r)) (SphereLib.Slepian.rotCell δ 1 U)) +
      SphereLib.Slepian.regionArea (symmDiff (Ω'ᶜ ∩ (A ∩ ucN Ω r)) (SphereLib.Slepian.rotCell δ (-1) U)) ≤ E := by
  have hhit : ∃ q ∈ SphereLib.Slepian.rotCell δ 1 U, q ∈ Ω ∩ A := by
    by_contra! h
    have hsub : SphereLib.Slepian.rotCell δ 1 U ⊆ symmDiff (Ω ∩ A) (SphereLib.Slepian.rotCell δ 1 U) := by
      intro q hq
      exact Or.inr ⟨hq, h q hq⟩
    have hR := uc_rot_meas δ 1 U
    have hh := uc_area_mono hR ((hΩ.inter hA).symmDiff hR) hsub
    linarith [rot_area δ U hδ hδ1 hU,
      uc_area_nonneg (symmDiff (Ωᶜ ∩ A) (SphereLib.Slepian.rotCell δ (-1) U))]
  obtain ⟨q, hq, hqΩ, _⟩ := hhit
  have hsub (s : ℝ) (hs : s = 1 ∨ s = -1) : SphereLib.Slepian.rotCell δ s U ⊆ ucN Ω r := by
    intro p hp
    exact ⟨q, hqΩ, (uc_rot_close δ hδ hδ1 U hU p q s 1 hs (Or.inl rfl) hp hq).trans_lt hr⟩
  have hmN := uc_N_meas Ω r
  have cmp (B : Set UCPt) (hB : MeasurableSet B) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      SphereLib.Slepian.regionArea (symmDiff (B ∩ ucN Ω r) (SphereLib.Slepian.rotCell δ s U)) ≤
        SphereLib.Slepian.regionArea (symmDiff B (SphereLib.Slepian.rotCell δ s U)) :=
    uc_area_mono ((hB.inter hmN).symmDiff (uc_rot_meas δ s U))
      (hB.symmDiff (uc_rot_meas δ s U)) (uc_mask_restrict (hsub s hs))
  rw [uc_inter_region hagree, uc_inter_region (Ω := Ωᶜ) (fun p hp => not_congr (hagree p hp))]
  exact (add_le_add (cmp _ (hΩ.inter hA) 1 (Or.inl rfl))
    (cmp _ (hΩ.compl.inter hA) (-1) (Or.inr rfl))).trans hm
noncomputable def ucJoin {α : Type} {m n : ℕ} (A : Fin m → α) (B : Fin n → α) :
    Fin (m+n) → α := fun i => Sum.elim A B (finSumFinEquiv.symm i)

theorem uc_join_left {α : Type} {m n : ℕ} (A : Fin m → α) (B : Fin n → α) (i : Fin m) :
    ucJoin A B (finSumFinEquiv (Sum.inl i)) = A i := by simp [ucJoin]

theorem uc_join_right {α : Type} {m n : ℕ} (A : Fin m → α) (B : Fin n → α) (i : Fin n) :
    ucJoin A B (finSumFinEquiv (Sum.inr i)) = B i := by simp [ucJoin]

theorem uc_join_cases {m n : ℕ} {Q : Fin (m+n) → Prop}
    (h₁ : ∀ i : Fin m, Q (finSumFinEquiv (Sum.inl i)))
    (h₂ : ∀ i : Fin n, Q (finSumFinEquiv (Sum.inr i))) : ∀ i, Q i := by
  intro i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  cases j with
  | inl j => exact h₁ j
  | inr j => exact h₂ j

theorem uc_join_disj {m n k l : ℕ} (A : Fin m → Set UCPt) (B : Fin n → Set UCPt)
    (D : Fin k → Set UCPt) (E : Fin l → Set UCPt)
    (hAD : ∀ i j, Disjoint (A i) (D j)) (hAE : ∀ i j, Disjoint (A i) (E j))
    (hBD : ∀ i j, Disjoint (B i) (D j)) (hBE : ∀ i j, Disjoint (B i) (E j)) :
    ∀ i j, Disjoint (ucJoin A B i) (ucJoin D E j) := by
  apply uc_join_cases <;> intro i <;> apply uc_join_cases <;> intro j <;>
    simpa only [uc_join_left, uc_join_right] using (by first | exact hAD i j | exact hAE i j | exact hBD i j | exact hBE i j)

theorem uc_join_pairwise {m n : ℕ} (A : Fin m → Set UCPt) (B : Fin n → Set UCPt)
    (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hAB : ∀ i j, Disjoint (A i) (B j)) :
    Pairwise fun i j => Disjoint (ucJoin A B i) (ucJoin A B j) := by
  have h : ∀ i j : Fin (m+n), i ≠ j → Disjoint (ucJoin A B i) (ucJoin A B j) := by
    apply uc_join_cases <;> intro i <;> apply uc_join_cases <;> intro j hij <;>
      simp only [uc_join_left, uc_join_right]
    · exact hA (fun e => hij (congrArg (fun i => finSumFinEquiv (Sum.inl i)) e))
    · exact hAB i j
    · exact (hAB j i).symm
    · exact hB (fun e => hij (congrArg (fun i => finSumFinEquiv (Sum.inr i)) e))
  exact fun {_ _} => h _ _

abbrev UCBoxPt := UCPt × UCPt

noncomputable def ucChi (Ω : Set UCPt) (p : UCPt) : ℝ := Ω.indicator (fun _ => 1) p

noncomputable def ucCross (Ω : Set UCPt) (g : ℝ → ℝ) (w : UCBoxPt) : ℝ :=
  ucChi Ω w.1 * (1 - ucChi Ω w.2) * g (ucDist w.1 w.2) * Real.sin w.1.1 * Real.sin w.2.1

noncomputable def ucDiscard {m e : ℕ} (Ω : Set UCPt) (A : Fin m → Set UCPt)
    (E : Fin e → Set UCPt) (g : ℝ → ℝ) (w : UCBoxPt) : ℝ :=
  SphereLib.Internal.Crossing.ComplementCellCondition.ccInt Ω A E g w.1.1 w.1.2 w.2.1 w.2.2

def ucKept {ι κ : Type} (A : ι → Set UCPt) (E : κ → Set UCPt) (w : UCBoxPt) : Prop :=
  (∃ i, w.1 ∈ A i ∧ w.2 ∈ A i) ∨ (∃ i, w.1 ∈ E i ∧ w.2 ∈ E i)

noncomputable def ucWeight (g : ℝ → ℝ) (w : UCBoxPt) : ℝ :=
  g (ucDist w.1 w.2) * Real.sin w.1.1 * Real.sin w.2.1

theorem uc_cross_eq (Ω : Set UCPt) (g : ℝ → ℝ) (w : UCBoxPt) :
    ucCross Ω g w = @ite ℝ (w.1 ∈ Ω ∧ w.2 ∉ Ω) (Classical.propDecidable _) (ucWeight g w) 0 := by
  classical
  by_cases ha : w.1 ∈ Ω <;> by_cases hb : w.2 ∈ Ω <;>
    simp [ucCross, ucChi, ucWeight, ha, hb]

theorem uc_discard_eq {m e : ℕ} (Ω : Set UCPt) (A : Fin m → Set UCPt)
    (E : Fin e → Set UCPt) (g : ℝ → ℝ) (w : UCBoxPt) :
    ucDiscard Ω A E g w = @ite ℝ (w.1 ∈ Ω ∧ w.2 ∉ Ω ∧ ¬ ucKept A E w) (Classical.propDecidable _) (ucWeight g w) 0 := by
  classical
  by_cases ha : w.1 ∈ Ω <;> by_cases hb : w.2 ∈ Ω <;> by_cases hc : ucKept A E w <;> simp only [ucKept] at hc <;>
    simp [ucDiscard, SphereLib.Internal.Crossing.ComplementCellCondition.ccInt,
      SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal, ucKept, ucWeight, ucDist, ha, hb, hc]

noncomputable def ucCut (r : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := (Set.Ici r).indicator g

theorem uc_cut_bound {r B : ℝ} {g : ℝ → ℝ} (hg0 : ∀ u, 0 ≤ g u) (hgB : ∀ u, g u ≤ B) (u : ℝ) :
    |ucCut r g u| ≤ B := by
  by_cases h : u ∈ Set.Ici r <;> simp [ucCut, h, abs_of_nonneg (hg0 u), hgB u, (hg0 0).trans (hgB 0)]

theorem uc_discard_point {m₁ e₁ m₂ e₂ : ℕ} (Ω₁ Ω₂ : Set UCPt) (g : ℝ → ℝ) (r : ℝ)
    (hr : 0 < r) (hg : ∀ u, 0 ≤ g u)
    (A₁ : Fin m₁ → Set UCPt) (E₁ : Fin e₁ → Set UCPt)
    (A₂ : Fin m₂ → Set UCPt) (E₂ : Fin e₂ → Set UCPt)
    (A : Fin (m₁+m₂) → Set UCPt) (E : Fin (e₁+e₂) → Set UCPt)
    (hA₁ : ∀ i, A (finSumFinEquiv (Sum.inl i)) = A₁ i ∩ ucN Ω₁ r)
    (hA₂ : ∀ i, A (finSumFinEquiv (Sum.inr i)) = A₂ i ∩ ucN Ω₂ r)
    (hE₁ : ∀ i, E (finSumFinEquiv (Sum.inl i)) = E₁ i ∩ ucN Ω₁ r)
    (hE₂ : ∀ i, E (finSumFinEquiv (Sum.inr i)) = E₂ i ∩ ucN Ω₂ r)
    (w : UCBoxPt) (hθ : w.1.1 ∈ Set.Icc 0 Real.pi) (hθ' : w.2.1 ∈ Set.Icc 0 Real.pi) :
    ucDiscard (Ω₁ ∪ Ω₂) A E g w ≤ ucDiscard Ω₁ A₁ E₁ g w + ucDiscard Ω₂ A₂ E₂ g w +
      ucCross (Ω₁ ∪ Ω₂) (ucCut r g) w := by
  classical
  have hn (G : ℝ → ℝ) (hG : ∀ u, 0 ≤ G u) : 0 ≤ ucWeight G w :=
    mul_nonneg (mul_nonneg (hG _) (Real.sin_nonneg_of_mem_Icc hθ)) (Real.sin_nonneg_of_mem_Icc hθ')
  have hF : 0 ≤ ucCross (Ω₁ ∪ Ω₂) (ucCut r g) w := by
    rw [uc_cross_eq]
    split_ifs
    · exact hn _ (Set.indicator_nonneg (fun u _ => hg u))
    · exact le_rfl
  have nn {m e : ℕ} (Ω : Set UCPt) (A : Fin m → Set UCPt) (E : Fin e → Set UCPt) :
      0 ≤ ucDiscard Ω A E g w := by
    rw [uc_discard_eq]
    split_ifs <;> first | exact hn g hg | exact le_rfl
  have n₁ := nn Ω₁ A₁ E₁
  have n₂ := nn Ω₂ A₂ E₂
  rw [uc_discard_eq (Ω₁ ∪ Ω₂)]
  by_cases h : w.1 ∈ Ω₁ ∪ Ω₂ ∧ w.2 ∉ Ω₁ ∪ Ω₂ ∧ ¬ ucKept A E w
  swap
  · rw [if_neg h]
    exact add_nonneg (add_nonneg n₁ n₂) hF
  rw [if_pos h]
  rcases h with ⟨hx, hy, hk⟩
  by_cases hd : ucDist w.1 w.2 < r
  · have near {Ω : Set UCPt} (hΩ : w.1 ∈ Ω) : w.2 ∈ ucN Ω r := by
      refine ⟨w.1, hΩ, ?_⟩
      have e : ucChord w.2 w.1 = ucChord w.1 w.2 := dist_comm _ _
      exact e ▸ ((uc_chord_bounds w.1 w.2).1.trans_lt hd)
    rcases hx with hx | hx
    · have h' : w.1 ∈ Ω₁ ∧ w.2 ∉ Ω₁ ∧ ¬ ucKept A₁ E₁ w := by
        refine ⟨hx, fun hy' => hy (Or.inl hy'), ?_⟩
        intro hkeep
        apply hk
        rcases hkeep with ⟨i, hi, hj⟩ | ⟨i, hi, hj⟩
        · exact Or.inl ⟨finSumFinEquiv (Sum.inl i), by rw [hA₁]; exact ⟨hi, uc_N_self hr hx⟩,
            by rw [hA₁]; exact ⟨hj, near hx⟩⟩
        · exact Or.inr ⟨finSumFinEquiv (Sum.inl i), by rw [hE₁]; exact ⟨hi, uc_N_self hr hx⟩,
            by rw [hE₁]; exact ⟨hj, near hx⟩⟩
      rw [uc_discard_eq Ω₁ A₁ E₁ g w, if_pos h']
      linarith
    · have h' : w.1 ∈ Ω₂ ∧ w.2 ∉ Ω₂ ∧ ¬ ucKept A₂ E₂ w := by
        refine ⟨hx, fun hy' => hy (Or.inr hy'), ?_⟩
        intro hkeep
        apply hk
        rcases hkeep with ⟨i, hi, hj⟩ | ⟨i, hi, hj⟩
        · exact Or.inl ⟨finSumFinEquiv (Sum.inr i), by rw [hA₂]; exact ⟨hi, uc_N_self hr hx⟩,
            by rw [hA₂]; exact ⟨hj, near hx⟩⟩
        · exact Or.inr ⟨finSumFinEquiv (Sum.inr i), by rw [hE₂]; exact ⟨hi, uc_N_self hr hx⟩,
            by rw [hE₂]; exact ⟨hj, near hx⟩⟩
      rw [uc_discard_eq Ω₂ A₂ E₂ g w, if_pos h']
      linarith
  · have hmem : ucDist w.1 w.2 ∈ Set.Ici r := le_of_not_gt hd
    rw [uc_cross_eq (Ω₁ ∪ Ω₂), if_pos (And.intro hx hy)]
    have he : ucWeight (ucCut r g) w = ucWeight g w := by simp [ucWeight, ucCut, hmem]
    rw [he]
    linarith

noncomputable def ucI4 (F : UCBoxPt → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F ((θ,φ),(θ',φ'))

noncomputable def ucM : MeasureTheory.Measure UCBoxPt :=
  SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM.prod
    SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM

theorem uc_integrable {F : UCBoxPt → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ w, |F w| ≤ B) :
    MeasureTheory.Integrable F ucM :=
  SphereLib.Internal.Crossing.ComplementCrossingBound.comp_box4
    (fun θ φ θ' φ' => F ((θ,φ),(θ',φ'))) hF B (fun _ _ _ _ => hB _)

theorem uc_i4_eq {F : UCBoxPt → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ w, |F w| ≤ B) :
    ucI4 F = ∫ w, F w ∂ucM := by
  unfold ucI4 ucM
  rw [SphereLib.Internal.Crossing.ComplementCrossingBound.comp_iter4
    (fun θ φ θ' φ' => F ((θ,φ),(θ',φ'))) hF B (fun _ _ _ _ => hB _)]
  letI : MeasureTheory.SFinite SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM := by
    unfold SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM
    infer_instance
  exact (MeasureTheory.integral_prod _ (uc_integrable hF hB)).symm

theorem uc_ae_box : ∀ᵐ w ∂ucM, w.1.1 ∈ Set.Icc 0 Real.pi ∧ w.2.1 ∈ Set.Icc 0 Real.pi := by
  have h := SphereLib.Internal.Crossing.SubshellMomentMassBound.submass_box_ae
  change ∀ᵐ w ∂ucM, _ at h
  filter_upwards [h] with w hw
  exact ⟨⟨hw.1.1.1.le, hw.1.1.2⟩, ⟨hw.2.1.1.le, hw.2.1.2⟩⟩

theorem uc_i4_le {F₀ F₁ F₂ F₃ : UCBoxPt → ℝ} {B : ℝ}
    (hm₀ : Measurable F₀) (hm₁ : Measurable F₁) (hm₂ : Measurable F₂) (hm₃ : Measurable F₃)
    (hb₀ : ∀ w, |F₀ w| ≤ B) (hb₁ : ∀ w, |F₁ w| ≤ B) (hb₂ : ∀ w, |F₂ w| ≤ B) (hb₃ : ∀ w, |F₃ w| ≤ B)
    (h : ∀ w : UCBoxPt, w.1.1 ∈ Set.Icc 0 Real.pi → w.2.1 ∈ Set.Icc 0 Real.pi →
      F₀ w ≤ F₁ w + F₂ w + F₃ w) : ucI4 F₀ ≤ ucI4 F₁ + ucI4 F₂ + ucI4 F₃ := by
  rw [uc_i4_eq hm₀ hb₀, uc_i4_eq hm₁ hb₁, uc_i4_eq hm₂ hb₂, uc_i4_eq hm₃ hb₃]
  have h₁ := uc_integrable hm₁ hb₁
  have h₂ := uc_integrable hm₂ hb₂
  have h₃ := uc_integrable hm₃ hb₃
  rw [← MeasureTheory.integral_add h₁ h₂]
  change _ ≤ (∫ w, (F₁ + F₂) w ∂ucM) + (∫ w, F₃ w ∂ucM)
  rw [← MeasureTheory.integral_add (h₁.add h₂) h₃]
  apply MeasureTheory.integral_mono_ae (uc_integrable hm₀ hb₀) ((h₁.add h₂).add h₃)
  filter_upwards [uc_ae_box] with w hw
  exact h w hw.1 hw.2

theorem uc_cross_bound (Ω : Set UCPt) {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ u, |g u| ≤ B) (w : UCBoxPt) : |ucCross Ω g w| ≤ B := by
  exact SphereLib.Internal.Crossing.ComplementCrossingBound.comp_abs5
    (SphereLib.Internal.Crossing.ComplementCrossingBound.comp_ind_bound Ω w.1).1
    (SphereLib.Internal.Crossing.ComplementCrossingBound.comp_ind_bound Ω w.2).2
    (hg _) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) hB

theorem uc_discard_bound {m e : ℕ} (Ω : Set UCPt) (A : Fin m → Set UCPt) (E : Fin e → Set UCPt)
    {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hg : ∀ u, |g u| ≤ B) (w : UCBoxPt) :
    |ucDiscard Ω A E g w| ≤ B := by
  exact SphereLib.Internal.Crossing.ComplementCellCondition.cc_abs6
    (SphereLib.Internal.Crossing.ComplementCrossingBound.comp_ind_bound Ω w.1).1
    (SphereLib.Internal.Crossing.ComplementCrossingBound.comp_ind_bound Ω w.2).2
    (SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal_bound A E _ _ _ _)
    (hg _) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) hB
theorem uc_restrict_disj {A B N M : Set UCPt} (h : Disjoint A B) :
    Disjoint (A ∩ N) (B ∩ M) := h.mono Set.inter_subset_left Set.inter_subset_left

theorem uc_separate_disj {A B N M : Set UCPt} (h : Disjoint N M) :
    Disjoint (A ∩ N) (B ∩ M) := h.mono Set.inter_subset_right Set.inter_subset_right

theorem uc_agree_left {A B N M : Set UCPt} (hd : Disjoint N M) (hB : B ⊆ M) :
    ∀ p ∈ N, p ∈ A ∪ B ↔ p ∈ A := by
  intro p hp
  constructor
  · rintro (ha | hb)
    · exact ha
    · exact False.elim (Set.disjoint_left.mp hd hp (hB hb))
  · exact Or.inl

theorem uc_count_sum {x y p q d C D : ℝ} (h₁ : |x - p/d| ≤ C) (h₂ : |y - q/d| ≤ D) :
    |(x + y) - (p+q)/d| ≤ C + D := by
  rw [add_div, show x + y - (p / d + q / d) = (x - p / d) + (y - q / d) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem uc_small {δ C κ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (h : δ < 1 / (32 * (1 + C * κ))) : C * κ * δ ^ 3 < δ ^ 2 / 32 := by
  have hp : 0 < 32 * (1 + C * κ) := by positivity
  have h' := (lt_div_iff₀ hp).mp h
  have h'' : C * κ * δ < 1 / 32 := by nlinarith only [h', hδ]
  nlinarith only [mul_lt_mul_of_pos_right h'' (sq_pos_of_pos hδ)]

theorem uc_budget_arith {C₁ C₂ P₁ P₂ δ ρ I : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hρ : 0 < ρ) (hI : 0 ≤ I) :
    C₁ * P₁ / δ * I + C₂ * P₂ / δ * I + 20 * (P₁ + P₂) / ρ * I ≤
      (C₁ + C₂ + 20 / ρ) * (P₁ + P₂) / δ * I := by
  have h : 20 * (P₁ + P₂) / ρ ≤ (20 * (P₁ + P₂) / ρ) / δ := by
    apply (le_div_iff₀ hδ).2
    simpa using mul_le_mul_of_nonneg_left hd (show 0 ≤ 20 * (P₁+P₂) / ρ by positivity)
  rw [← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ hI
  apply le_trans (add_le_add (le_refl _) h)
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hδ.le
  apply sub_nonneg.mp
  convert add_nonneg (mul_nonneg hC₁ hP₂) (mul_nonneg hC₂ hP₁) using 1 <;> ring

theorem main : ∀ (Ω₁ Ω₂ : Set (ℝ × ℝ)) (P₁ P₂ κ₁ κ₂ τ₁ τ₂ C₁ C₂ ρ : ℝ),
    MeasurableSet Ω₁ → MeasurableSet Ω₂ →
    0 < P₁ → 0 < P₂ → 0 ≤ κ₁ → 0 ≤ κ₂ → 0 < τ₁ → 0 < τ₂ → 0 < ρ →
    SphereLib.Slepian.crossingBound Ω₁ P₁ → SphereLib.Slepian.crossingBound Ω₂ P₂ →
    SphereLib.Slepian.cellCondition Ω₁ P₁ κ₁ τ₁ C₁ → SphereLib.Slepian.cellCondition Ω₂ P₂ κ₂ τ₂ C₂ →
    (∀ p ∈ Ω₁, ∀ q ∈ Ω₂, ρ ≤ SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2) →
    ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition (Ω₁ ∪ Ω₂) (P₁ + P₂) (max κ₁ κ₂) τ C := by
  classical
  intro Ω₁ Ω₂ P₁ P₂ κ₁ κ₂ τ₁ τ₂ C₁ C₂ ρ hΩ₁ hΩ₂ hP₁ hP₂ hκ₁ hκ₂ hτ₁ hτ₂ hρ hb₁ hb₂ hc₁ hc₂ hs
  have cpos {Ω : Set UCPt} {P κ τ C : ℝ} (ht : 0 < τ)
      (h : SphereLib.Slepian.cellCondition Ω P κ τ C) : 0 ≤ C := by
    obtain ⟨m, e, a, u, f, _, _, _, _, _, _, hc, _⟩ :=
      h (τ/2) (by linarith) (by linarith) (fun _ => 0) measurable_const
        (fun _ => le_rfl) ⟨0, fun _ => le_rfl⟩
    exact (abs_nonneg _).trans hc
  have hC₁ := cpos hτ₁ hc₁
  have hC₂ := cpos hτ₂ hc₂
  let t₁ := 1 / (32 * (1 + C₁ * κ₁))
  let t₂ := 1 / (32 * (1 + C₂ * κ₂))
  let τ := min (min τ₁ τ₂) (min (min 1 (ρ/20)) (min t₁ t₂))
  let C := C₁ + C₂ + 20 / ρ
  have hCf : 0 ≤ 20 / ρ := by positivity
  have hC : C₁ + C₂ ≤ C := le_add_of_nonneg_right hCf
  have hC1 : C₁ ≤ C := (le_add_of_nonneg_right hC₂).trans hC
  have hC2 : C₂ ≤ C := (le_add_of_nonneg_left hC₁).trans hC
  refine ⟨τ, C, ?_, ?_⟩
  · dsimp [τ, t₁, t₂]
    positivity
  intro δ hδ hd g hgm hg0 hgB
  have d₁ : δ < τ₁ := hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have d₂ : δ < τ₂ := hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have da : δ < min 1 (ρ/20) := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have db : δ < min t₁ t₂ := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := (da.trans_le (min_le_left _ _)).le
  let r := ρ/5
  have hr : 0 < r := by dsimp [r]; positivity
  have hdr : 4 * δ < r := by dsimp [r]; linarith [da.trans_le (min_le_right 1 (ρ/20))]
  have hs₁ : C₁ * κ₁ * δ ^ 3 < δ ^ 2 / 32 := uc_small hδ hC₁ hκ₁ (db.trans_le (min_le_left _ _))
  have hs₂ : C₂ * κ₂ * δ ^ 3 < δ ^ 2 / 32 := uc_small hδ hC₂ hκ₂ (db.trans_le (min_le_right _ _))
  obtain ⟨m₁, e₁, A₁, U₁, E₁, am₁, em₁, ap₁, ep₁, ae₁, ur₁, ac₁, ec₁, ea₁, mk₁, bd₁⟩ :=
    hc₁ δ hδ d₁ g hgm hg0 hgB
  obtain ⟨m₂, e₂, A₂, U₂, E₂, am₂, em₂, ap₂, ep₂, ae₂, ur₂, ac₂, ec₂, ea₂, mk₂, bd₂⟩ :=
    hc₂ δ hδ d₂ g hgm hg0 hgB
  let N₁ := ucN Ω₁ r
  let N₂ := ucN Ω₂ r
  have hm₁ : MeasurableSet N₁ := uc_N_meas _ _
  have hm₂ : MeasurableSet N₂ := uc_N_meas _ _
  have hN : Disjoint N₁ N₂ := uc_N_disjoint hρ hs
  let A := ucJoin (fun i => A₁ i ∩ N₁) (fun i => A₂ i ∩ N₂)
  let E := ucJoin (fun i => E₁ i ∩ N₁) (fun i => E₂ i ∩ N₂)
  let U := ucJoin U₁ U₂
  have hA₁ (i : Fin m₁) : A (finSumFinEquiv (Sum.inl i)) = A₁ i ∩ N₁ := uc_join_left _ _ i
  have hA₂ (i : Fin m₂) : A (finSumFinEquiv (Sum.inr i)) = A₂ i ∩ N₂ := uc_join_right _ _ i
  have hE₁ (i : Fin e₁) : E (finSumFinEquiv (Sum.inl i)) = E₁ i ∩ N₁ := uc_join_left _ _ i
  have hE₂ (i : Fin e₂) : E (finSumFinEquiv (Sum.inr i)) = E₂ i ∩ N₂ := uc_join_right _ _ i
  have hU₁ (i : Fin m₁) : U (finSumFinEquiv (Sum.inl i)) = U₁ i := uc_join_left _ _ i
  have hU₂ (i : Fin m₂) : U (finSumFinEquiv (Sum.inr i)) = U₂ i := uc_join_right _ _ i
  have hAm : ∀ i, MeasurableSet (A i) := uc_join_cases
    (fun i => hA₁ i ▸ (am₁ i).inter hm₁) (fun i => hA₂ i ▸ (am₂ i).inter hm₂)
  have hEm : ∀ i, MeasurableSet (E i) := uc_join_cases
    (fun i => hE₁ i ▸ (em₁ i).inter hm₁) (fun i => hE₂ i ▸ (em₂ i).inter hm₂)
  refine ⟨m₁+m₂, e₁+e₂, A, U, E, hAm, hEm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact uc_join_pairwise _ _ (fun {_ _} h => uc_restrict_disj (ap₁ h))
      (fun {_ _} h => uc_restrict_disj (ap₂ h)) (fun _ _ => uc_separate_disj hN)
  · exact uc_join_pairwise _ _ (fun {_ _} h => uc_restrict_disj (ep₁ h))
      (fun {_ _} h => uc_restrict_disj (ep₂ h)) (fun _ _ => uc_separate_disj hN)
  · exact uc_join_disj _ _ _ _ (fun i j => uc_restrict_disj (ae₁ i j))
      (fun _ _ => uc_separate_disj hN) (fun _ _ => uc_separate_disj hN.symm)
      (fun i j => uc_restrict_disj (ae₂ i j))
  · apply uc_join_cases
    · intro i; rw [hU₁]; exact ur₁ i
    · intro i; rw [hU₂]; exact ur₂ i
  · rw [Nat.cast_add]
    exact (uc_count_sum ac₁ ac₂).trans hC
  · rw [Nat.cast_add]
    exact (add_le_add ec₁ ec₂).trans hC
  · apply uc_join_cases
    · intro i
      rw [hE₁]
      exact (uc_area_mono ((em₁ i).inter hm₁) (em₁ i) Set.inter_subset_left).trans
        ((ea₁ i).trans (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)))
    · intro i
      rw [hE₂]
      exact (uc_area_mono ((em₂ i).inter hm₂) (em₂ i) Set.inter_subset_left).trans
        ((ea₂ i).trans (mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)))
  · have ag₁ := uc_agree_left (A := Ω₁) hN (uc_N_self (Ω := Ω₂) hr)
    have ag₂ : ∀ p ∈ N₂, p ∈ Ω₁ ∪ Ω₂ ↔ p ∈ Ω₂ := by
      rw [Set.union_comm]
      exact uc_agree_left hN.symm (uc_N_self (Ω := Ω₁) hr)
    have b₁ : C₁ * κ₁ * δ^3 ≤ C * max κ₁ κ₂ * δ^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC1 (le_max_left _ _) hκ₁ ((by assumption : 0 ≤ C₁).trans hC1)) (by positivity)
    have b₂ : C₂ * κ₂ * δ^3 ≤ C * max κ₁ κ₂ * δ^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC2 (le_max_right _ _) hκ₂ (hC₂.trans hC2)) (by positivity)
    apply uc_join_cases
    · intro i
      rw [hA₁, hU₁]
      exact (uc_local_mask hδ hδ1 hdr hs₁ hΩ₁ (am₁ i) ag₁ (U₁ i) (ur₁ i) (mk₁ i)).trans b₁
    · intro i
      rw [hA₂, hU₂]
      exact (uc_local_mask hδ hδ1 hdr hs₂ hΩ₂ (am₂ i) ag₂ (U₂ i) (ur₂ i) (mk₂ i)).trans b₂
  · let I := ∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u
    change ucI4 (ucDiscard (Ω₁ ∪ Ω₂) A E g) ≤ C * (P₁ + P₂) / δ * I
    have hI : 0 ≤ I := by
      apply intervalIntegral.integral_nonneg Real.pi_pos.le
      intro u hu
      exact mul_nonneg (mul_nonneg (hg0 u) (sq_nonneg u)) (Real.sin_nonneg_of_mem_Icc hu)
    obtain ⟨B, hB⟩ := hgB
    have hBn : 0 ≤ B := (hg0 0).trans (hB 0)
    have hBg (u : ℝ) : |g u| ≤ B := by simpa [abs_of_nonneg (hg0 u)] using hB u
    have hmU := SphereLib.Internal.Crossing.ComplementCellCondition.cc_int_meas
      (Ω₁ ∪ Ω₂) A E g hgm (hΩ₁.union hΩ₂) hAm hEm
    have hmA := SphereLib.Internal.Crossing.ComplementCellCondition.cc_int_meas Ω₁ A₁ E₁ g hgm hΩ₁ am₁ em₁
    have hmB := SphereLib.Internal.Crossing.ComplementCellCondition.cc_int_meas Ω₂ A₂ E₂ g hgm hΩ₂ am₂ em₂
    have hmF := SphereLib.Internal.Crossing.ComplementCrossingBound.comp_full_meas
      (Ω₁ ∪ Ω₂) (ucCut r g) (hgm.indicator measurableSet_Ici) (hΩ₁.union hΩ₂)
    have cmp := uc_i4_le hmU hmA hmB hmF
      (uc_discard_bound _ _ _ hBn hBg) (uc_discard_bound _ _ _ hBn hBg)
      (uc_discard_bound _ _ _ hBn hBg) (uc_cross_bound _ hBn (uc_cut_bound hg0 hB))
      (uc_discard_point Ω₁ Ω₂ g r hr hg0 A₁ E₁ A₂ E₂ A E hA₁ hA₂ hE₁ hE₂)
    have hF : ucI4 (ucCross (Ω₁ ∪ Ω₂) (ucCut r g)) ≤ 20 * (P₁ + P₂) / ρ * I :=
      uc_far Ω₁ Ω₂ P₁ P₂ ρ g hΩ₁ hΩ₂ hρ hP₁.le hP₂.le hgm hg0 ⟨B, hB⟩ hb₁ hb₂
    exact cmp.trans ((add_le_add (add_le_add bd₁ bd₂) hF).trans
      (uc_budget_arith hC₁ hC₂ hP₁.le hP₂.le hδ hδ1 hρ hI))


end SphereLib.Internal.Region.SeparatedUnionCellCondition
