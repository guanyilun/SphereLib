import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw
open Matrix
open SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs

/-! leaf CAPSLAW3_cs_south of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SouthernCapReflectionIdentity

-- CAPSLAW3_cs_south : csT L n {p | Θ < p.1} = csT L n {p | p.1 ≤ Real.pi - Θ}
-- Strategy: the south-side region {p | p.1 ≤ π - Θ} is the cap of radius π - Θ about
-- the centre (π, 0), since csCd p (π, 0) = -cos p.1 and cos(π - Θ) = -cos Θ, so
-- that cap is {p | cos p.1 ≤ cos Θ}.  On the integration box θ ∈ [0, π] this is
-- {p | Θ ≤ p.1}, agreeing with {p | Θ < p.1} except on the line θ = Θ, which is
-- null for the outer interval integral.  Rotation invariance of csT for caps is
-- SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.fl_cap_rot.

theorem csT_ae_congr (L n : ℕ) (Θ : ℝ) (A B : Set (ℝ × ℝ))
    (h : ∀ θ φ, θ ∈ Set.Icc 0 Real.pi → φ ∈ Set.Icc 0 (2 * Real.pi) → θ ≠ Θ → ((θ, φ) ∈ A ↔ (θ, φ) ∈ B)) :
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n A =
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n B := by
  have hG : SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flG L A =
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flG L B := by
    refine Matrix.ext (fun a b => ?_)
    change (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ((A.indicator (fun _ => (1:ℝ)) (θ, φ) : ℝ) : ℂ) *
          SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flY L a θ φ *
          star (SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flY L b θ φ) *
          (Real.sin θ : ℂ)) =
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ((B.indicator (fun _ => (1:ℝ)) (θ, φ) : ℝ) : ℂ) *
          SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flY L a θ φ *
          star (SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flY L b θ φ) *
          (Real.sin θ : ℂ))
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) Θ] with θ hne hθu
    have hθ : θ ∈ Set.Icc 0 Real.pi := by
      have hθ' : θ ∈ Set.uIcc 0 Real.pi := Set.uIoc_subset_uIcc hθu
      rw [Set.uIcc_of_le (le_of_lt Real.pi_pos)] at hθ'
      exact hθ'
    refine intervalIntegral.integral_congr ?_
    intro φ hφ
    have hφI : φ ∈ Set.Icc 0 (2 * Real.pi) := by
      have hφ' : φ ∈ Set.uIcc 0 (2 * Real.pi) := hφ
      rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ 2 * Real.pi)] at hφ'
      exact hφ'
    have hmem : ((θ, φ) ∈ A ↔ (θ, φ) ∈ B) := h θ φ hθ hφI hne
    have hi : A.indicator (fun _ => (1:ℝ)) (θ, φ) = B.indicator (fun _ => (1:ℝ)) (θ, φ) := by
      by_cases hA : (θ, φ) ∈ A
      · exact (Set.indicator_of_mem hA (fun _ => (1:ℝ))).trans
          (Set.indicator_of_mem (hmem.mp hA) (fun _ => (1:ℝ))).symm
      · exact (Set.indicator_of_notMem hA (fun _ => (1:ℝ))).trans
          (Set.indicator_of_notMem (mt hmem.mpr hA) (fun _ => (1:ℝ))).symm
    change ((A.indicator (fun _ => (1:ℝ)) (θ, φ) : ℝ) : ℂ) *
        SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flY L a θ φ *
        star (SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flY L b θ φ) *
        (Real.sin θ : ℂ) =
      ((B.indicator (fun _ => (1:ℝ)) (θ, φ) : ℝ) : ℂ) *
        SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flY L a θ φ *
        star (SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flY L b θ φ) *
        (Real.sin θ : ℂ)
    rw [hi]
  calc SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n A
      = ((SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flG L A -
          SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flG L A *
          SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flG L A) ^ n).trace.re :=
        SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.fl_csT_eq L n A
    _ = ((SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flG L B -
          SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flG L B *
          SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.flG L B) ^ n).trace.re := by
          rw [hG]
    _ = SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n B :=
        (SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.fl_csT_eq L n B).symm

theorem main : ∀ (L n : ℕ) (Θ : ℝ), 0 < Θ → Θ < Real.pi → 1 ≤ n →
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n {p | Θ < p.1} =
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n {p | p.1 ≤ Real.pi - Θ} := by
  intro L n Θ hΘ0 hΘπ hn
  have step1 : SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n {p | Θ < p.1} =
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n {p | Real.cos p.1 ≤ Real.cos Θ} := by
    refine csT_ae_congr L n Θ _ _ ?_
    intro θ φ hθ hφ hne
    have hθ1 : 0 ≤ θ ∧ θ ≤ Real.pi := Set.mem_Icc.mp hθ
    have hΘ1 : 0 ≤ Θ ∧ Θ ≤ Real.pi := ⟨le_of_lt hΘ0, le_of_lt hΘπ⟩
    change (Θ < θ) ↔ (Real.cos θ ≤ Real.cos Θ)
    constructor
    · intro hm
      exact Real.cos_le_cos_of_nonneg_of_le_pi hΘ1.1 hθ1.2 (le_of_lt hm)
    · intro hm
      by_contra hc
      push_neg at hc
      have hlt : θ < Θ := lt_of_le_of_ne hc hne
      have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hθ1.1 hΘ1.2 hlt
      linarith
  have step2 : SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csCap (Real.pi, 0) (Real.pi - Θ) =
      {p | Real.cos p.1 ≤ Real.cos Θ} := by
    refine Set.ext (fun p => ?_)
    change (Real.cos (Real.pi - Θ) ≤
        SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csCd p (Real.pi, 0)) ↔
      (Real.cos p.1 ≤ Real.cos Θ)
    simp [SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csCd,
      Real.cos_pi_sub, Real.sin_pi, Real.cos_pi]
  have step3 : SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n
        (SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csCap (Real.pi, 0) (Real.pi - Θ)) =
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs.csT L n {p | p.1 ≤ Real.pi - Θ} :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.fl_cap_rot L n (Real.pi, 0)
      (Real.pi - Θ) (by linarith) (by linarith) hn
  rw [step1, ← step2, step3]


end SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SouthernCapReflectionIdentity
