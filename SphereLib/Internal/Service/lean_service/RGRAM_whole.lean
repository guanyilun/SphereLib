import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Service.lean_service.PATCHGRAM_whole
import SphereLib.Internal.Service.lean_service.SEPADD_whole
import SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole
open Matrix

/-! leaf RGRAM_whole of blueprint RGRAM -/

namespace SphereLib.Internal.Service.lean_service.RGRAM_whole

-- RGRAM_whole: Hermitian, complement and quadratic-form bounds for SphereLib.Slepian.regionGram
-- (all names fully qualified; built on staged lemmas PATCHGRAM_whole / SEPADD_whole).

theorem regionGram_eq_pgG (Ω : Set (ℝ × ℝ)) (L : ℕ) :
    SphereLib.Slepian.regionGram Ω L
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Ω := by
  rfl

theorem gram_isHermitian (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω) :
    Matrix.IsHermitian (SphereLib.Slepian.regionGram Ω L) := by
  rw [regionGram_eq_pgG]
  exact (SphereLib.Internal.Service.lean_service.SEPADD_whole.pgG_pos L Ω hΩ).1

theorem gram_add_compl (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω) :
    SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1 := by
  rw [regionGram_eq_pgG, regionGram_eq_pgG]
  have h1 : MeasurableSet Ωᶜ := MeasurableSet.compl hΩ
  have h2 : Disjoint Ω Ωᶜ := disjoint_compl_right
  have h3 : Ω ∪ Ωᶜ = Set.univ := Set.union_compl_self Ω
  have h4 := SphereLib.Internal.Service.lean_service.SEPADD_whole.pgG_union L Ω Ωᶜ hΩ h1 h2
  rw [h3] at h4
  rw [SphereLib.Internal.Service.lean_service.SEPADD_whole.pgG_univ L] at h4
  exact h4.symm

theorem quad_form (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω)
    (z : SphereLib.Slepian.HarmonicIndex L → ℂ) :
    (star z ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ z)) =
      Complex.ofReal (∫ p : ℝ × ℝ,
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2
          * ‖∑ j, z j * star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j p.1 p.2)‖ ^ 2
          * Real.sin p.1) ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) := by
  have hpt : ∀ p : ℝ × ℝ,
      (∑ i : SphereLib.Slepian.HarmonicIndex L,
        ∑ j : SphereLib.Slepian.HarmonicIndex L,
          (star (z i) * z j) *
            (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω i j p.1 p.2))
        = (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2
            * ‖∑ j, z j * star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j p.1 p.2)‖
                ^ 2 * Real.sin p.1 : ℝ) : ℂ)) := by
    intro p
    refine Eq.trans ?_ (Eq.trans
      (SphereLib.Internal.Service.lean_service.SEPADD_whole.sum2_star_form
        (Finset.univ : Finset (SphereLib.Slepian.HarmonicIndex L))
        z
        (fun j => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j p.1 p.2)
        (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 : ℝ) : ℂ))
        ((Real.sin p.1 : ℝ) : ℂ)) ?_)
    · rfl
    · show (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 : ℝ) : ℂ)
          * ((Real.sin p.1 : ℝ) : ℂ)
          * (((‖∑ j, z j
                * star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j p.1 p.2)‖ ^ 2 : ℝ)
            : ℂ))) = _
      simp only [Complex.ofReal_mul]
      ring
  have hInt : ∀ i j : SphereLib.Slepian.HarmonicIndex L,
      MeasureTheory.Integrable
        (fun p : ℝ × ℝ =>
          SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω i j p.1 p.2)
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
    fun i j => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L Ω hΩ i j
  have hG : ∀ i j : SphereLib.Slepian.HarmonicIndex L,
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgG L Ω i j
        = ∫ p : ℝ × ℝ,
            SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω i j p.1 p.2
              ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
    fun i j => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _ (hInt i j)
  have hsum0 : (∑ i : SphereLib.Slepian.HarmonicIndex L,
        star (z i) * (SphereLib.Slepian.regionGram Ω L *ᵥ z) i)
      = ∑ i : SphereLib.Slepian.HarmonicIndex L,
          ∑ j : SphereLib.Slepian.HarmonicIndex L,
            (star (z i) * z j) * SphereLib.Slepian.regionGram Ω L i j := by
    simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hsum : star z ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ z)
      = ∑ i : SphereLib.Slepian.HarmonicIndex L,
          ∑ j : SphereLib.Slepian.HarmonicIndex L,
            (star (z i) * z j) * SphereLib.Slepian.regionGram Ω L i j := by
    change (∑ i : SphereLib.Slepian.HarmonicIndex L,
      star (z i) * (SphereLib.Slepian.regionGram Ω L *ᵥ z) i) = _
    exact hsum0
  rw [regionGram_eq_pgG] at hsum
  rw [regionGram_eq_pgG]
  simp_rw [hG] at hsum
  rw [hsum]
  rw [← SphereLib.Internal.Service.lean_service.SEPADD_whole.sum2_integral
        (Finset.univ : Finset (SphereLib.Slepian.HarmonicIndex L))
        (fun i j => star (z i) * z j)
        (fun i j p => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω i j p.1 p.2)
        hInt]
  rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hpt)]
  exact integral_complex_ofReal

theorem quad_nonneg (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω)
    (z : SphereLib.Slepian.HarmonicIndex L → ℂ) :
    0 ≤ (star z ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ z)).re := by
  rw [quad_form Ω L hΩ z, Complex.ofReal_re]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  have hmem : ∀ᵐ p : ℝ × ℝ
      ∂SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.sBox,
      p ∈ Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi) := by
    rw [SphereLib.Internal.Service.lean_service.SEPCOUPLE_whole.s_box_restrict]
    exact MeasureTheory.ae_restrict_mem
      (MeasurableSet.prod (measurableSet_Ioc) (measurableSet_Ioc))
  refine hmem.mono (fun p hp => ?_)
  have hsin : 0 ≤ Real.sin p.1 := by
    have h1 : 0 ≤ p.1 := le_of_lt hp.1.1
    have h2 : p.1 ≤ Real.pi := hp.1.2
    exact Real.sin_nonneg_of_mem_Icc ⟨h1, h2⟩
  have hchi : 0 ≤ SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 := by
    change 0 ≤ Set.indicator Ω (fun _ => (1 : ℝ)) (p.1, p.2)
    exact Set.indicator_nonneg (fun a _ => zero_le_one) (p.1, p.2)
  have hsq : 0 ≤
      ‖∑ j, z j * star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L j p.1 p.2)‖ ^ 2 :=
    sq_nonneg _
  exact mul_nonneg (mul_nonneg hchi hsq) hsin

theorem quad_le (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω)
    (z : SphereLib.Slepian.HarmonicIndex L → ℂ) :
    (star z ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
  have hΩc : MeasurableSet Ωᶜ := MeasurableSet.compl hΩ
  have hnc : 0 ≤ (star z ⬝ᵥ (SphereLib.Slepian.regionGram Ωᶜ L *ᵥ z)).re :=
    quad_nonneg Ωᶜ L hΩc z
  have key : (star z ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ z))
      + (star z ⬝ᵥ (SphereLib.Slepian.regionGram Ωᶜ L *ᵥ z)) = star z ⬝ᵥ z := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, gram_add_compl Ω L hΩ,
      Matrix.one_mulVec]
  have keyre := congrArg Complex.re key
  rw [Complex.add_re] at keyre
  linarith

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω →
  (SphereLib.Slepian.regionGram Ω L)ᴴ = SphereLib.Slepian.regionGram Ω L ∧
  SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1 ∧
  ∀ z : SphereLib.Slepian.HarmonicIndex L → ℂ,
    0 ≤ (star z ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ z)).re ∧
    (star z ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
  intro Ω L hΩ
  refine And.intro ?_ (And.intro ?_ ?_)
  · exact gram_isHermitian Ω L hΩ
  · exact gram_add_compl Ω L hΩ
  · intro z
    exact And.intro (quad_nonneg Ω L hΩ z) (quad_le Ω L hΩ z)


end SphereLib.Internal.Service.lean_service.RGRAM_whole
