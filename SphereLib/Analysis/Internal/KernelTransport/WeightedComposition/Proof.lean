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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel

/-! The proof of `KernelTransport.WeightedComposition`. -/

namespace SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.Proof

theorem p157_integral_helper (s : Set ℝ) (φ φ' g : ℝ → ℝ)
    (hs : MeasurableSet s)
    (hder : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x)
    (hinj : Set.InjOn φ s) :
    (∫ z in φ '' s, g z ^ 2) = ∫ x in s, |φ' x| * g (φ x) ^ 2 := by
  simpa [smul_eq_mul] using
    (MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := s) hs hder hinj (fun z : ℝ => g z ^ 2))

theorem main : ∀ (s : Set ℝ) (φ φ' : ℝ → ℝ) (g : ℝ → ℝ),
  MeasurableSet s →
  (∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) →
  Set.InjOn φ s →
  (∀ x ∈ s, φ' x ≠ 0) →
  (MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (φ '' s)) ↔
      MeasureTheory.MemLp (fun x => Real.sqrt |φ' x| * g (φ x)) 2
        (MeasureTheory.volume.restrict s)) ∧
    ((∫ z in φ '' s, g z ^ 2) = ∫ x in s, |φ' x| * g (φ x) ^ 2) := by
  intro s φ φ' g hs hder hinj hne
  let d : ℝ → ENNReal := fun x => ENNReal.ofReal |φ' x|
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict s
  let μd : MeasureTheory.Measure ℝ := μ.withDensity d
  let ρ : MeasureTheory.Measure s := MeasureTheory.Measure.comap (↑) (MeasureTheory.volume.withDensity d)
  let root : ℝ → ℝ := fun x => Real.sqrt |φ' x|
  let comp : ℝ → ℝ := fun x => g (φ x)
  have hFder : ∀ x ∈ s, HasFDerivWithinAt φ (ContinuousLinearMap.toSpanSingleton ℝ (φ' x)) s x := by
    intro x hx
    exact (hder x hx).hasFDerivWithinAt
  have hEmb : MeasurableEmbedding (s.domRestrict φ) :=
    MeasureTheory.measurableEmbedding_of_fderivWithin hs hFder hinj
  have hpush : MeasureTheory.Measure.map (s.domRestrict φ) ρ = MeasureTheory.volume.restrict (φ '' s) := by
    dsimp [ρ, d]
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using
      (MeasureTheory.restrict_map_withDensity_abs_det_fderiv_eq_addHaar
        (μ := MeasureTheory.volume) hs hFder hinj)
  have hmapval : MeasureTheory.Measure.map (fun x : s => (x : ℝ)) ρ = μd := by
    dsimp [ρ, μd, μ]
    rw [(MeasurableEmbedding.subtype_coe hs).map_comap,
      Subtype.range_coe, MeasureTheory.restrict_withDensity hs]
  have hdens : AEMeasurable d μ := by
    dsimp [d, μ]
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using
      (MeasureTheory.aemeasurable_ofReal_abs_det_fderivWithin
        (μ := MeasureTheory.volume) hs hFder)
  have hdnz : ∀ᵐ x ∂μ, d x ≠ 0 := by
    filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
    simp [d, hne x hx]
  have hac₁ : MeasureTheory.Measure.AbsolutelyContinuous μd μ := by
    exact MeasureTheory.withDensity_absolutelyContinuous μ d
  have hac₂ : MeasureTheory.Measure.AbsolutelyContinuous μ μd := by
    exact MeasureTheory.withDensity_absolutelyContinuous' hdens hdnz
  have hrootAM : AEMeasurable root μ := by
    dsimp [root]
    have habs : AEMeasurable (fun x : ℝ => |φ' x|) μ := by
      have ht := ENNReal.measurable_toReal.comp_aemeasurable hdens
      have heq : (fun x : ℝ => |φ' x|) = ENNReal.toReal ∘ d := by
        funext x
        simp [d, ENNReal.toReal_ofReal (abs_nonneg (φ' x))]
      exact heq ▸ ht
    exact Real.continuous_sqrt.measurable.comp_aemeasurable habs
  have hrootSM : MeasureTheory.AEStronglyMeasurable root μ := hrootAM.aestronglyMeasurable
  have hrootne : ∀ x ∈ s, root x ≠ 0 := by
    intro x hx
    dsimp [root]
    exact (Real.sqrt_pos.2 (abs_pos.mpr (hne x hx))).ne'
  have hAEMmap :
      MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict (φ '' s)) ↔
        MeasureTheory.AEStronglyMeasurable (fun x : s => g (φ x)) ρ := by
    rw [← hpush]
    exact hEmb.aestronglyMeasurable_map_iff
  have hAEMsub :
      MeasureTheory.AEStronglyMeasurable (fun x : s => g (φ x)) ρ ↔
        MeasureTheory.AEStronglyMeasurable comp μd := by
    change MeasureTheory.AEStronglyMeasurable (fun x : s => comp x) ρ ↔
      MeasureTheory.AEStronglyMeasurable comp μd
    rw [← hmapval]
    exact (MeasurableEmbedding.subtype_coe hs).aestronglyMeasurable_map_iff
      (g := comp) |>.symm
  have hAEMdensity :
      MeasureTheory.AEStronglyMeasurable comp μd ↔ MeasureTheory.AEStronglyMeasurable comp μ := by
    constructor
    · intro h
      exact MeasureTheory.AEStronglyMeasurable.mono_ac
        (ν := μ) (μ := μd) (f := comp) hac₂ h
    · intro h
      exact MeasureTheory.AEStronglyMeasurable.mono_ac
        (ν := μd) (μ := μ) (f := comp) hac₁ h
  have hAEMmul :
      MeasureTheory.AEStronglyMeasurable (fun x => root x * comp x) μ ↔
        MeasureTheory.AEStronglyMeasurable comp μ := by
    constructor
    · intro h
      have hdiv : MeasureTheory.AEStronglyMeasurable (fun x => root x * comp x / root x) μ :=
        h.div₀ hrootSM
      apply hdiv.congr
      filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
      simp [hrootne x hx]
    · intro h
      exact hrootSM.mul h
  have hAEM :
      MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict (φ '' s)) ↔
        MeasureTheory.AEStronglyMeasurable (fun x => root x * comp x) μ := by
    exact hAEMmap.trans (hAEMsub.trans (hAEMdensity.trans hAEMmul.symm))
  have hint :
      MeasureTheory.Integrable (fun z => g z ^ 2)
          (MeasureTheory.volume.restrict (φ '' s)) ↔
        MeasureTheory.Integrable (fun x => (root x * comp x) ^ 2) μ := by
    simpa [MeasureTheory.IntegrableOn, μ, root, comp, smul_eq_mul, mul_pow,
      Real.sq_sqrt (abs_nonneg _)] using
      (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        (s := s) hs hder hinj (fun z : ℝ => g z ^ 2))
  have hmem :
      MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (φ '' s)) ↔
        MeasureTheory.MemLp (fun x => root x * comp x) 2 μ := by
    constructor
    · intro hg
      apply (MeasureTheory.memLp_two_iff_integrable_sq
        (hAEM.mp hg.aestronglyMeasurable)).2
      exact hint.mp ((MeasureTheory.memLp_two_iff_integrable_sq
        hg.aestronglyMeasurable).1 hg)
    · intro hf
      apply (MeasureTheory.memLp_two_iff_integrable_sq
        (hAEM.mpr hf.aestronglyMeasurable)).2
      exact hint.mpr ((MeasureTheory.memLp_two_iff_integrable_sq
        hf.aestronglyMeasurable).1 hf)
  refine ⟨?_, ?_⟩
  · simpa [root, comp, μ] using hmem
  · exact p157_integral_helper s φ φ' g hs hder hinj


end SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.Proof
