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
import SphereLib.Analysis.Internal.OscillatoryBound.Proof

/-! The proof of `SincModelMoments.CrossTerms.VertexBound`. -/

namespace SphereLib.Slepian.Internal.SincModelMoments.CrossTerms.VertexBound.Proof

theorem p160_weight_integral (R : ℝ) (hR : 1 ≤ R) :
    (∫ y in Set.Ioo (1 : ℝ) R, ((1 + y)⁻¹) ^ 2) ≤ 1 / 2 := by
  have hIcc (y : ℝ) (hy : y ∈ Set.uIcc (1 : ℝ) R) : y ∈ Set.Icc 1 R := by
    simpa [Set.uIcc_of_le hR] using hy
  have hcont : ContinuousOn (fun y : ℝ => ((1 + y)⁻¹) ^ 2) (Set.uIcc 1 R) := by
    apply (ContinuousOn.inv₀ (by fun_prop) ?_).pow 2
    intro y hy
    have hy' := hIcc y hy
    exact ne_of_gt (by linarith [hy'.1])
  have hderiv : ∀ y ∈ Set.uIcc (1 : ℝ) R,
      HasDerivAt (fun x : ℝ => -(1 + x)⁻¹) (((1 + y)⁻¹) ^ 2) y := by
    intro y hy
    have hy' := hIcc y hy
    have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 y := by
      simpa using (hasDerivAt_id y).const_add 1
    have hnonzero : 1 + y ≠ 0 := ne_of_gt (by linarith [hy'.1])
    have hinv := (hasDerivAt_inv hnonzero).comp y hlin
    have hinv' : HasDerivAt (fun x : ℝ => (1 + x)⁻¹)
        (-((1 + y) ^ 2)⁻¹) y := by
      simpa [Function.comp_def] using hinv
    have hres := hinv'.neg
    have hneg : (-(fun x : ℝ => (1 + x)⁻¹)) =
        (fun x : ℝ => -(1 + x)⁻¹) := by
      funext x
      rfl
    rw [hneg] at hres
    have hval : -(-((1 + y) ^ 2)⁻¹) = ((1 + y)⁻¹) ^ 2 := by
      rw [neg_neg, inv_pow]
    rw [hval] at hres
    exact hres
  have hint : IntervalIntegrable (fun y : ℝ => ((1 + y)⁻¹) ^ 2)
      MeasureTheory.volume 1 R := hcont.intervalIntegrable
  have hset : (∫ y in Set.Ioo (1 : ℝ) R, ((1 + y)⁻¹) ^ 2) =
      ∫ y in (1 : ℝ)..R, ((1 + y)⁻¹) ^ 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR]
  rw [hset, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hRpos : 0 < 1 + R := by linarith
  have heq : -(1 + R)⁻¹ - (-(1 + (1 : ℝ))⁻¹) = 1 / 2 - 1 / (1 + R) := by
    field_simp
    <;> ring
  rw [heq]
  have hnonneg : 0 ≤ 1 / (1 + R) := by positivity
  linarith

theorem p160_osc_kernel
    (R S : ℝ) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (f : ℝ → ℝ) (hf : Measurable f)
    (hOsc : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |∫ x in (1 : ℝ)..R, f (2 * x) / ((u + x) * (x + v))| ≤
        1 / ((1 + u) * (1 + v))) :
    SphereLib.Analysis.IsHS (Set.Ioo 1 S) (Set.Ioo 1 S)
        (fun y z => ∫ x in Set.Ioo 1 R,
          (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x + z))) * f (2 * x)) ∧
      SphereLib.Analysis.hsNormSq (Set.Ioo 1 S) (Set.Ioo 1 S)
        (fun y z => ∫ x in Set.Ioo 1 R,
          (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x + z))) * f (2 * x)) ≤
        1 / (4 * Real.pi ^ 4) := by
  classical
  let t : Set ℝ := Set.Ioo 1 S
  let K : ℝ → ℝ → ℝ := fun y z =>
    ∫ x in Set.Ioo 1 R,
      (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x + z))) * f (2 * x)
  let c : ℝ := 1 / Real.pi ^ 2
  let G : ℝ → ℝ := fun y => (1 + y)⁻¹
  let F : ℝ → ℝ := fun y => (G y) ^ 2
  let M : ℝ × ℝ → ℝ := fun p => c ^ 2 * F p.1 * F p.2
  let μ : MeasureTheory.Measure (ℝ × ℝ) :=
    MeasureTheory.volume.restrict (t ×ˢ t)
  have htmeas : MeasurableSet t := by simp [t]
  have hμ : MeasureTheory.IsFiniteMeasure μ := by
    change MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (t ×ˢ t))
    rw [MeasureTheory.isFiniteMeasure_restrict]
    have hv : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
        MeasureTheory.volume.prod MeasureTheory.volume := rfl
    rw [hv, MeasureTheory.Measure.prod_prod]
    simp only [t, Real.volume_Ioo]
    apply ENNReal.mul_ne_top <;> simp
  have hKinterval (y z : ℝ) (hy : y ∈ t) (hz : z ∈ t) :
      K y z = c * (∫ x in (1 : ℝ)..R,
        f (2 * x) / ((y + x) * (x + z))) := by
    calc
      K y z = ∫ x in (1 : ℝ)..R,
          (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x + z))) * f (2 * x) := by
        dsimp [K]
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hR]
      _ = ∫ x in (1 : ℝ)..R,
          c * (f (2 * x) / ((y + x) * (x + z))) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ∈ Set.Icc (1 : ℝ) R := by
          simpa [Set.uIcc_of_le hR] using hx
        have hxy : 0 < x + y := by linarith [hx'.1, hy.1]
        have hxz : 0 < x + z := by linarith [hx'.1, hz.1]
        dsimp [c]
        field_simp [Real.pi_ne_zero, ne_of_gt hxy, ne_of_gt hxz,
          ne_of_gt (show 0 < y + x by linarith)]
        <;> ring
      _ = c * (∫ x in (1 : ℝ)..R,
          f (2 * x) / ((y + x) * (x + z))) := by
        rw [intervalIntegral.integral_const_mul]
  have hKbound : ∀ y ∈ t, ∀ z ∈ t,
      |K y z| ≤ c * (1 / ((1 + y) * (1 + z))) := by
    intro y hy z hz
    have hu : 0 ≤ y := by linarith [hy.1]
    have hv : 0 ≤ z := by linarith [hz.1]
    rw [hKinterval y z hy hz]
    rw [abs_mul, abs_of_pos (by positivity : 0 < c)]
    exact mul_le_mul_of_nonneg_left (hOsc y z hu hv) (by positivity)
  have hKsq : ∀ y ∈ t, ∀ z ∈ t,
      K y z ^ 2 ≤ c ^ 2 * F y * F z := by
    intro y hy z hz
    have hypos : 0 < y := by linarith [hy.1]
    have hzpos : 0 < z := by linarith [hz.1]
    have hGpos : 0 ≤ c * (G y * G z) := by
      have hcpos : 0 < c := by dsimp [c]; positivity
      have hGypos : 0 < G y := by dsimp [G]; positivity
      have hGzpos : 0 < G z := by dsimp [G]; positivity
      positivity
    have hbound : |K y z| ≤ c * (G y * G z) := by
      have h := hKbound y hy z hz
      have heq : 1 / ((1 + y) * (1 + z)) = G y * G z := by
        simp [G, one_div, mul_inv]
        <;> ring
      calc
        |K y z| ≤ c * (1 / ((1 + y) * (1 + z))) := h
        _ = c * (G y * G z) := by rw [heq]
    calc
      K y z ^ 2 = |K y z| ^ 2 := by rw [sq_abs]
      _ ≤ (c * (G y * G z)) ^ 2 := (sq_le_sq₀ (abs_nonneg _) hGpos).mpr hbound
      _ = c ^ 2 * F y * F z := by
        dsimp [F]
        ring
  have hFmeas : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      (1 / (Real.pi * (q.2 + q.1.1))) *
        (1 / (Real.pi * (q.2 + q.1.2))) * f (2 * q.2)) := by
    measurability
  have hFsm : MeasureTheory.StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
      (1 / (Real.pi * (q.2 + q.1.1))) *
        (1 / (Real.pi * (q.2 + q.1.2))) * f (2 * q.2)) :=
    hFmeas.stronglyMeasurable
  have hKsm : MeasureTheory.StronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2) := by
    have h := hFsm.integral_prod_right'
      (ν := MeasureTheory.volume.restrict (Set.Ioo (1 : ℝ) R))
    simpa [K] using h
  have hkernelBound : ∀ᵐ p ∂μ, ‖K p.1 p.2‖ ≤ c / 4 := by
    filter_upwards [MeasureTheory.ae_restrict_mem (htmeas.prod htmeas)] with p hp
    rcases hp with ⟨hy, hz⟩
    rw [Real.norm_eq_abs]
    have hy2 : 2 ≤ 1 + p.1 := by linarith [hy.1]
    have hz2 : 2 ≤ 1 + p.2 := by linarith [hz.1]
    have hGy : 0 ≤ G p.1 := by positivity
    have hGz : 0 ≤ G p.2 := by positivity
    have hGyle : G p.1 ≤ 1 / 2 := by
      have h := (inv_le_inv₀ (by positivity : (0 : ℝ) < 1 + p.1)
        (by norm_num : (0 : ℝ) < 2)).2 hy2
      simpa [G] using h
    have hGzle : G p.2 ≤ 1 / 2 := by
      have h := (inv_le_inv₀ (by positivity : (0 : ℝ) < 1 + p.2)
        (by norm_num : (0 : ℝ) < 2)).2 hz2
      simpa [G] using h
    have hprod : G p.1 * G p.2 ≤ 1 / 4 := by
      nlinarith
    have h := hKbound p.1 hy p.2 hz
    have heq : 1 / ((1 + p.1) * (1 + p.2)) = G p.1 * G p.2 := by
      simp [G, one_div, mul_inv]
      <;> ring
    calc
      |K p.1 p.2| ≤ c * (1 / ((1 + p.1) * (1 + p.2))) := h
      _ = c * (G p.1 * G p.2) := by rw [heq]
      _ ≤ c / 4 := by
        calc
          c * (G p.1 * G p.2) ≤ c * (1 / 4) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = c / 4 := by ring
  have hKlp : MeasureTheory.MemLp (fun p : ℝ × ℝ => K p.1 p.2) 2 μ := by
    exact @MeasureTheory.MemLp.of_bound (ℝ × ℝ) ℝ inferInstance 2 μ
      inferInstance hμ _ hKsm.aestronglyMeasurable (c / 4) hkernelBound
  have hIs : SphereLib.Analysis.IsHS t t K := by
    change MeasureTheory.MemLp (fun p : ℝ × ℝ => K p.1 p.2) 2 μ
    exact hKlp
  have hIntK : MeasureTheory.Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq hKlp
  have hMmeas : Measurable M := by
    dsimp [M, F, G, c]
    measurability
  have hMsm : MeasureTheory.StronglyMeasurable M := hMmeas.stronglyMeasurable
  have hMbound : ∀ᵐ p ∂μ, ‖M p‖ ≤ c ^ 2 := by
    filter_upwards [MeasureTheory.ae_restrict_mem (htmeas.prod htmeas)] with p hp
    rcases hp with ⟨hy, hz⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ M p)]
    have hy2 : 2 ≤ 1 + p.1 := by linarith [hy.1]
    have hz2 : 2 ≤ 1 + p.2 := by linarith [hz.1]
    have hGy : 0 ≤ G p.1 := by positivity
    have hGz : 0 ≤ G p.2 := by positivity
    have hGyle : G p.1 ≤ 1 / 2 := by
      have h := (inv_le_inv₀ (by positivity : (0 : ℝ) < 1 + p.1)
        (by norm_num : (0 : ℝ) < 2)).2 hy2
      simpa [G] using h
    have hGzle : G p.2 ≤ 1 / 2 := by
      have h := (inv_le_inv₀ (by positivity : (0 : ℝ) < 1 + p.2)
        (by norm_num : (0 : ℝ) < 2)).2 hz2
      simpa [G] using h
    dsimp [M, F]
    have hFyle : (G p.1) ^ 2 ≤ 1 := by nlinarith
    have hFzle : (G p.2) ^ 2 ≤ 1 := by nlinarith
    have hpos : 0 ≤ c ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hFyle hpos,
      mul_le_mul_of_nonneg_left hFzle hpos]
  letI : MeasureTheory.IsFiniteMeasure μ := hμ
  have hMlp : MeasureTheory.MemLp M 2 μ := by
    exact @MeasureTheory.MemLp.of_bound (ℝ × ℝ) ℝ inferInstance 2 μ
      inferInstance hμ _ hMsm.aestronglyMeasurable (c ^ 2) hMbound
  have hIntM : MeasureTheory.Integrable M μ := hMlp.integrable (by norm_num)
  clear hKinterval hKbound hFmeas hFsm hKsm hkernelBound hKlp
  clear hMmeas hMsm hMbound hMlp
  have hv : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
      MeasureTheory.volume.prod MeasureTheory.volume := rfl
  change MeasureTheory.Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2)
    (MeasureTheory.volume.restrict (t ×ˢ t)) at hIntK
  change MeasureTheory.Integrable M
    (MeasureTheory.volume.restrict (t ×ˢ t)) at hIntM
  rw [hv] at hIntK hIntM
  have hmono :
      (∫ p in t ×ˢ t, K p.1 p.2 ^ 2 ∂(MeasureTheory.volume.prod MeasureTheory.volume)) ≤
        ∫ p in t ×ˢ t, M p ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
    exact MeasureTheory.setIntegral_mono_on hIntK hIntM
      (htmeas.prod htmeas) (by
        intro p hp
        rcases hp with ⟨hy, hz⟩
        exact hKsq p.1 hy p.2 hz)
  have hfactor :
      (∫ p in t ×ˢ t, M p ∂(MeasureTheory.volume.prod MeasureTheory.volume)) =
        c ^ 2 * (∫ y in t, F y) ^ 2 := by
    calc
      (∫ p in t ×ˢ t, M p ∂(MeasureTheory.volume.prod MeasureTheory.volume)) =
          (∫ y in t, c ^ 2 * F y) * (∫ z in t, F z) := by
        simpa [M] using
          (MeasureTheory.setIntegral_prod_mul (fun y : ℝ => c ^ 2 * F y)
            (fun z : ℝ => F z) t t :
              (∫ p in t ×ˢ t, (c ^ 2 * F p.1) * F p.2
                ∂(MeasureTheory.volume.prod MeasureTheory.volume)) =
                (∫ y in t, c ^ 2 * F y) * (∫ z in t, F z))
      _ = c ^ 2 * (∫ y in t, F y) ^ 2 := by
        rw [MeasureTheory.integral_const_mul]
        ring
  have hFnonneg : 0 ≤ ∫ y in t, F y := by
    apply MeasureTheory.setIntegral_nonneg htmeas
    intro y hy
    positivity
  have hFbound : ∫ y in t, F y ≤ 1 / 2 := by
    simpa [t, F, G] using p160_weight_integral S hS
  have hsquare : (∫ y in t, F y) ^ 2 ≤ (1 / 2) ^ 2 :=
    (sq_le_sq₀ hFnonneg (by norm_num)).2 hFbound
  have hfinal : c ^ 2 * (∫ y in t, F y) ^ 2 ≤ 1 / (4 * Real.pi ^ 4) := by
    calc
      c ^ 2 * (∫ y in t, F y) ^ 2 ≤ c ^ 2 * (1 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ = 1 / (4 * Real.pi ^ 4) := by
        dsimp [c]
        field_simp [Real.pi_ne_zero]
        <;> ring
  constructor
  · simpa [t, K] using hIs
  · change (∫ p in t ×ˢ t, K p.1 p.2 ^ 2 ∂MeasureTheory.volume) ≤
      1 / (4 * Real.pi ^ 4)
    rw [hv]
    exact hmono.trans (hfactor ▸ hfinal)

theorem main :
    ∀ (R₁ R₂ : ℝ), 1 ≤ R₁ → 1 ≤ R₂ →
      (SphereLib.Analysis.IsHS (Set.Ioo 1 R₂) (Set.Ioo 1 R₂)
          (fun y z => ∫ x in Set.Ioo 1 R₁,
            (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x + z))) * Real.cos (2 * x)) ∧
        SphereLib.Analysis.hsNormSq (Set.Ioo 1 R₂) (Set.Ioo 1 R₂)
          (fun y z => ∫ x in Set.Ioo 1 R₁,
            (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x + z))) * Real.cos (2 * x)) ≤
          1 / (4 * Real.pi ^ 4)) ∧
      (SphereLib.Analysis.IsHS (Set.Ioo 1 R₂) (Set.Ioo 1 R₂)
          (fun y z => ∫ x in Set.Ioo 1 R₁,
            (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x + z))) * Real.sin (2 * x)) ∧
        SphereLib.Analysis.hsNormSq (Set.Ioo 1 R₂) (Set.Ioo 1 R₂)
          (fun y z => ∫ x in Set.Ioo 1 R₁,
            (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x + z))) * Real.sin (2 * x)) ≤
          1 / (4 * Real.pi ^ 4)) ∧
      (SphereLib.Analysis.IsHS (Set.Ioo 1 R₁) (Set.Ioo 1 R₁)
          (fun x x' => ∫ y in Set.Ioo 1 R₂,
            (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x' + y))) * Real.cos (2 * y)) ∧
        SphereLib.Analysis.hsNormSq (Set.Ioo 1 R₁) (Set.Ioo 1 R₁)
          (fun x x' => ∫ y in Set.Ioo 1 R₂,
            (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x' + y))) * Real.cos (2 * y)) ≤
          1 / (4 * Real.pi ^ 4)) ∧
      (SphereLib.Analysis.IsHS (Set.Ioo 1 R₁) (Set.Ioo 1 R₁)
          (fun x x' => ∫ y in Set.Ioo 1 R₂,
            (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x' + y))) * Real.sin (2 * y)) ∧
        SphereLib.Analysis.hsNormSq (Set.Ioo 1 R₁) (Set.Ioo 1 R₁)
          (fun x x' => ∫ y in Set.Ioo 1 R₂,
            (1 / (Real.pi * (x + y))) * (1 / (Real.pi * (x' + y))) * Real.sin (2 * y)) ≤
          1 / (4 * Real.pi ^ 4)) := by
  intro R₁ R₂ hR₁ hR₂
  have hcos1 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |∫ x in (1 : ℝ)..R₁, Real.cos (2 * x) / ((u + x) * (x + v))| ≤
        1 / ((1 + u) * (1 + v)) := by
    intro u v hu hv
    exact (SphereLib.Analysis.Internal.OscillatoryBound.Proof.main R₁ u v hR₁ hu hv).1
  have hsin1 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |∫ x in (1 : ℝ)..R₁, Real.sin (2 * x) / ((u + x) * (x + v))| ≤
        1 / ((1 + u) * (1 + v)) := by
    intro u v hu hv
    exact (SphereLib.Analysis.Internal.OscillatoryBound.Proof.main R₁ u v hR₁ hu hv).2
  have hcos2 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |∫ x in (1 : ℝ)..R₂, Real.cos (2 * x) / ((u + x) * (x + v))| ≤
        1 / ((1 + u) * (1 + v)) := by
    intro u v hu hv
    exact (SphereLib.Analysis.Internal.OscillatoryBound.Proof.main R₂ u v hR₂ hu hv).1
  have hsin2 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |∫ x in (1 : ℝ)..R₂, Real.sin (2 * x) / ((u + x) * (x + v))| ≤
        1 / ((1 + u) * (1 + v)) := by
    intro u v hu hv
    exact (SphereLib.Analysis.Internal.OscillatoryBound.Proof.main R₂ u v hR₂ hu hv).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact p160_osc_kernel R₁ R₂ hR₁ hR₂ Real.cos Real.continuous_cos.measurable hcos1
  · exact p160_osc_kernel R₁ R₂ hR₁ hR₂ Real.sin Real.continuous_sin.measurable hsin1
  · simpa [add_comm, add_left_comm, add_assoc] using
      (p160_osc_kernel R₂ R₁ hR₂ hR₁ Real.cos Real.continuous_cos.measurable hcos2)
  · simpa [add_comm, add_left_comm, add_assoc] using
      (p160_osc_kernel R₂ R₁ hR₂ hR₁ Real.sin Real.continuous_sin.measurable hsin2)


end SphereLib.Slepian.Internal.SincModelMoments.CrossTerms.VertexBound.Proof
