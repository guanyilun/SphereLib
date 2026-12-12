import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.CapMoments.RotatedCapMomentInvariance
import SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling
open Matrix

/-! leaf SPHROT_whole of blueprint SPHROT -/

namespace SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral

-- SPHROT_whole: rotation invariance of the (theta, phi) chart integral.
-- Route: identify the chart integral with the spherical measure `rcMu`
-- (pushforward of `sin θ dθ dφ` by the point map `rcPoint`) and use the
-- rotation invariance `rc_mu_invariant` proved in SphereLib's ROTCAP.

theorem sphrot_dot (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : Vᵀ * V = 1) (y : Fin 3 → ℝ) :
    ∑ i : Fin 3, (V *ᵥ y) i ^ 2 = ∑ i : Fin 3, y i ^ 2 := by
  have key : (V *ᵥ y) ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ y := by
    have e2 : (V *ᵥ y) ᵥ* V = Vᵀ *ᵥ (V *ᵥ y) := by
      have h : (V *ᵥ y) ᵥ* V = (V *ᵥ y) ᵥ* Vᵀᵀ := by rw [Matrix.transpose_transpose]
      rw [h]
      exact Matrix.vecMul_transpose Vᵀ (V *ᵥ y)
    calc (V *ᵥ y) ⬝ᵥ (V *ᵥ y) = ((V *ᵥ y) ᵥ* V) ⬝ᵥ y := Matrix.dotProduct_mulVec (V *ᵥ y) V y
      _ = (Vᵀ *ᵥ (V *ᵥ y)) ⬝ᵥ y := by rw [e2]
      _ = ((Vᵀ * V) *ᵥ y) ⬝ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = (1 *ᵥ y) ⬝ᵥ y := by rw [hV]
      _ = y ⬝ᵥ y := by rw [Matrix.one_mulVec]
  have a : ∑ i : Fin 3, (V *ᵥ y) i ^ 2 = (V *ᵥ y) ⬝ᵥ (V *ᵥ y) := by
    show ∑ i : Fin 3, (V *ᵥ y) i ^ 2 = ∑ i : Fin 3, (V *ᵥ y) i * (V *ᵥ y) i
    exact Finset.sum_congr rfl (fun i _ => sq ((V *ᵥ y) i))
  have b : y ⬝ᵥ y = ∑ i : Fin 3, y i ^ 2 := by
    show (∑ i : Fin 3, y i * y i) = ∑ i : Fin 3, y i ^ 2
    exact Finset.sum_congr rfl (fun i _ => (sq (y i)).symm)
  calc ∑ i : Fin 3, (V *ᵥ y) i ^ 2 = (V *ᵥ y) ⬝ᵥ (V *ᵥ y) := a
    _ = y ⬝ᵥ y := key
    _ = ∑ i : Fin 3, y i ^ 2 := b

theorem sphrot_norm (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : Vᵀ * V = 1)
    (x : EuclideanSpace ℝ (Fin 3)) : ‖Matrix.toLpLin 2 2 V x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  exact sphrot_dot V hV (WithLp.ofLp x)

theorem sphrot_iso (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : Vᵀ * V = 1) :
    ∃ R : SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV ≃ₗᵢ[ℝ]
        SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV,
      ∀ x : Fin 3 → ℝ, WithLp.ofLp (R (WithLp.toLp 2 x)) = V *ᵥ x := by
  refine ⟨(LinearIsometry.mk (Matrix.toLpLin 2 2 V) (sphrot_norm V hV)).toLinearIsometryEquiv
    rfl, ?_⟩
  intro x
  simp [LinearIsometry.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

theorem sphrot_cont_sphere : Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [SphereLib.Slepian.toSphere] <;> fun_prop

theorem main : ∀ (V : Matrix (Fin 3) (Fin 3) ℝ) (G : (Fin 3 → ℝ) → ℝ),
    V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    Measurable G → (∃ B, ∀ x, |G x| ≤ B) →
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ := by
  intro V G hV hGm hGb
  obtain ⟨B, hB⟩ := hGb
  have hb0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hVt : Vᵀ * V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := V)).mp
      ((Matrix.mem_specialOrthogonalGroup_iff (A := V)).mp hV |>.1)
  obtain ⟨R, hR⟩ := sphrot_iso V hVt
  -- pointwise identification of the rotated integrand
  have pt0 : ∀ p : ℝ × ℝ,
      WithLp.ofLp (R (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p))
        = V *ᵥ SphereLib.Slepian.toSphere p.1 p.2 := by
    intro p
    have h : SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p
        = WithLp.toLp 2 (SphereLib.Slepian.toSphere p.1 p.2) := rfl
    rw [h, hR]
  have pt : ∀ p : ℝ × ℝ, G (V *ᵥ SphereLib.Slepian.toSphere p.1 p.2)
      = G (WithLp.ofLp (R (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p))) := by
    intro p
    rw [pt0 p]
  have ptd : ∀ p : ℝ × ℝ, G (SphereLib.Slepian.toSphere p.1 p.2)
      = G (WithLp.ofLp (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p)) := by
    intro p
    have h : WithLp.ofLp (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p)
        = SphereLib.Slepian.toSphere p.1 p.2 := rfl
    rw [h]
  -- finite measure facts
  have hfin : MeasureTheory.IsFiniteMeasure
      (SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox) := by
    rw [← SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_eq]
    exact SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_finite
  haveI := hfin
  -- integrability of both box integrands
  have hcontV : Continuous (fun p : ℝ × ℝ => V *ᵥ SphereLib.Slepian.toSphere p.1 p.2) :=
    (continuous_const : Continuous (fun _ : ℝ × ℝ => V)).matrix_mulVec sphrot_cont_sphere
  have hboundV : ∀ p : ℝ × ℝ,
      |G (V *ᵥ SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1| ≤ B := by
    intro p
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hB _)
  have hIntV : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => G (V *ᵥ SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1)
      (SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox) :=
    MeasureTheory.Integrable.of_bound
      (((hGm.comp hcontV.measurable).mul
        (Real.continuous_sin.comp continuous_fst).measurable).aestronglyMeasurable) B
      (Filter.Eventually.of_forall (fun p => by rw [Real.norm_eq_abs]; exact hboundV p))
  have hbound0 : ∀ p : ℝ × ℝ,
      |G (SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1| ≤ B := by
    intro p
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hB _)
  have hInt0 : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => G (SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1)
      (SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox) :=
    MeasureTheory.Integrable.of_bound
      (((hGm.comp sphrot_cont_sphere.measurable).mul
        (Real.continuous_sin.comp continuous_fst).measurable).aestronglyMeasurable) B
      (Filter.Eventually.of_forall (fun p => by rw [Real.norm_eq_abs]; exact hbound0 p))
  -- measurability of the two integrands on RcV
  have hcofm : Measurable
      (WithLp.ofLp : SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV → Fin 3 → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable
  have hm1 : Measurable
      (fun x : SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV => G (WithLp.ofLp (R x))) :=
    hGm.comp (hcofm.comp R.continuous.measurable)
  have hm0 : Measurable
      (fun x : SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV => G (WithLp.ofLp x)) :=
    hGm.comp hcofm
  -- left side equals the rcAng integral of the rotated integrand
  have hL : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      = ∫ p : ℝ × ℝ, G (WithLp.ofLp (R (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p)))
          ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng := by
    have e1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
        = ∫ p : ℝ × ℝ, G (V *ᵥ SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1
            ∂SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox :=
      (SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.s_box_eval _ hIntV).symm
    have e2 : (∫ p : ℝ × ℝ, G (V *ᵥ SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1
            ∂SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox)
        = ∫ p : ℝ × ℝ, G (V *ᵥ SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1
            ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase := by
      rw [← SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_eq]
    have e3 : (∫ p : ℝ × ℝ, G (V *ᵥ SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1
            ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase)
        = ∫ p : ℝ × ℝ, G (V *ᵥ SphereLib.Slepian.toSphere p.1 p.2)
            ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng :=
      (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_int
        (fun p : ℝ × ℝ => G (V *ᵥ SphereLib.Slepian.toSphere p.1 p.2))).symm
    refine e1.trans (e2.trans (e3.trans ?_))
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall pt)
  -- right side equals the rcAng integral of the plain integrand
  have hRt : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      = ∫ p : ℝ × ℝ, G (WithLp.ofLp (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p))
          ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng := by
    have e1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
        = ∫ p : ℝ × ℝ, G (SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1
            ∂SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox :=
      (SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.s_box_eval _ hInt0).symm
    have e2 : (∫ p : ℝ × ℝ, G (SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1
            ∂SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox)
        = ∫ p : ℝ × ℝ, G (SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1
            ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase := by
      rw [← SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_eq]
    have e3 : (∫ p : ℝ × ℝ, G (SphereLib.Slepian.toSphere p.1 p.2) * Real.sin p.1
            ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBase)
        = ∫ p : ℝ × ℝ, G (SphereLib.Slepian.toSphere p.1 p.2)
            ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng :=
      (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_int
        (fun p : ℝ × ℝ => G (SphereLib.Slepian.toSphere p.1 p.2))).symm
    refine e1.trans (e2.trans (e3.trans ?_))
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ptd)
  -- middle: rotation invariance of rcMu
  have hMid : (∫ p : ℝ × ℝ, G (WithLp.ofLp (R (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p)))
          ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng)
      = ∫ p : ℝ × ℝ, G (WithLp.ofLp (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p))
          ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng := by
    have m1 : (∫ p : ℝ × ℝ,
          G (WithLp.ofLp (R (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p)))
          ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng)
        = ∫ x : SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV,
            G (WithLp.ofLp (R x)) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcMu :=
      (MeasureTheory.integral_map
        SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint_cont.measurable.aemeasurable
        hm1.aestronglyMeasurable).symm
    have m2 : (∫ x : SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV,
            G (WithLp.ofLp (R x)) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcMu)
        = ∫ y : SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV, G (WithLp.ofLp y)
            ∂(MeasureTheory.Measure.map (⇑R) SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcMu) :=
      (MeasureTheory.integral_map R.continuous.measurable.aemeasurable
        hm0.aestronglyMeasurable).symm
    have m3 : (MeasureTheory.Measure.map (⇑R)
        SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcMu)
        = SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcMu :=
      SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_mu_invariant R
    have m4 : (∫ y : SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV,
            G (WithLp.ofLp y) ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcMu)
        = ∫ p : ℝ × ℝ, G (WithLp.ofLp (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint p))
            ∂SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng :=
      MeasureTheory.integral_map
        SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint_cont.measurable.aemeasurable
        hm0.aestronglyMeasurable
    refine m1.trans (m2.trans ?_)
    rw [m3]
    exact m4
  exact hL.trans (hMid.trans hRt.symm)


end SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
