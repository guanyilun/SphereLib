import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCrossingBound.Defs
open Matrix
open SphereLib.Internal.Region.C2DomainCrossingBound.Defs

/-! leaf C2CROSS2_c2_chain of blueprint C2CROSS2 -/

namespace SphereLib.Internal.Region.C2DomainCrossingBound.SmoothTransitionGradientScale

theorem c2_smooth_fderiv (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (x : Fin 3 → ℝ)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2Smooth f ε) x =
      (deriv Real.smoothTransition (f x / ε + 1 / 2) / ε) • fderiv ℝ f x := by
  have hinner : HasFDerivAt (fun y : Fin 3 → ℝ => f y / ε + 1 / 2)
      (ε⁻¹ • fderiv ℝ f x) x :=
    (hf.hasFDerivAt.mul_const ε⁻¹).add_const (1 / 2)
  have hS : DifferentiableAt ℝ Real.smoothTransition (f x / ε + 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt
  have h2 : fderiv ℝ
        (Real.smoothTransition ∘ (fun y : Fin 3 → ℝ => f y / ε + 1 / 2)) x =
      deriv Real.smoothTransition (f x / ε + 1 / 2) • (ε⁻¹ • fderiv ℝ f x) :=
    (hS.hasDerivAt.comp_hasFDerivAt x hinner).fderiv
  rw [smul_smul, ← div_eq_mul_inv] at h2
  have h4 : (Real.smoothTransition ∘ (fun y : Fin 3 → ℝ => f y / ε + 1 / 2))
      = (fun y : Fin 3 → ℝ => Real.smoothTransition (f y / ε + 1 / 2)) := rfl
  rw [h4] at h2
  have h5 : (fun y : Fin 3 → ℝ => Real.smoothTransition (f y / ε + 1 / 2))
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2Smooth f ε := rfl
  rw [h5] at h2
  exact h2

theorem c2_smooth_deriv_nonneg (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (x : Fin 3 → ℝ) :
    0 ≤ deriv Real.smoothTransition (f x / ε + 1 / 2) :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem c2_sqrt_scale (a : Fin 3 → ℝ) (b c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt ((∑ i : Fin 3, (c * a i) ^ 2) - (c * b) ^ 2) =
      c * Real.sqrt ((∑ i : Fin 3, a i ^ 2) - b ^ 2) := by
  have hs : (∑ i : Fin 3, (c * a i) ^ 2) - (c * b) ^ 2
      = c ^ 2 * ((∑ i : Fin 3, a i ^ 2) - b ^ 2) := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, ← mul_sub]
  rw [hs, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem main (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (x : Fin 3 → ℝ)
    (hf : ContDiff ℝ 2 f) (hε : 0 < ε) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2Sgrad
        (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2Smooth f ε) x =
      deriv Real.smoothTransition (f x / ε + 1 / 2) / ε *
        SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2Sgrad f x := by
  have hdf : DifferentiableAt ℝ f x :=
    (hf.differentiable (by norm_num)).differentiableAt
  have happ : ∀ v : Fin 3 → ℝ,
      fderiv ℝ (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2Smooth f ε) x v =
        (deriv Real.smoothTransition (f x / ε + 1 / 2) / ε) * fderiv ℝ f x v := by
    intro v
    rw [c2_smooth_fderiv f ε x hdf]
    simp only [smul_apply, smul_eq_mul]
  have hc : 0 ≤ deriv Real.smoothTransition (f x / ε + 1 / 2) / ε :=
    div_nonneg (c2_smooth_deriv_nonneg f ε x) hε.le
  change Real.sqrt ((∑ i : Fin 3,
      (fderiv ℝ (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2Smooth f ε) x (Pi.single i 1)) ^ 2)
        - (fderiv ℝ (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2Smooth f ε) x x) ^ 2)
      = deriv Real.smoothTransition (f x / ε + 1 / 2) / ε *
        Real.sqrt ((∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2)
          - (fderiv ℝ f x x) ^ 2)
  simp only [happ]
  exact c2_sqrt_scale (fun i => fderiv ℝ f x (Pi.single i 1))
    (fderiv ℝ f x x) (deriv Real.smoothTransition (f x / ε + 1 / 2) / ε) hc


end SphereLib.Internal.Region.C2DomainCrossingBound.SmoothTransitionGradientScale
