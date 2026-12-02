import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! Internal: machine-found (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner
open SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! The proof of `IntegralOrthogonality.Sturm`. -/

namespace SphereLib.Wigner.Internal.IntegralOrthogonality.Sturm

lemma wsDeriv (f g : ℝ → ℝ) (x : ℝ) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hdf : DifferentiableAt ℝ (deriv f) x) (hdg : DifferentiableAt ℝ (deriv g) x) :
    deriv (fun b => f b * (Real.sin b * deriv g b) - g b * (Real.sin b * deriv f b)) x =
      deriv f x * (Real.sin x * deriv g x) + f x * deriv (fun b => Real.sin b * deriv g b) x -
        (deriv g x * (Real.sin x * deriv f x) + g x * deriv (fun b => Real.sin b * deriv f b) x) := by
  have h1 : DifferentiableAt ℝ (fun b => f b * (Real.sin b * deriv g b)) x :=
    (hf.mul (Real.differentiableAt_sin.mul hdg))
  have h2 : DifferentiableAt ℝ (fun b => g b * (Real.sin b * deriv f b)) x :=
    (hg.mul (Real.differentiableAt_sin.mul hdf))
  have h3 : deriv (fun b => f b * (Real.sin b * deriv g b) - g b * (Real.sin b * deriv f b)) x =
      deriv (fun b => f b * (Real.sin b * deriv g b)) x - deriv (fun b => g b * (Real.sin b * deriv f b)) x :=
    deriv_fun_sub h1 h2
  have h4 : deriv (fun b => f b * (Real.sin b * deriv g b)) x =
      deriv f x * (Real.sin x * deriv g x) + f x * deriv (fun b => Real.sin b * deriv g b) x :=
    deriv_fun_mul hf (Real.differentiableAt_sin.mul hdg)
  have h5 : deriv (fun b => g b * (Real.sin b * deriv f b)) x =
      deriv g x * (Real.sin x * deriv f x) + g x * deriv (fun b => Real.sin b * deriv f b) x :=
    deriv_fun_mul hg (Real.differentiableAt_sin.mul hdf)
  rw [h3, h4, h5]

theorem main : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woSturm := by
  intro f g V lf lg hf hg hne hfd hgd
  set W : ℝ → ℝ := fun b => f b * (Real.sin b * deriv g b) - g b * (Real.sin b * deriv f b) with hWdef
  have hfD : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgD : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdfD : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hdgD : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hfC : Continuous f := hf.continuous
  have hgC : Continuous g := hg.continuous
  have hdfC : Continuous (deriv f) := hdfD.continuous
  have hdgC : Continuous (deriv g) := hdgD.continuous
  have hWdiff : ∀ x, DifferentiableAt ℝ W x := by
    intro x
    show DifferentiableAt ℝ (fun b => f b * (Real.sin b * deriv g b) - g b * (Real.sin b * deriv f b)) x
    exact (((hfD x).mul (Real.differentiableAt_sin.mul (hdgD x))).hasDerivAt.sub
      (((hgD x).mul (Real.differentiableAt_sin.mul (hdfD x))).hasDerivAt)).differentiableAt
  have hWcont : Continuous W := by
    show Continuous (fun b => f b * (Real.sin b * deriv g b) - g b * (Real.sin b * deriv f b))
    exact (hfC.mul (Real.continuous_sin.mul hdgC)).sub (hgC.mul (Real.continuous_sin.mul hdfC))
  have hW0 : W 0 = 0 := by
    show (fun b => f b * (Real.sin b * deriv g b) - g b * (Real.sin b * deriv f b)) 0 = 0
    simp
  have hWpi : W Real.pi = 0 := by
    show (fun b => f b * (Real.sin b * deriv g b) - g b * (Real.sin b * deriv f b)) Real.pi = 0
    simp
  have hWderiv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      deriv W x = (lf - lg) * (f x * g x * Real.sin x) := by
    intro x hx
    show deriv (fun b => f b * (Real.sin b * deriv g b) - g b * (Real.sin b * deriv f b)) x =
      (lf - lg) * (f x * g x * Real.sin x)
    rw [wsDeriv f g x (hfD x) (hgD x) (hdfD x) (hdgD x), hfd x hx, hgd x hx]
    ring
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt W ((lf - lg) * (f x * g x * Real.sin x)) x := by
    intro x hx
    have h := (hWdiff x).hasDerivAt
    rw [hWderiv x hx] at h
    exact h
  have hcont : ContinuousOn W (Set.Icc (0 : ℝ) Real.pi) := hWcont.continuousOn
  have hKcont : Continuous (fun x => (lf - lg) * (f x * g x * Real.sin x)) :=
    (continuous_const : Continuous fun _ => lf - lg).mul ((hfC.mul hgC).mul Real.continuous_sin)
  have hint : IntervalIntegrable (fun x => (lf - lg) * (f x * g x * Real.sin x))
      MeasureTheory.volume 0 Real.pi :=
    hKcont.intervalIntegrable 0 Real.pi
  have hftc : ∫ y in (0 : ℝ)..Real.pi, (lf - lg) * (f y * g y * Real.sin y) = W Real.pi - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hcont hderiv hint
  have hI : ∫ y in (0 : ℝ)..Real.pi, (lf - lg) * (f y * g y * Real.sin y) = 0 := by
    rw [hftc, hWpi, hW0]
    simp
  have hcm : ∫ β in (0 : ℝ)..Real.pi, (lf - lg) * (f β * g β * Real.sin β) =
      (lf - lg) * ∫ β in (0 : ℝ)..Real.pi, f β * g β * Real.sin β :=
    intervalIntegral.integral_const_mul (lf - lg) (fun β => f β * g β * Real.sin β)
  have hmul : (lf - lg) * ∫ β in (0 : ℝ)..Real.pi, f β * g β * Real.sin β = 0 := by
    rw [← hcm]
    exact hI
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)


end SphereLib.Wigner.Internal.IntegralOrthogonality.Sturm
