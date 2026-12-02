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
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! The proof of `TotalVariance.ProjectOde.PhiIbp`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PhiIbp

theorem main : SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs.poPhiIbp := by
  intro g m hg hper
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hgd' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hg'cd : ContDiff ℝ 1 (deriv g) := by
    exact hg.deriv' (n := 1)
  have hshift : (fun x : ℝ => g (x + 2 * Real.pi)) = g := funext hper
  have hshiftD := congrArg deriv hshift
  have hshiftD0 := congrFun hshiftD 0
  have hshift_comm : (fun x : ℝ => g (2 * Real.pi + x)) =
      (fun x : ℝ => g (x + 2 * Real.pi)) := by
    funext x
    congr 1
    ring
  have hshiftD_at : deriv (fun x : ℝ => g (2 * Real.pi + x)) 0 = deriv g (2 * Real.pi) := by
    simpa using
      (DifferentiableAt.deriv_comp_add_smul (f := g) (x := 2 * Real.pi)
        (t := (0 : ℝ)) (y := (1 : ℝ)) (by simpa using hgd (2 * Real.pi)))
  have hperiodD : deriv g (2 * Real.pi) = deriv g 0 := by
    calc
      deriv g (2 * Real.pi) = deriv (fun x : ℝ => g (2 * Real.pi + x)) 0 := hshiftD_at.symm
      _ = deriv (fun x : ℝ => g (x + 2 * Real.pi)) 0 := by rw [hshift_comm]
      _ = deriv g 0 := hshiftD0
  have hcosEnd : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
    simpa using Real.cos_nat_mul_two_pi m
  have hsinEnd : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_nat_mul_two_pi 0 m
  have hcosD : ∀ x : ℝ,
      HasDerivAt (fun x : ℝ => Real.cos ((m : ℝ) * x))
        (-(m : ℝ) * Real.sin ((m : ℝ) * x)) x := by
    intro x
    convert (Real.hasDerivAt_cos ((m : ℝ) * x)).comp x
      (hasDerivAt_const_mul (m : ℝ)) using 1
    · ext y
      rfl
    · ring
  have hsinD : ∀ x : ℝ,
      HasDerivAt (fun x : ℝ => Real.sin ((m : ℝ) * x))
        ((m : ℝ) * Real.cos ((m : ℝ) * x)) x := by
    intro x
    convert (Real.hasDerivAt_sin ((m : ℝ) * x)).comp x
      (hasDerivAt_const_mul (m : ℝ)) using 1
    · ext y
      rfl
    · ring
  have hgD : ∀ x : ℝ, HasDerivAt g (deriv g x) x := by
    intro x
    simpa using (hgd x).hasDerivAt
  have hg'D : ∀ x : ℝ, HasDerivAt (deriv g) (deriv (deriv g) x) x := by
    intro x
    simpa using (hgd' x).hasDerivAt
  have hcosInt : IntervalIntegrable
      (fun x : ℝ => -(m : ℝ) * Real.sin ((m : ℝ) * x)) MeasureTheory.volume
      0 (2 * Real.pi) := by
    exact (show Continuous (fun x : ℝ => -(m : ℝ) * Real.sin ((m : ℝ) * x)) by fun_prop)
      |>.intervalIntegrable 0 (2 * Real.pi)
  have hsinInt : IntervalIntegrable
      (fun x : ℝ => (m : ℝ) * Real.cos ((m : ℝ) * x)) MeasureTheory.volume
      0 (2 * Real.pi) := by
    exact (show Continuous (fun x : ℝ => (m : ℝ) * Real.cos ((m : ℝ) * x)) by fun_prop)
      |>.intervalIntegrable 0 (2 * Real.pi)
  have hgInt : IntervalIntegrable (deriv g) MeasureTheory.volume 0 (2 * Real.pi) := by
    exact (hg.continuous_deriv (by norm_num)).intervalIntegrable 0 (2 * Real.pi)
  have hg'Int : IntervalIntegrable (deriv (deriv g)) MeasureTheory.volume
      0 (2 * Real.pi) := by
    exact (hg'cd.continuous_deriv (by norm_num)).intervalIntegrable 0 (2 * Real.pi)
  have hparts1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (u := fun x : ℝ => Real.cos ((m : ℝ) * x))
    (u' := fun x : ℝ => -(m : ℝ) * Real.sin ((m : ℝ) * x))
    (v := deriv g) (v' := deriv (deriv g))
    (fun x _ => hcosD x) (fun x _ => hg'D x) hcosInt hg'Int
  have hparts2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (u := fun x : ℝ => Real.sin ((m : ℝ) * x))
    (u' := fun x : ℝ => (m : ℝ) * Real.cos ((m : ℝ) * x))
    (v := g) (v' := deriv g)
    (fun x _ => hsinD x) (fun x _ => hgD x) hsinInt hgInt
  have hbound1 : Real.cos ((m : ℝ) * (2 * Real.pi)) * deriv g (2 * Real.pi) -
      Real.cos ((m : ℝ) * 0) * deriv g 0 = 0 := by
    rw [hcosEnd, mul_zero, Real.cos_zero, hperiodD]
    ring
  have hbound2 : Real.sin ((m : ℝ) * (2 * Real.pi)) * g (2 * Real.pi) -
      Real.sin ((m : ℝ) * 0) * g 0 = 0 := by
    rw [hsinEnd, mul_zero, Real.sin_zero]
    ring
  have hfactor1 : (∫ x in (0 : ℝ)..(2 * Real.pi),
        (-(m : ℝ) * Real.sin ((m : ℝ) * x)) * deriv g x) =
      -(m : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((m : ℝ) * x) * deriv g x := by
    calc
      _ = ∫ x in (0 : ℝ)..(2 * Real.pi),
          (-(m : ℝ)) * (Real.sin ((m : ℝ) * x) * deriv g x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hfactor2 : (∫ x in (0 : ℝ)..(2 * Real.pi),
        ((m : ℝ) * Real.cos ((m : ℝ) * x)) * g x) =
      (m : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        g x * Real.cos ((m : ℝ) * x) := by
    calc
      _ = ∫ x in (0 : ℝ)..(2 * Real.pi),
          (m : ℝ) * (Real.cos ((m : ℝ) * x) * g x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      _ = (m : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((m : ℝ) * x) * g x := by rw [intervalIntegral.integral_const_mul]
      _ = (m : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
          g x * Real.cos ((m : ℝ) * x) := by
        congr 1
        apply intervalIntegral.integral_congr
        intro x hx
        ring
  have hfirst : (∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv g) x * Real.cos ((m : ℝ) * x)) =
      (m : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((m : ℝ) * x) * deriv g x := by
    calc
      _ = ∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((m : ℝ) * x) * deriv (deriv g) x := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      _ = Real.cos ((m : ℝ) * (2 * Real.pi)) * deriv g (2 * Real.pi) -
          Real.cos ((m : ℝ) * 0) * deriv g 0 -
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            (-(m : ℝ) * Real.sin ((m : ℝ) * x)) * deriv g x := hparts1
      _ = (m : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.sin ((m : ℝ) * x) * deriv g x := by rw [hbound1, hfactor1]; ring
  have hsecond : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((m : ℝ) * x) * deriv g x) =
      -(m : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        g x * Real.cos ((m : ℝ) * x) := by
    calc
      _ = Real.sin ((m : ℝ) * (2 * Real.pi)) * g (2 * Real.pi) -
          Real.sin ((m : ℝ) * 0) * g 0 -
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            ((m : ℝ) * Real.cos ((m : ℝ) * x)) * g x := hparts2
      _ = -(m : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
          g x * Real.cos ((m : ℝ) * x) := by rw [hbound2, hfactor2]; ring
  calc
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv g) x * Real.cos ((m : ℝ) * x)) =
      (m : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((m : ℝ) * x) * deriv g x := hfirst
    _ = -((m : ℝ) ^ 2) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        g x * Real.cos ((m : ℝ) * x) := by rw [hsecond]; ring


end SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PhiIbp
