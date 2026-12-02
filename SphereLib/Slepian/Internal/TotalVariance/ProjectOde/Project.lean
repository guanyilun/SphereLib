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
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.DerivUnder

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! The proof of `TotalVariance.ProjectOde.Project`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Project

theorem main :
    SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs.poSmooth →
    SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs.poDerivUnder →
    SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs.poPhiIbp →
    ∀ (l m : ℕ) (x : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        (1 - y^2) * deriv (deriv (fun z => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x z φ))) y -
          2 * y * deriv (fun z => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x z φ)) y +
          deriv (deriv (fun a => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y a))) φ / (1 - y^2) =
          -SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) →
      ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        (1 - y^2) * deriv (deriv (fun y => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m)) y -
          2 * y * deriv (fun y => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m) y -
          (m : ℝ)^2 * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m / (1 - y^2) =
          -SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m := by
  intro hs hdu hibp l m x hx hpde y hy
  let F : ℝ → ℝ → ℝ := fun y φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)
  let C : ℝ → ℝ := fun φ => Real.cos ((m : ℝ) * φ)
  let G : ℝ × ℝ → ℝ := fun z => F z.1 z.2 * C z.2
  let A : ℝ → ℝ := fun yy => ∫ φ in (0 : ℝ)..(2 * Real.pi), G (yy, φ)
  let I0 : ℝ := ∫ φ in (0 : ℝ)..(2 * Real.pi), F y φ * C φ
  let I1 : ℝ := ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (fun z => F z φ) y * C φ
  let I2 : ℝ := ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun z => F z φ)) y * C φ
  let J : ℝ := ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun a => F y a)) φ * C φ
  have hF : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x z.1 z.2)) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := hs l x hx
  have hC : ContDiff ℝ 2 (fun z : ℝ × ℝ => C z.2) := by
    dsimp [C]
    fun_prop
  have hG : ContDiffOn ℝ 2 G (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
    dsimp [G, F]
    exact hF.mul hC.contDiffOn
  have hInt := hdu G (Set.Ioo (-1 : ℝ) 1) 0 (2 * Real.pi) isOpen_Ioo hG y hy
  have hD1 : ∀ φ, deriv (fun z => G (z, φ)) y = deriv (fun z => F z φ) y * C φ := by
    intro φ
    simp [G, deriv_mul_const_field]
  have hD2 : ∀ φ, deriv (deriv (fun z => G (z, φ))) y = deriv (deriv (fun z => F z φ)) y * C φ := by
    intro φ
    have hfun : (fun z : ℝ => deriv (fun u => G (u, φ)) z) = (fun z => deriv (fun u => F u φ) z * C φ) := by
      funext z
      simp [G, deriv_mul_const_field]
    change deriv (fun z => deriv (fun u => G (u, φ)) z) y = deriv (deriv (fun z => F z φ)) y * C φ
    rw [hfun]
    simp [deriv_mul_const_field]
  have hA1 : deriv A y = I1 := by
    simpa [A, G, hD1] using hInt.1
  have hA2 : deriv (deriv A) y = I2 := by
    simpa [A, G, hD2] using hInt.2
  have hcoef : (fun yy => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef (fun φ => F yy φ) m) = (fun yy => A yy / (2 * Real.pi)) := by
    funext yy
    rfl
  have hc1 : deriv (fun yy => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef (fun φ => F yy φ) m) y = I1 / (2 * Real.pi) := by
    rw [hcoef, deriv_div_const, hA1]
  have hc2 : deriv (deriv (fun yy => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef (fun φ => F yy φ) m)) y = I2 / (2 * Real.pi) := by
    rw [hcoef]
    change deriv (fun yy => deriv (fun z => A z / (2 * Real.pi)) yy) y = I2 / (2 * Real.pi)
    have hfun : (fun yy => deriv (fun z => A z / (2 * Real.pi)) yy) = (fun yy => deriv A yy / (2 * Real.pi)) := by
      funext yy
      exact deriv_div_const (2 * Real.pi)
    rw [hfun, deriv_div_const, hA2]
  let P : ℝ × ℝ → ℝ := fun p => F p.1 p.2
  let e : ℝ × ℝ := (1, 0)
  let K : ℝ × ℝ → ℝ := fun p => fderiv ℝ P p e
  have hP : ContDiffOn ℝ 2 P (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
    dsimp [P, F]
    exact hF
  have hS : IsOpen (Set.Ioo (-1 : ℝ) (1 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hK : ContDiffOn ℝ 1 K (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
    dsimp [K]
    exact (hP.fderiv_of_isOpen hS (by norm_num)).clm_apply (by fun_prop)
  have hDlocal : ∀ z, z ∈ Set.Ioo (-1 : ℝ) 1 → ∀ φ,
      deriv (fun u => F u φ) z = K (z, φ) := by
    intro z hz φ
    have hslice := SphereLib.Slepian.Internal.TotalVariance.ProjectOde.DerivUnder.poDerivUnder_slice
      P (Set.Ioo (-1 : ℝ) 1) isOpen_Ioo (hP.of_le (by norm_num)) z φ hz
    change deriv (fun u => F u φ) z = K (z, φ)
    exact hslice.deriv
  have hKline : Continuous (fun φ => K (y, φ)) := by
    have hcomp := hK.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (by intro φ; exact ⟨hy, trivial⟩)
    exact hcomp
  have hLcont : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ K p e) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
    exact (hK.continuousOn_fderiv_of_isOpen hS (by norm_num)).clm_apply (by fun_prop)
  have hLline : Continuous (fun φ => fderiv ℝ K (y, φ) e) := by
    have hcomp := hLcont.comp_continuous (continuous_const.prodMk continuous_id)
      (by intro φ; exact ⟨hy, trivial⟩)
    exact hcomp
  have hD2local : ∀ φ, deriv (deriv (fun z => F z φ)) y = fderiv ℝ K (y, φ) e := by
    intro φ
    have hnear : (fun z => deriv (fun u => F u φ) z) =ᶠ[nhds y] (fun z => K (z, φ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact hDlocal z hz φ
    have hslice := SphereLib.Slepian.Internal.TotalVariance.ProjectOde.DerivUnder.poDerivUnder_slice
      K (Set.Ioo (-1 : ℝ) 1) isOpen_Ioo hK y φ hy
    have hhas : HasDerivAt (fun z => K (z, φ)) (fderiv ℝ K (y, φ) e) y := by
      change HasDerivAt (fun z => K (z, φ)) (fderiv ℝ K (y, φ) e) y at hslice
      exact hslice
    exact (hhas.congr_of_eventuallyEq hnear).deriv
  have hg : ContDiff ℝ 2 (fun a => F y a) := by
    have hdot : ContDiff ℝ 2 (fun a : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y a) := by
      fun_prop [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot]
    have hpoly : ContDiff ℝ 2 (fun u : ℝ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval u) := by
      have hpolyA : ContDiff ℝ 2 (fun u : ℝ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).aeval u) :=
        Polynomial.contDiff_aeval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l) 2
      convert hpolyA using 1
      funext u
      rw [← Polynomial.eval_map_algebraMap]
      simp [Algebra.algebraMap_self]
    change ContDiff ℝ 2 ((fun u : ℝ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval u) ∘
      (fun a => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y a))
    exact hpoly.comp hdot
  have hper : ∀ φ, (F y) (φ + 2 * Real.pi) = (F y) φ := by
    intro φ
    simp [F, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot, Real.cos_add_two_pi]
  have hIBP := hibp (F y) m hg hper
  have hIntEq : (∫ φ in (0 : ℝ)..(2 * Real.pi), ((1 - y^2) * deriv (deriv (fun z => F z φ)) y - 2 * y * deriv (fun z => F z φ) y + deriv (deriv (fun a => F y a)) φ / (1 - y^2)) * C φ) = (∫ φ in (0 : ℝ)..(2 * Real.pi), (-SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * F y φ) * C φ) := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    simpa [F, C] using congrArg (fun v : ℝ => v * Real.cos ((m : ℝ) * φ)) (hpde y hy φ)
  have hlin : (1 - y^2) * I2 - 2 * y * I1 + J / (1 - y^2) = -SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * I0 := by
    have hcont0 : Continuous (fun φ => F y φ * C φ) := by
      dsimp [F, C]
      fun_prop [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot]
    have hcont1 : Continuous (fun φ => deriv (fun z => F z φ) y * C φ) := by
      have heq : (fun φ => deriv (fun z => F z φ) y * C φ) = (fun φ => K (y, φ) * C φ) := by
        funext φ
        rw [hDlocal y hy φ]
      rw [heq]
      dsimp [C]
      exact hKline.mul (by fun_prop)
    have hcont2 : Continuous (fun φ => deriv (deriv (fun z => F z φ)) y * C φ) := by
      have heq : (fun φ => deriv (deriv (fun z => F z φ)) y * C φ) = (fun φ => fderiv ℝ K (y, φ) e * C φ) := by
        funext φ
        rw [hD2local φ]
      rw [heq]
      dsimp [C]
      exact hLline.mul (by fun_prop)
    have hgd : ContDiff ℝ 1 (deriv (fun a => F y a)) := by
      exact (contDiff_succ_iff_deriv.mp hg).2.2
    have hcontφ : Continuous (fun φ => deriv (deriv (fun a => F y a)) φ * C φ) := by
      dsimp [C]
      exact (hgd.continuous_deriv (by norm_num)).mul (by fun_prop)
    have hI0 : IntervalIntegrable (fun φ => F y φ * C φ) MeasureTheory.volume 0 (2 * Real.pi) := hcont0.continuousOn.intervalIntegrable
    have hI1 : IntervalIntegrable (fun φ => deriv (fun z => F z φ) y * C φ) MeasureTheory.volume 0 (2 * Real.pi) := hcont1.continuousOn.intervalIntegrable
    have hI2 : IntervalIntegrable (fun φ => deriv (deriv (fun z => F z φ)) y * C φ) MeasureTheory.volume 0 (2 * Real.pi) := hcont2.continuousOn.intervalIntegrable
    have hJ : IntervalIntegrable (fun φ => deriv (deriv (fun a => F y a)) φ * C φ) MeasureTheory.volume 0 (2 * Real.pi) := hcontφ.continuousOn.intervalIntegrable
    have hyl : (-1 : ℝ) < y := (Set.mem_Ioo.mp hy).1
    have hyu : y < 1 := (Set.mem_Ioo.mp hy).2
    have hfac1 : 0 < 1-y := sub_pos.mpr hyu
    have hfac2 : 0 < 1+y := by linarith
    have hfacpos : 0 < (1-y)*(1+y) := mul_pos hfac1 hfac2
    have hfac : (1-y^2) = (1-y)*(1+y) := by ring
    have hden : 1-y^2 ≠ 0 := by rw [hfac]; exact ne_of_gt hfacpos
    let A : ℝ → ℝ := fun φ => deriv (deriv (fun z => F z φ)) y * C φ
    let B : ℝ → ℝ := fun φ => deriv (fun z => F z φ) y * C φ
    let D : ℝ → ℝ := fun φ => deriv (deriv (fun a => F y a)) φ * C φ
    let E : ℝ → ℝ := fun φ => F y φ * C φ
    have hAint : IntervalIntegrable (fun φ => (1-y^2) * A φ) MeasureTheory.volume 0 (2*Real.pi) := hI2.const_mul (1-y^2)
    have hBint : IntervalIntegrable (fun φ => (2*y) * B φ) MeasureTheory.volume 0 (2*Real.pi) := hI1.const_mul (2*y)
    have hDint : IntervalIntegrable (fun φ => D φ / (1-y^2)) MeasureTheory.volume 0 (2*Real.pi) := hJ.div_const (1-y^2)
    have hLeftEval : (∫ φ in (0 : ℝ)..(2*Real.pi), ((1-y^2) * A φ - (2*y) * B φ + D φ / (1-y^2))) = (1-y^2)*I2 - (2*y)*I1 + J/(1-y^2) := by
      rw [intervalIntegral.integral_add (hAint.sub hBint) hDint]
      rw [intervalIntegral.integral_sub hAint hBint]
      rw [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_div]
    have hRightEval : (∫ φ in (0 : ℝ)..(2*Real.pi), (-SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0) * E φ) = -SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * I0 := by
      rw [intervalIntegral.integral_const_mul]
    have hh : (∫ φ in (0 : ℝ)..(2*Real.pi), ((1-y^2) * A φ - (2*y) * B φ + D φ / (1-y^2))) = (∫ φ in (0 : ℝ)..(2*Real.pi), (-SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0) * E φ) := by
      calc
        _ = (∫ φ in (0 : ℝ)..(2*Real.pi), ((1-y^2) * deriv (deriv (fun z => F z φ)) y - 2*y * deriv (fun z => F z φ) y + deriv (deriv (fun a => F y a)) φ / (1-y^2)) * C φ) := by
          apply intervalIntegral.integral_congr
          intro φ hφ
          dsimp [A, B, D]
          ring
        _ = (∫ φ in (0 : ℝ)..(2*Real.pi), (-SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * F y φ) * C φ) := hIntEq
        _ = (∫ φ in (0 : ℝ)..(2*Real.pi), (-SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0) * E φ) := by
          apply intervalIntegral.integral_congr
          intro φ hφ
          dsimp [E]
          ring
    calc
      (1-y^2)*I2 - 2*y*I1 + J/(1-y^2)
          = (∫ φ in (0 : ℝ)..(2*Real.pi), ((1-y^2) * A φ - (2*y) * B φ + D φ / (1-y^2))) := hLeftEval.symm
      _ = (∫ φ in (0 : ℝ)..(2*Real.pi), (-SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0) * E φ) := hh
      _ = -SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * I0 := hRightEval
  rw [hc2, hc1]
  have hJval : J = -((m : ℝ)^2) * I0 := by
    dsimp [J, I0]
    exact hIBP
  rw [hJval] at hlin
  have hc0' : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m = I0 / (2 * Real.pi) := by rfl
  rw [hc0']
  have hden : 1 - y^2 ≠ 0 := by
    have hyl : (-1 : ℝ) < y := (Set.mem_Ioo.mp hy).1
    have hyu : y < 1 := (Set.mem_Ioo.mp hy).2
    have h1 : 0 < 1 - y := sub_pos.mpr hyu
    have h2 : 0 < 1 + y := by
      convert (sub_pos.mpr hyl) using 1 <;> ring
    have hpos : 0 < 1 - y^2 := by
      calc
        0 < (1-y) * (1+y) := mul_pos h1 h2
        _ = 1 - y^2 := by ring
    exact ne_of_gt hpos
  have hden2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hden, hden2] at hlin ⊢
  nlinarith [hlin]


end SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Project
