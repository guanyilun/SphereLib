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
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! The proof of `TotalVariance.Fresnel.Subst`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Fresnel.Subst

theorem main : ∀ T : ℝ,
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc (fun _ => 1) T =
      (Complex.exp (Complex.I * (T:ℂ)) *
        (2 * ∫ u in (0:ℝ)..1,
          Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im := by
  intro T
  let f : ℝ → ℝ := fun x => x ^ 2
  let fp : ℝ → ℝ := fun x => 2 * x
  let g : ℝ → ℝ := fun x => Real.sin (T * (1 - x)) / Real.sqrt x
  have hf : ContinuousOn f (Set.uIcc (0:ℝ) 1) := by
    dsimp [f]
    fun_prop
  have hderiv : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt f (fp x) x := by
    intro x hx
    simpa [f, fp] using (hasDerivAt_pow 2 x)
  have hff' : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1),
      HasDerivWithinAt f (fp x) (Set.Ioi x) x := by
    intro x hx
    exact (hderiv x hx).hasDerivWithinAt
  have hnonneg : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), 0 ≤ fp x := by
    intro x hx
    dsimp [fp]
    have hx' : 0 < x := by simpa using hx.1
    positivity
  have hgcontOpen : ContinuousOn g (Set.Ioo (0:ℝ) 1) := by
    dsimp [g]
    apply ContinuousOn.div (by fun_prop) Real.continuous_sqrt.continuousOn
    intro x hx
    exact ne_of_gt (Real.sqrt_pos.2 hx.1)
  have hgcont : ContinuousOn g (f '' Set.Ioo (0:ℝ) 1) := by
    apply hgcontOpen.mono
    rintro y ⟨x, hx, rfl⟩
    dsimp [f]
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    constructor
    · positivity
    · have h₁ : 0 ≤ (1 - x) * (1 + x) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  have hprodEq : Set.EqOn (fun x => (g ∘ f) x * fp x)
      (fun x => 2 * Real.sin (T * (1 - x ^ 2))) (Set.Ioo (0:ℝ) 1) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    dsimp [Function.comp, g, f, fp]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hx0]
    field_simp [ne_of_gt hx0]
  have htargetCont : Continuous (fun x : ℝ => 2 * Real.sin (T * (1 - x ^ 2))) := by
    fun_prop
  have hprodEqU : Set.EqOn (fun x => (g ∘ f) x * fp x)
      (fun x => 2 * Real.sin (T * (1 - x ^ 2))) (Set.uIoo (0:ℝ) 1) := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0:ℝ) 1 := by simpa using hx
    exact hprodEq hx'
  have hprodInt : IntervalIntegrable (fun x => (g ∘ f) x * fp x) MeasureTheory.volume 0 1 := by
    exact (intervalIntegrable_congr_uIoo
      (a := (0:ℝ)) (b := 1)
      (f := fun x => (g ∘ f) x * fp x)
      (g := fun x => 2 * Real.sin (T * (1 - x ^ 2))) hprodEqU).mpr
      (htargetCont.intervalIntegrable 0 1)
  have hgi : IntervalIntegrable g MeasureTheory.volume (f 0) (f 1) := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (a := (0:ℝ)) (b := 1) (f := f) (f' := fp) (g := g)
      hf hderiv hnonneg).mp
    simpa [f] using hprodInt
  have hgiIcc : MeasureTheory.IntegrableOn g (Set.Icc (0:ℝ) 1) MeasureTheory.volume := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le
      (a := (0:ℝ)) (b := 1) (f := g) (μ := MeasureTheory.volume) (by norm_num)).mp
    simpa [f] using hgi
  have hg1 : MeasureTheory.IntegrableOn g (f '' Set.uIcc (0:ℝ) 1) MeasureTheory.volume := by
    apply hgiIcc.mono_set
    rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.Icc (0:ℝ) 1 := by simpa using hx
    have hx0 : 0 ≤ x := hx'.1
    have hx1 : x ≤ 1 := hx'.2
    constructor
    · nlinarith [sq_nonneg x]
    · have h₁ : 0 ≤ (1 - x) * (1 + x) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  have hg2 : MeasureTheory.IntegrableOn (fun x => (g ∘ f) x * fp x)
      (Set.uIcc (0:ℝ) 1) MeasureTheory.volume := by
    have h := (intervalIntegrable_iff_integrableOn_Icc_of_le
      (a := (0:ℝ)) (b := 1) (f := fun x => (g ∘ f) x * fp x)
      (μ := MeasureTheory.volume) (by norm_num)).mp hprodInt
    simpa using h
  have hgcont' : ContinuousOn g (f '' Set.Ioo (min (0:ℝ) 1) (max 0 1)) := by
    simpa [min_eq_left (show (0:ℝ) ≤ 1 by norm_num),
      max_eq_right (show (0:ℝ) ≤ 1 by norm_num)] using hgcont
  have hcv := intervalIntegral.integral_comp_mul_deriv''' (a := (0:ℝ)) (b := 1)
    hf hff' hgcont' hg1 hg2
  have hsub : (∫ v in (0:ℝ)..1, g v) =
      2 * ∫ u in (0:ℝ)..1, Real.sin (T * (1 - u ^ 2)) := by
    have hcv' : (∫ u in (0:ℝ)..1, (g ∘ f) u * fp u) =
        ∫ v in (0:ℝ)..1, g v := by simpa [f] using hcv
    have hpoint : (∫ u in (0:ℝ)..1, (g ∘ f) u * fp u) =
        ∫ u in (0:ℝ)..1, 2 * Real.sin (T * (1 - u ^ 2)) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume)
        (a := (0:ℝ)) (b := 1) (by norm_num)
      intro u hu
      have hu0 : 0 < u := hu.1
      dsimp [Function.comp, g, f, fp]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hu0]
      field_simp [ne_of_gt hu0]
    rw [hcv'.symm, hpoint]
    simp [intervalIntegral.integral_const_mul]
  have hcomplexCont : Continuous (fun u : ℝ =>
      Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) := by
    fun_prop
  have hcomplexInt : IntervalIntegrable
      (fun u : ℝ => Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))
      MeasureTheory.volume 0 1 := hcomplexCont.intervalIntegrable 0 1
  have hcomplexProdCont : Continuous (fun u : ℝ =>
      Complex.exp (Complex.I * (T:ℂ)) *
        (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))) := by
    fun_prop
  have hcomplexProdInt : IntervalIntegrable
      (fun u : ℝ => Complex.exp (Complex.I * (T:ℂ)) *
        (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)))
      MeasureTheory.volume 0 1 := hcomplexProdCont.intervalIntegrable 0 1
  have hfactor : Complex.exp (Complex.I * (T:ℂ)) *
      (2 * ∫ u in (0:ℝ)..1,
        Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) =
      ∫ u in (0:ℝ)..1, Complex.exp (Complex.I * (T:ℂ)) *
        (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) := by
    have hscale : (∫ u in (0:ℝ)..1,
        (2:ℂ) * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) =
        2 * ∫ u in (0:ℝ)..1,
          Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2) := by
      exact intervalIntegral.integral_const_mul (2:ℂ) _
    have hconst : (∫ u in (0:ℝ)..1,
        Complex.exp (Complex.I * (T:ℂ)) *
          (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))) =
        Complex.exp (Complex.I * (T:ℂ)) *
          ∫ u in (0:ℝ)..1,
            (2:ℂ) * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2) := by
      exact intervalIntegral.integral_const_mul (Complex.exp (Complex.I * (T:ℂ))) _
    calc
      _ = Complex.exp (Complex.I * (T:ℂ)) *
          (∫ u in (0:ℝ)..1,
            (2:ℂ) * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) := by
              rw [← hscale]
      _ = _ := hconst.symm
  have hexpPoint (u : ℝ) :
      Complex.exp (Complex.I * (T:ℂ)) *
        Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2) =
      Complex.exp (Complex.I * ((T * (1 - u ^ 2)):ℝ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have himPoint (u : ℝ) :
      (Complex.exp (Complex.I * ((T * (1 - u ^ 2)):ℝ))).im =
        Real.sin (T * (1 - u ^ 2)) := by
    rw [show Complex.I * ((T * (1 - u ^ 2):ℝ):ℂ) =
        ((T * (1 - u ^ 2):ℝ):ℂ) * Complex.I by ring]
    exact Complex.exp_ofReal_mul_I_im _
  have hcomplexEqIntegral :
      (∫ u in (0:ℝ)..1,
        (Complex.exp (Complex.I * (T:ℂ)) *
          (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im) =
      ∫ u in (0:ℝ)..1, 2 * Real.sin (T * (1 - u ^ 2)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume)
      (a := (0:ℝ)) (b := 1) (by norm_num)
    intro u hu
    change (Complex.exp (Complex.I * (T:ℂ)) *
        (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im =
      2 * Real.sin (T * (1 - u ^ 2))
    rw [show Complex.exp (Complex.I * (T:ℂ)) *
        (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) =
        (2:ℂ) * (Complex.exp (Complex.I * (T:ℂ)) *
          Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) by ring,
      hexpPoint]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [himPoint]
    norm_num
  have hcomplexEq :
      (∫ u in (0:ℝ)..1,
        (Complex.exp (Complex.I * (T:ℂ)) *
          (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im) =
      2 * ∫ u in (0:ℝ)..1, Real.sin (T * (1 - u ^ 2)) := by
    rw [hcomplexEqIntegral]
    simp
  have himInt :
      (∫ u in (0:ℝ)..1,
        Complex.exp (Complex.I * (T:ℂ)) *
          (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im =
      ∫ u in (0:ℝ)..1,
        (Complex.exp (Complex.I * (T:ℂ)) *
          (2 * Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im := by
    have h := ContinuousLinearMap.intervalIntegral_comp_comm
      (RCLike.imCLM : ℂ →L[ℝ] ℝ) hcomplexProdInt
    simpa using h.symm
  calc
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc (fun _ => 1) T =
        ∫ v in (0:ℝ)..1, g v := by
          simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Osc, g]
    _ = 2 * ∫ u in (0:ℝ)..1, Real.sin (T * (1 - u ^ 2)) := hsub
    _ = (Complex.exp (Complex.I * (T:ℂ)) *
        (2 * ∫ u in (0:ℝ)..1,
          Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2))).im := by
      rw [← hcomplexEq, ← himInt, ← hfactor]


end SphereLib.Slepian.Internal.TotalVariance.Fresnel.Subst
