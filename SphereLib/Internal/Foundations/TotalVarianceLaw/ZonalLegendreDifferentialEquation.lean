import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs

/-! leaf T2_t2_zonal_ode of blueprint T2 -/

namespace SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalLegendreDifferentialEquation

lemma t2Rho_deriv (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z =
      -z / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z := by
  have hz' : 0 < 1 - z ^ 2 := by
    rcases Set.mem_Ioo.mp hz with ⟨hlo, hhi⟩
    nlinarith
  have hne : 1 - z ^ 2 ≠ 0 := ne_of_gt hz'
  unfold SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho
  rw [deriv_sqrt (f := fun w : ℝ => 1 - w ^ 2) (x := z) (by fun_prop) hne]
  have hder : deriv (fun w : ℝ => 1 - w ^ 2) z = -2 * z := by simp
  rw [hder]
  have hsqrt : Real.sqrt (1 - z ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hz'
  field_simp [hsqrt] <;> ring

lemma t2Rho_hasDeriv (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho
      (-z / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z) z := by
  have hz' : 0 < 1 - z ^ 2 := by
    rcases Set.mem_Ioo.mp hz with ⟨hlo, hhi⟩
    nlinarith
  have hin : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-2 * z) z := by
    have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 z := hasDerivAt_const z 1
    convert hc.sub ((hasDerivAt_id z).pow 2) using 1
    · rfl
    · norm_num [id_eq] <;> ring
  have h0 : HasDerivAt SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho
      ((1 / (2 * Real.sqrt (1 - z ^ 2))) * (-2 * z)) z := by
    change HasDerivAt (fun w : ℝ => Real.sqrt (1 - w ^ 2)) _ z
    exact (Real.hasDerivAt_sqrt (ne_of_gt hz')).comp z hin
  convert h0 using 1
  dsimp [SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho]
  have hs : Real.sqrt (1 - z ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hz'
  field_simp [hs] <;> ring

lemma t2Rho_second (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (deriv SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho) z =
      (-1 * SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z -
        (-z) * (-z / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z)) /
        SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z ^ 2 := by
  have hz' : 0 < 1 - z ^ 2 := by
    rcases Set.mem_Ioo.mp hz with ⟨hlo, hhi⟩
    nlinarith
  have hrhone : SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z ≠ 0 := by
    dsimp [SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho]
    exact Real.sqrt_ne_zero'.mpr hz'
  have hnear : (deriv SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho) =ᶠ[nhds z]
      (fun w => -w / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho w) := by
    filter_upwards [Ioo_mem_nhds (Set.mem_Ioo.mp hz).1 (Set.mem_Ioo.mp hz).2] with w hw
    exact t2Rho_deriv w hw
  have hden := t2Rho_hasDeriv z hz
  have hnum : HasDerivAt (fun w : ℝ => -w) (-1) z := by
    convert (hasDerivAt_id z).neg using 1 <;> rfl
  have hq := (hnum.div hden hrhone).congr_of_eventuallyEq hnear
  have hq' := hq.deriv
  simpa [mul_assoc] using hq'

lemma t2Dot_y_hasDeriv (x y φ : ℝ) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x z φ)
      (x + SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x *
        (-y / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y) * Real.cos φ) y := by
  have hr := t2Rho_hasDeriv y hy
  have hlinear : HasDerivAt (fun z : ℝ => x * z) x y := by
    simpa using (hasDerivAt_const_mul x (x := y))
  have hterm := (hr.const_mul (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x)).mul_const (Real.cos φ)
  have hsum := hlinear.add hterm
  have hfun : (fun z => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x z φ) =
      (fun z => x * z) + (fun z => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x *
        (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z * Real.cos φ)) := by
    funext z
    simp [SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot, mul_assoc]
  rw [hfun]
  simpa [mul_assoc] using hsum

lemma t2Dot_y_deriv_deriv (x y φ : ℝ) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (fun z => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x z φ))
      (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x *
        ((-1 * SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y -
          (-y) * (-y / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y)) /
          SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y ^ 2) * Real.cos φ) y := by
  have hy' := Set.mem_Ioo.mp hy
  have hrhone : SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y ≠ 0 := by
    dsimp [SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho]
    apply Real.sqrt_ne_zero'.mpr
    nlinarith
  have hnear : (deriv (fun z => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x z φ)) =ᶠ[nhds y]
      (fun z => x + SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x *
        (-z / SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho z) * Real.cos φ) := by
    filter_upwards [Ioo_mem_nhds hy'.1 hy'.2] with z hz
    exact (t2Dot_y_hasDeriv x z φ hz).deriv
  have hnum : HasDerivAt (fun z : ℝ => -z) (-1) y := by
    convert (hasDerivAt_id y).neg using 1 <;> rfl
  have hq := hnum.div (t2Rho_hasDeriv y hy) hrhone
  have hconst : HasDerivAt (fun _ : ℝ => (x : ℝ)) 0 y := hasDerivAt_const y x
  have hform := hconst.add ((hq.const_mul (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x)).mul_const (Real.cos φ))
  have hform' := hform.congr_of_eventuallyEq hnear
  simpa [zero_add] using hform'

lemma t2Dot_phi_hasDeriv (x y φ : ℝ) :
    HasDerivAt (fun a => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x y a)
      (-SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x * SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y * Real.sin φ) φ := by
  have hc : HasDerivAt (fun _ : ℝ => x * y) 0 φ := hasDerivAt_const φ (x * y)
  have hcos := (Real.hasDerivAt_cos φ).const_mul
    (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x * SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y)
  have hsum := hc.add hcos
  have hfun : (fun a => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x y a) =
      (fun _ : ℝ => x * y) + (fun a => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x *
        SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y * Real.cos a) := by
    funext a
    simp [SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot, mul_assoc]
  rw [hfun]
  convert hsum using 1 <;> ring

lemma t2Dot_phi_deriv_deriv (x y φ : ℝ) :
    HasDerivAt (deriv (fun a => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x y a))
      (-SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x * SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y * Real.cos φ) φ := by
  have hnear : (deriv (fun a => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x y a)) =ᶠ[nhds φ]
      (fun a => -SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x * SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y * Real.sin a) := by
    filter_upwards [Filter.univ_mem] with a _
    exact (t2Dot_phi_hasDeriv x y a).deriv
  have hs := (Real.hasDerivAt_sin φ).const_mul
    (-SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x * SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y)
  exact hs.congr_of_eventuallyEq hnear

lemma poly_comp_first (p : Polynomial ℝ) (g : ℝ → ℝ) (x gp : ℝ)
    (hg : HasDerivAt g gp x) :
    deriv (fun t => p.eval (g t)) x = p.derivative.eval (g x) * gp := by
  have h := (p.hasDerivAt (g x)).comp x hg
  simpa [Function.comp_def] using h.deriv

lemma poly_comp_second (p : Polynomial ℝ) (g : ℝ → ℝ) (x gp gpp : ℝ)
    (hg : HasDerivAt g gp x)
    (hgg : HasDerivAt (deriv g) gpp x)
    (hnear : ∀ᶠ t in nhds x, DifferentiableAt ℝ g t) :
    deriv (deriv (fun t => p.eval (g t))) x =
      p.derivative.derivative.eval (g x) * gp ^ 2 + p.derivative.eval (g x) * gpp := by
  have hcomp : (deriv (fun t => p.eval (g t))) =ᶠ[nhds x]
      (fun t => p.derivative.eval (g t) * deriv g t) := by
    filter_upwards [hnear] with t ht
    have hc := deriv_comp t (by fun_prop : DifferentiableAt ℝ (fun u => p.eval u) (g t)) ht
    simpa [Function.comp_def, Polynomial.deriv, mul_assoc] using hc
  have hp : HasDerivAt (fun t => p.derivative.eval (g t))
      (p.derivative.derivative.eval (g x) * gp) x := by
    have h := (p.derivative.hasDerivAt (g x)).comp x hg
    simpa [Function.comp_def] using h
  have hm := hp.mul hgg
  have hm' := hm.congr_of_eventuallyEq hcomp
  have heq := hm'.deriv
  rw [hg.deriv] at heq
  simpa [mul_add, mul_assoc, mul_left_comm, mul_comm, pow_two] using heq

theorem main : ∀ (l : ℕ) (x y φ : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 →
      SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Op 0 (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l) + Polynomial.C (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Eig l 0) * SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l = 0 →
      (1 - y^2) * deriv (deriv (fun z => (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l).eval (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x z φ))) y -
        2 * y * deriv (fun z => (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l).eval (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x z φ)) y +
        deriv (deriv (fun a => (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l).eval (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x y a))) φ / (1 - y^2) =
        -SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Eig l 0 * (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l).eval (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x y φ) := by
  intro l x y φ hx hy hop
  let p := SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P l
  let gy : ℝ → ℝ := fun w => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x w φ
  let ga : ℝ → ℝ := fun w => SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x y w
  let z := SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x y φ
  let u := SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho x
  let v := SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho y
  let c := Real.cos φ
  let s := Real.sin φ
  let A := x + u * (-y / v) * c
  let Q := (-1 * v - (-y) * (-y / v)) / v ^ 2
  let B := u * Q * c
  let Cc := -u * v * s
  let D := -u * v * c
  have hxpos : 0 < 1 - x ^ 2 := by
    rcases Set.mem_Ioo.mp hx with ⟨hlo, hhi⟩
    nlinarith
  have hypos : 0 < 1 - y ^ 2 := by
    rcases Set.mem_Ioo.mp hy with ⟨hlo, hhi⟩
    nlinarith
  have hu2 : u ^ 2 = 1 - x ^ 2 := by
    dsimp [u, SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho]
    rw [Real.sq_sqrt (le_of_lt hxpos)]
  have hv2 : v ^ 2 = 1 - y ^ 2 := by
    dsimp [v, SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho]
    rw [Real.sq_sqrt (le_of_lt hypos)]
  have hvne : v ≠ 0 := by
    dsimp [v, SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Rho]
    exact Real.sqrt_ne_zero'.mpr hypos
  have htrig : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    exact Real.cos_sq_add_sin_sq φ
  have hzval : z = x * y + u * v * c := by
    simp [z, SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot, u, v, c, mul_assoc]
  have hvs : v ^ 2 + y ^ 2 = 1 := by rw [hv2]; ring
  have hfac : u ^ 2 * (v ^ 2 + y ^ 2) = 1 - x ^ 2 := by
    rw [hvs, hu2]
    ring
  have hgY : HasDerivAt gy A y := by
    simpa [gy, A, u, v, c] using t2Dot_y_hasDeriv x y φ hy
  have hggY : HasDerivAt (deriv gy) B y := by
    have h := t2Dot_y_deriv_deriv x y φ hy
    convert h using 1 <;> simp [gy, B, Q, u, v, c, mul_assoc]
  have hnearY : ∀ᶠ t in nhds y, DifferentiableAt ℝ gy t := by
    filter_upwards [Ioo_mem_nhds (Set.mem_Ioo.mp hy).1 (Set.mem_Ioo.mp hy).2] with t ht
    exact (t2Dot_y_hasDeriv x t φ ht).differentiableAt
  have hY2 := poly_comp_second p gy y A B hgY hggY hnearY
  have hY1 := poly_comp_first p gy y A hgY
  have hgA : HasDerivAt ga Cc φ := by
    simpa [ga, Cc, u, v, s] using t2Dot_phi_hasDeriv x y φ
  have hggA : HasDerivAt (deriv ga) D φ := by
    simpa [ga, D, u, v, c] using t2Dot_phi_deriv_deriv x y φ
  have hnearA : ∀ᶠ t in nhds φ, DifferentiableAt ℝ ga t := by
    filter_upwards [Filter.univ_mem] with t _
    exact (t2Dot_phi_hasDeriv x y t).differentiableAt
  have hA2 := poly_comp_second p ga φ Cc D hgA hggA hnearA
  have hEval := congrArg (fun q : Polynomial ℝ => q.eval z) hop
  have hODE0 : (1 - z ^ 2) * p.derivative.derivative.eval z -
      2 * z * p.derivative.eval z + SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Eig l 0 * p.eval z = 0 := by
    simpa [p, z, SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Op] using hEval
  have hODE : (1 - z ^ 2) * p.derivative.derivative.eval z -
      2 * z * p.derivative.eval z =
      -SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Eig l 0 * p.eval z := by
    linarith
  have hcoefA : (1 - y ^ 2) * A ^ 2 + Cc ^ 2 / (1 - y ^ 2) = 1 - z ^ 2 := by
    rw [← hv2]
    dsimp [A, Cc]
    rw [hzval]
    field_simp [hvne]
    ring_nf
    rw [hu2, hv2]
    nlinarith [htrig]
  have hcoefB : (1 - y ^ 2) * B - 2 * y * A + D / (1 - y ^ 2) = -2 * z := by
    rw [← hv2]
    dsimp [A, B, D, Q]
    rw [hzval]
    field_simp [hvne]
    linear_combination u * c * hvs
  calc
    (1 - y ^ 2) * deriv (deriv (fun w => p.eval (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x w φ))) y -
        2 * y * deriv (fun w => p.eval (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x w φ)) y +
        deriv (deriv (fun a => p.eval (SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Dot x y a))) φ / (1 - y ^ 2) =
      (1 - z ^ 2) * p.derivative.derivative.eval z - 2 * z * p.derivative.eval z := by
        rw [hY2, hY1, hA2]
        linear_combination (p.derivative.derivative.eval z) * hcoefA + (p.derivative.eval z) * hcoefB
    _ = -SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2Eig l 0 * p.eval z := hODE


end SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalLegendreDifferentialEquation
