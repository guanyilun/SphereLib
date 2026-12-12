import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCrossingBound.Defs
import SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula
import SphereLib.Internal.Region.C2DomainCrossingBound.SmoothTransitionGradientScale
import SphereLib.Internal.Region.C2DomainCrossingBound.CrossingIntegralHalfSymmetry
import SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit
import SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralTransposeInvariance
import SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralRotationInvariance
import SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralSphericalFormula
import SphereLib.Internal.Crossing.PolarCoordinateIntegral
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
open Matrix
open SphereLib.Internal.Region.C2DomainCrossingBound.Defs

/-! node C2CROSS2 assembled -/

namespace SphereLib.Internal.Region.C2DomainCrossingBound

/- C2CROSS2_c2_flow: partial development (2nd pass).

Main statement (state/inputs/C2CROSS2_c2_flow.lean):

  forall (u : (Fin 3 -> R) -> R) (g : R -> R), ContDiff R 1 u -> Measurable g -> (forall t, 0 <= g t) ->
  (exists M, forall t, g t <= M) ->
  c2Pair (fun p => u (SphereLib.Slepian.toSphere p.1 p.2)) g <=
    4 * (integral theta in (0:R)..Real.pi, integral phi in (0:R)..(2 * Real.pi),
      c2Sgrad u (SphereLib.Slepian.toSphere theta phi) * Real.sin theta) *
    integral r in (0:R)..Real.pi, g r * r * Real.sin r

STATUS: NOT PROVED.  The reduction of the previous pass stands (judge-checked glue `main` below:
the item follows from exactly two leaves).  This pass ADDS machine-checked content (judge PASS,
scripts/judge_new.sh): the geodesic-flow identity at s = 0,

  c2pK u 0 = 4 * c2pA u,

from its ingredients `alpha_int` (integral over the circle of |p cos a + q sin a| is
4 sqrt(p^2+q^2)), `c2p_parseval` (Parseval for the tangent frame x, e1, e2 at toSphere theta phi:
|grad u|^2 - (grad u . x)^2 = (grad u . e1)^2 + (grad u . e2)^2), `c2p_sgrad_sq`, `lin_apply3`
(expansion of a linear functional in the standard basis) and `int_abs_cos`
(integral_0^{2 pi} |cos| = 4).  Consequently the only content of the leaf `c2p_flow_invariance`
is now the s-independence of K(u,s), i.e. the measure-preservation of the geodesic flow:

  c2pK u s = c2pK u 0   for all s >= 0,

whose s = 0 case is the theorem `c2pK_zero` proved here. -/

theorem toSphere_dot (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' =
      Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
  unfold SphereLib.Slepian.toSphere
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.cos_sub]
  ring

theorem toSphere_norm (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 := by
  unfold SphereLib.Slepian.toSphere
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hφ : Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ = 1 := by
    rw [← Real.cos_sq_add_sin_sq φ]
    ring
  have key : Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ)
      + Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ)
      = Real.sin θ * Real.sin θ * (Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ) := by ring
  rw [key, hφ, mul_one, ← sq, ← sq]
  exact Real.sin_sq_add_cos_sq θ

theorem sphereDist_eq_arccos_dot (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.sphereDist θ φ θ' φ' =
      Real.arccos (SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ') := by
  unfold SphereLib.Slepian.sphereDist
  rw [toSphere_dot]
theorem c2p_dot_x_e1 (θ₀ φ₀ : ℝ) :
    (SphereLib.Slepian.toSphere θ₀ φ₀) ⬝ᵥ
      ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀] = 0 := by
  unfold SphereLib.Slepian.toSphere
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (Real.sin θ₀ * Real.cos θ₀) * Real.cos_sq_add_sin_sq φ₀

theorem c2p_dot_x_e2 (θ₀ φ₀ : ℝ) :
    (SphereLib.Slepian.toSphere θ₀ φ₀) ⬝ᵥ ![-Real.sin φ₀, Real.cos φ₀, 0] = 0 := by
  unfold SphereLib.Slepian.toSphere
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem c2p_dot_e1_e1 (θ₀ φ₀ : ℝ) :
    (![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀] :
      Fin 3 → ℝ) ⬝ᵥ ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀] = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (Real.cos θ₀ ^ 2) * Real.cos_sq_add_sin_sq φ₀ + Real.sin_sq_add_cos_sq θ₀

theorem c2p_dot_e2_e2 (_θ₀ φ₀ : ℝ) :
    (![-Real.sin φ₀, Real.cos φ₀, 0] : Fin 3 → ℝ) ⬝ᵥ ![-Real.sin φ₀, Real.cos φ₀, 0] = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination Real.cos_sq_add_sin_sq φ₀

theorem c2p_dot_e1_e2 (θ₀ φ₀ : ℝ) :
    (![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀] :
      Fin 3 → ℝ) ⬝ᵥ ![-Real.sin φ₀, Real.cos φ₀, 0] = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The polar (great-circle) point used by POLARANY, seen from the pole `toSphere θ₀ φ₀`:
its inner product with the pole is `cos d`, so the geodesic distance from the pole is `d`. -/
theorem c2p_polar_dot (θ₀ φ₀ d a : ℝ) :
    (SphereLib.Slepian.toSphere θ₀ φ₀) ⬝ᵥ
      (Real.cos d • SphereLib.Slepian.toSphere θ₀ φ₀ +
        Real.sin d • (Real.cos a • ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀,
              -Real.sin θ₀]
          + Real.sin a • ![-Real.sin φ₀, Real.cos φ₀, 0])) = Real.cos d := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [toSphere_norm, c2p_dot_x_e1, c2p_dot_x_e2]
  ring

theorem c2p_polar_arccos (θ₀ φ₀ d a : ℝ) (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    Real.arccos ((SphereLib.Slepian.toSphere θ₀ φ₀) ⬝ᵥ
      (Real.cos d • SphereLib.Slepian.toSphere θ₀ φ₀ +
        Real.sin d • (Real.cos a • ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀,
              -Real.sin θ₀]
          + Real.sin a • ![-Real.sin φ₀, Real.cos φ₀, 0]))) = d := by
  rw [c2p_polar_dot, Real.arccos_cos hd0 hdπ]
theorem c2p_ftc (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (x v : Fin 3 → ℝ) (r : ℝ)
    (hr : 0 ≤ r) :
    |u (Real.cos r • x + Real.sin r • v) - u x| ≤
      ∫ s in (0:ℝ)..r,
        |fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v)| := by
  have hg : ∀ s, HasDerivAt (fun t => Real.cos t • x + Real.sin t • v)
      (-Real.sin s • x + Real.cos s • v) s := fun s =>
    ((Real.hasDerivAt_cos s).smul_const x).add ((Real.hasDerivAt_sin s).smul_const v)
  have hgc : Continuous (fun t : ℝ => Real.cos t • x + Real.sin t • v) :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hgc' : Continuous (fun t : ℝ => -Real.sin t • x + Real.cos t • v) :=
    ((Real.continuous_sin.neg).smul continuous_const).add
      (Real.continuous_cos.smul continuous_const)
  have hfd : ∀ s, HasFDerivAt u (fderiv ℝ u (Real.cos s • x + Real.sin s • v))
      (Real.cos s • x + Real.sin s • v) := fun s =>
    (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hcomp : ∀ s, HasDerivAt (fun t => u (Real.cos t • x + Real.sin t • v))
      (fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v)) s := by
    intro s
    exact HasFDerivAt.comp_hasDerivAt (f := fun t => Real.cos t • x + Real.sin t • v)
      (l := u) (x := s) (hfd s) (hg s)
  have hD : Continuous (fun t : ℝ => fderiv ℝ u (Real.cos t • x + Real.sin t • v)
      (-Real.sin t • x + Real.cos t • v)) :=
    (hu.continuous_fderiv_apply one_ne_zero).comp (hgc.prodMk hgc')
  have h0 : Real.cos 0 • x + Real.sin 0 • v = x := by simp
  have hsub : (∫ s in (0:ℝ)..r,
      fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v))
      = u (Real.cos r • x + Real.sin r • v) - u x := by
    have hint : IntervalIntegrable (fun t : ℝ =>
        fderiv ℝ u (Real.cos t • x + Real.sin t • v) (-Real.sin t • x + Real.cos t • v))
        MeasureTheory.volume 0 r := hD.intervalIntegrable 0 r
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun (s : ℝ) _ => hcomp s) hint
    rw [h, h0]
  calc |u (Real.cos r • x + Real.sin r • v) - u x|
      = |∫ s in (0:ℝ)..r,
          fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v)| := by
        rw [hsub]
    _ ≤ ∫ s in (0:ℝ)..r,
          |fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v)| :=
        intervalIntegral.abs_integral_le_integral_abs hr


theorem int_abs_cos : ∫ u in (0:ℝ)..(2 * Real.pi), |Real.cos u| = 4 := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hcos : ∀ a b : ℝ, ∫ u in a..b, Real.cos u = Real.sin b - Real.sin a := by
    intro a b
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun (x : ℝ) (_ : x ∈ Set.uIcc a b) => Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable a b)
  have hcont : Continuous (fun u : ℝ => |Real.cos u|) := Real.continuous_cos.abs
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => |Real.cos u|) MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hsplit : (∫ u in (0:ℝ)..(2 * Real.pi), |Real.cos u|)
      = (∫ u in (0:ℝ)..(Real.pi / 2), |Real.cos u|)
        + (∫ u in (Real.pi / 2)..(Real.pi + Real.pi / 2), |Real.cos u|)
        + (∫ u in (Real.pi + Real.pi / 2)..(2 * Real.pi), |Real.cos u|) := by
    have e1 : (∫ u in (0:ℝ)..(Real.pi + Real.pi / 2), |Real.cos u|)
        = (∫ u in (0:ℝ)..(Real.pi / 2), |Real.cos u|)
          + (∫ u in (Real.pi / 2)..(Real.pi + Real.pi / 2), |Real.cos u|) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
        (hint (Real.pi / 2) (Real.pi + Real.pi / 2))).symm
    have e2 : (∫ u in (0:ℝ)..(2 * Real.pi), |Real.cos u|)
        = (∫ u in (0:ℝ)..(Real.pi + Real.pi / 2), |Real.cos u|)
          + (∫ u in (Real.pi + Real.pi / 2)..(2 * Real.pi), |Real.cos u|) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi + Real.pi / 2))
        (hint (Real.pi + Real.pi / 2) (2 * Real.pi))).symm
    rw [e2, e1]
  have h1 : (∫ u in (0:ℝ)..(Real.pi / 2), |Real.cos u|)
      = ∫ u in (0:ℝ)..(Real.pi / 2), Real.cos u := by
    refine intervalIntegral.integral_congr (fun u hu => abs_of_nonneg ?_)
    have hu' : 0 ≤ u ∧ u ≤ Real.pi / 2 := by
      rcases Set.mem_uIcc.mp hu with h | h <;> constructor <;> linarith
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hp.le], by linarith⟩
  have h2 : (∫ u in (Real.pi / 2)..(Real.pi + Real.pi / 2), |Real.cos u|)
      = ∫ u in (Real.pi / 2)..(Real.pi + Real.pi / 2), -Real.cos u := by
    refine intervalIntegral.integral_congr (fun u hu => abs_of_nonpos ?_)
    have hu' : Real.pi / 2 ≤ u ∧ u ≤ Real.pi + Real.pi / 2 := by
      rcases Set.mem_uIcc.mp hu with h | h <;> constructor <;> linarith
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hu'.1 hu'.2
  have h3 : (∫ u in (Real.pi + Real.pi / 2)..(2 * Real.pi), |Real.cos u|)
      = ∫ u in (Real.pi + Real.pi / 2)..(2 * Real.pi), Real.cos u := by
    refine intervalIntegral.integral_congr (fun u hu => abs_of_nonneg ?_)
    have hu' : Real.pi + Real.pi / 2 ≤ u ∧ u ≤ 2 * Real.pi := by
      rcases Set.mem_uIcc.mp hu with h | h <;> constructor <;> linarith
    have heq : Real.cos u = Real.cos (2 * Real.pi - u) := by rw [Real.cos_two_pi_sub]
    rw [heq]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hp.le], by linarith⟩
  have hs3 : Real.sin (Real.pi + Real.pi / 2) = -1 := by
    rw [Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hv1 : (∫ u in (0:ℝ)..(Real.pi / 2), Real.cos u) = 1 := by
    rw [hcos, Real.sin_pi_div_two, Real.sin_zero]
    ring
  have hv2 : (∫ u in (Real.pi / 2)..(Real.pi + Real.pi / 2), -Real.cos u) = 2 := by
    rw [intervalIntegral.integral_neg, hcos, hs3, Real.sin_pi_div_two]
    ring
  have hv3 : (∫ u in (Real.pi + Real.pi / 2)..(2 * Real.pi), Real.cos u) = 1 := by
    rw [hcos, Real.sin_two_pi, hs3]
    ring
  rw [hsplit, h1, h2, h3, hv1, hv2, hv3]
  ring

theorem alpha_int (p q : ℝ) :
    ∫ a in (0:ℝ)..(2 * Real.pi), |p * Real.cos a + q * Real.sin a| = 4 * Real.sqrt (p ^ 2 + q ^ 2) := by
  set R := Real.sqrt (p ^ 2 + q ^ 2)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_ne R 0 with hRz | hRnz
  · have hp0 : p = 0 ∧ q = 0 := by
      have h : p ^ 2 + q ^ 2 = 0 := by nlinarith [hRsq, hRz]
      have h1 : p ^ 2 = 0 := by nlinarith [sq_nonneg (q : ℝ)]
      have h2 : q ^ 2 = 0 := by nlinarith [sq_nonneg (p : ℝ)]
      exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
    rw [hp0.1, hp0.2, hRz]
    simp
  · have hRpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hRnz)
    have hpR : |p / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hRpos, div_le_one hRpos]
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q : ℝ)]) hR0
    have hpR' : -1 ≤ p / R ∧ p / R ≤ 1 := abs_le.mp hpR
    obtain ⟨δ, hcosδ, hsinδ⟩ : ∃ δ : ℝ, Real.cos δ = p / R ∧ Real.sin δ = q / R := by
      have h1 : 1 - (p / R) ^ 2 = (q / R) ^ 2 := by
        have hR2 : 0 < R ^ 2 := by nlinarith [hRpos]
        field_simp
        nlinarith
      by_cases hq : 0 ≤ q
      · refine ⟨Real.arccos (p / R), Real.cos_arccos hpR'.1 hpR'.2, ?_⟩
        rw [Real.sin_arccos, h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hRpos, abs_of_nonneg hq]
      · refine ⟨-(Real.arccos (p / R)), by rw [Real.cos_neg, Real.cos_arccos hpR'.1 hpR'.2], ?_⟩
        rw [Real.sin_neg, Real.sin_arccos, h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hRpos,
          abs_of_nonpos (le_of_not_ge hq)]
        ring
    have hcp : p = R * Real.cos δ := by
      rw [hcosδ, mul_comm]
      exact (div_mul_cancel₀ p hRnz).symm
    have hsp : q = R * Real.sin δ := by
      rw [hsinδ, mul_comm]
      exact (div_mul_cancel₀ q hRnz).symm
    have key : ∀ a : ℝ, p * Real.cos a + q * Real.sin a = R * Real.cos (a - δ) := by
      intro a
      rw [hcp, hsp, Real.cos_sub]
      ring
    have habs : (∫ a in (0:ℝ)..(2 * Real.pi), |p * Real.cos a + q * Real.sin a|)
        = (∫ a in (0:ℝ)..(2 * Real.pi), R * |Real.cos (a - δ)|) := by
      refine intervalIntegral.integral_congr (fun a _ => ?_)
      rw [key, abs_mul, abs_of_nonneg hR0]
    have hper : Function.Periodic (fun u : ℝ => |Real.cos u|) (2 * Real.pi) :=
      fun x => congrArg abs (Real.cos_add_two_pi x)
    have hshift : (∫ a in (0:ℝ)..(2 * Real.pi), R * |Real.cos (a - δ)|)
        = R * (∫ u in (0:ℝ)..(2 * Real.pi), |Real.cos u|) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hcomp : (∫ x in (0:ℝ)..(2 * Real.pi), |Real.cos (x - δ)|)
          = ∫ y in (0 - δ)..(2 * Real.pi - δ), |Real.cos y| := by
        simpa only using
          (intervalIntegral.integral_comp_sub_right (fun u : ℝ => |Real.cos u|) δ :
            (∫ x in (0:ℝ)..(2 * Real.pi), |Real.cos (x - δ)|)
              = ∫ y in (0 - δ)..(2 * Real.pi - δ), |Real.cos y|)
      rw [hcomp]
      have hbound : (0:ℝ) - δ = -δ ∧ (2:ℝ) * Real.pi - δ = -δ + 2 * Real.pi := by
        constructor <;> ring
      rw [hbound.1, hbound.2]
      have h := hper.intervalIntegral_add_eq (-δ) 0
      simp only [zero_add] at h
      exact h
    rw [habs, hshift, int_abs_cos]
    ring


/-! ## linear functional expansion in the standard basis -/

theorem lin_apply3 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ) :
    D v = v 0 * D (Pi.single (0 : Fin 3) 1) + v 1 * D (Pi.single (1 : Fin 3) 1)
      + v 2 * D (Pi.single (2 : Fin 3) 1) := by
  have hv : v = v 0 • Pi.single (0 : Fin 3) 1 + v 1 • Pi.single (1 : Fin 3) 1
      + v 2 • Pi.single (2 : Fin 3) 1 := by
    funext j
    fin_cases j <;> simp
  have h1 : D v = D (v 0 • Pi.single (0 : Fin 3) 1 + v 1 • Pi.single (1 : Fin 3) 1
      + v 2 • Pi.single (2 : Fin 3) 1) := congrArg D hv
  rw [h1, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  -- simp closed the goal

/-! ## Parseval for the tangent frame at `toSphere θ φ` -/

theorem c2p_parseval (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (θ φ : ℝ) :
    (∑ i : Fin 3, (D (Pi.single i 1)) ^ 2) - (D (SphereLib.Slepian.toSphere θ φ)) ^ 2
      = (D ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) ^ 2
        + (D ![-Real.sin φ, Real.cos φ, 0]) ^ 2 := by
  have hsum : (∑ i : Fin 3, (D (Pi.single i 1)) ^ 2)
      = (D (Pi.single (0 : Fin 3) 1)) ^ 2 + (D (Pi.single (1 : Fin 3) 1)) ^ 2
        + (D (Pi.single (2 : Fin 3) 1)) ^ 2 := by
    rw [Fin.sum_univ_three]
  have hx : D (SphereLib.Slepian.toSphere θ φ)
      = Real.sin θ * Real.cos φ * D (Pi.single (0 : Fin 3) 1)
        + Real.sin θ * Real.sin φ * D (Pi.single (1 : Fin 3) 1)
        + Real.cos θ * D (Pi.single (2 : Fin 3) 1) := by
    rw [lin_apply3]
    simp only [SphereLib.Slepian.toSphere, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    -- simp closed the goal
  have he1 : D ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
      = Real.cos θ * Real.cos φ * D (Pi.single (0 : Fin 3) 1)
        + Real.cos θ * Real.sin φ * D (Pi.single (1 : Fin 3) 1)
        - Real.sin θ * D (Pi.single (2 : Fin 3) 1) := by
    rw [lin_apply3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have he2 : D ![-Real.sin φ, Real.cos φ, 0]
      = -Real.sin φ * D (Pi.single (0 : Fin 3) 1)
        + Real.cos φ * D (Pi.single (1 : Fin 3) 1) := by
    rw [lin_apply3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hA : (Real.cos φ * D (Pi.single (0 : Fin 3) 1) + Real.sin φ * D (Pi.single (1 : Fin 3) 1)) ^ 2
      + (-Real.sin φ * D (Pi.single (0 : Fin 3) 1) + Real.cos φ * D (Pi.single (1 : Fin 3) 1)) ^ 2
        = (D (Pi.single (0 : Fin 3) 1)) ^ 2 + (D (Pi.single (1 : Fin 3) 1)) ^ 2 := by
    linear_combination ((D (Pi.single (0 : Fin 3) 1)) ^ 2 + (D (Pi.single (1 : Fin 3) 1)) ^ 2)
      * Real.cos_sq_add_sin_sq φ
  rw [hsum, hx, he1, he2]
  linear_combination
    (-(1:ℝ)) * hA
    + (-((Real.cos φ * D (Pi.single (0 : Fin 3) 1) + Real.sin φ * D (Pi.single (1 : Fin 3) 1)) ^ 2
        + (D (Pi.single (2 : Fin 3) 1)) ^ 2)) * Real.sin_sq_add_cos_sq θ

theorem c2p_sgrad_sq (u : (Fin 3 → ℝ) → ℝ) (θ φ : ℝ) :
    (c2Sgrad u
        (SphereLib.Slepian.toSphere θ φ)) ^ 2
      = (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
          ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) ^ 2
        + (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ) ![-Real.sin φ, Real.cos φ, 0]) ^ 2 := by
  have harg : (∑ i : Fin 3, (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ) (Pi.single i 1)) ^ 2)
      - (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ φ)) ^ 2
      = (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
          ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) ^ 2
        + (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ) ![-Real.sin φ, Real.cos φ, 0]) ^ 2 :=
    c2p_parseval (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)) θ φ
  have hnn : 0 ≤ (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
          ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) ^ 2
        + (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ) ![-Real.sin φ, Real.cos φ, 0]) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold c2Sgrad
  rw [harg]
  exact Real.sq_sqrt hnn

theorem int_congr3 (F G : ℝ → ℝ → ℝ → ℝ) (h : ∀ θ φ a, F θ φ a = G θ φ a) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ a)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        G θ φ a) := by
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  refine intervalIntegral.integral_congr (fun φ _ => ?_)
  exact intervalIntegral.integral_congr (fun a _ => h θ φ a)

theorem c2pK_zero (u : (Fin 3 → ℝ) → ℝ) :
    c2pK u 0 = 4 * c2pA u := by
  have hp : ∀ θ φ a : ℝ,
      (|fderiv ℝ u
          (Real.cos 0 • SphereLib.Slepian.toSphere θ φ +
            Real.sin 0 • (Real.cos a • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ,
                  -Real.sin θ]
              + Real.sin a • ![-Real.sin φ, Real.cos φ, 0]))
          (-Real.sin 0 • SphereLib.Slepian.toSphere θ φ +
            Real.cos 0 • (Real.cos a • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ,
                  -Real.sin θ]
              + Real.sin a • ![-Real.sin φ, Real.cos φ, 0]))| * Real.sin θ)
      = (|fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
            (Real.cos a • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
              + Real.sin a • ![-Real.sin φ, Real.cos φ, 0])| * Real.sin θ) := by
    intro θ φ a
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, zero_add,
      neg_zero]
  have hstep1 : c2pK u 0
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          (|fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
              (Real.cos a • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
                + Real.sin a • ![-Real.sin φ, Real.cos φ, 0])| * Real.sin θ) := by
    unfold c2pK
    exact int_congr3 _ _ hp
  have hlin : ∀ θ φ a : ℝ,
      fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
          (Real.cos a • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
            + Real.sin a • ![-Real.sin φ, Real.cos φ, 0])
        = (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
            ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) * Real.cos a
          + (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ) ![-Real.sin φ, Real.cos φ, 0]) * Real.sin a := by
    intro θ φ a
    rw [(fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)).map_add,
      (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)).map_smul,
      (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)).map_smul]
    simp only [smul_eq_mul]
    ring
  have hstep3 :
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          (|fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
              (Real.cos a • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
                + Real.sin a • ![-Real.sin φ, Real.cos φ, 0])| * Real.sin θ))
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          (4 * c2Sgrad u
              (SphereLib.Slepian.toSphere θ φ)) * Real.sin θ := by
    have hcong : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ a in (0:ℝ)..(2 * Real.pi),
            (|fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
                (Real.cos a • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
                  + Real.sin a • ![-Real.sin φ, Real.cos φ, 0])| * Real.sin θ))
        = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
            ∫ a in (0:ℝ)..(2 * Real.pi),
              (|(fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
                    ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) * Real.cos a
                  + (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
                    ![-Real.sin φ, Real.cos φ, 0]) * Real.sin a| * Real.sin θ)) :=
      int_congr3 _ _ (fun θ φ a => congrArg (fun t => |t| * Real.sin θ) (hlin θ φ a))
    rw [hcong]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    refine intervalIntegral.integral_congr (fun φ _ => ?_)
    rw [intervalIntegral.integral_mul_const]
    have hai : (∫ a in (0:ℝ)..(2 * Real.pi),
        |(fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
              ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) * Real.cos a
            + (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
              ![-Real.sin φ, Real.cos φ, 0]) * Real.sin a|)
        = 4 * Real.sqrt ((fderiv ℝ u (SphereLib.Slepian.toSphere θ φ)
              ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) ^ 2
            + (fderiv ℝ u (SphereLib.Slepian.toSphere θ φ) ![-Real.sin φ, Real.cos φ, 0]) ^ 2) :=
      alpha_int _ _
    have hnn : 0 ≤ c2Sgrad u
        (SphereLib.Slepian.toSphere θ φ) := by
      unfold c2Sgrad
      exact Real.sqrt_nonneg _
    rw [hai, ← c2p_sgrad_sq u θ φ, Real.sqrt_sq_eq_abs, abs_of_nonneg hnn]
  have hstep4 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          (4 * c2Sgrad u
              (SphereLib.Slepian.toSphere θ φ)) * Real.sin θ)
      = 4 * c2pA u := by
    have hinner : ∀ θ : ℝ, (∫ φ in (0:ℝ)..(2 * Real.pi),
        (4 * c2Sgrad u
            (SphereLib.Slepian.toSphere θ φ)) * Real.sin θ)
        = 4 * (∫ φ in (0:ℝ)..(2 * Real.pi),
          c2Sgrad u
              (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) := by
      intro θ
      have hcong : (∫ φ in (0:ℝ)..(2 * Real.pi),
          (4 * c2Sgrad u
              (SphereLib.Slepian.toSphere θ φ)) * Real.sin θ)
          = (∫ φ in (0:ℝ)..(2 * Real.pi),
            4 * (c2Sgrad u
                (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)) :=
        intervalIntegral.integral_congr (fun φ _ => by ring)
      rw [hcong]
      exact intervalIntegral.integral_const_mul (a := 0) (b := 2 * Real.pi) (μ := MeasureTheory.volume) 4
        (fun φ : ℝ => c2Sgrad u
          (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
    rw [intervalIntegral.integral_congr (fun θ _ => hinner θ)]
    have hθ := intervalIntegral.integral_const_mul (a := 0) (b := Real.pi) (μ := MeasureTheory.volume) 4
      (fun θ : ℝ => ∫ φ in (0:ℝ)..(2 * Real.pi),
        c2Sgrad u
            (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
    rw [hθ]
    rfl
  rw [hstep1, hstep3, hstep4]

/-- LEAF (unproved): the POLARANY/Fubini/FTC assembly.  For every `u ∈ C¹(ℝ³)` and bounded
measurable `g ≥ 0`,

  c2Pair (fun p => u (toSphere p.1 p.2)) g ≤ ∫₀^π g r sin r (∫₀^r K(u,s) ds) dr.

Content: apply the staged `SphereLib.Internal.Crossing.PolarCoordinateIntegral.whole` to the inner (θ',φ')
integral of `c2Pair` with G z = g (arccos (x·z)) * |u x − u z| (needs the standard bounded
modification G' = G on the unit sphere, 0 elsewhere, since POLARANY needs a globally bounded G
and u is only continuous; then compactness of the sphere), use `sphereDist_eq_arccos_dot`,
`c2p_polar_dot`, `c2p_polar_arccos` to get `sphereDist = d`, apply the pointwise FTC bound
`c2p_ftc`, and reorder with Fubini for bounded measurable integrands on the four boxes
(compare the staged `c2_halve`, whose c2h_I4
machinery does the same reordering for indicator kernels). -/
theorem c2p_assembly : ∀ (u : (Fin 3 → ℝ) → ℝ) (g : ℝ → ℝ), ContDiff ℝ 1 u → Measurable g →
    (∀ t, 0 ≤ g t) → (∃ M, ∀ t, g t ≤ M) →
    c2Pair
        (fun p => u (SphereLib.Slepian.toSphere p.1 p.2)) g ≤
      ∫ r in (0:ℝ)..Real.pi, g r * Real.sin r * (∫ s in (0:ℝ)..r, c2pK u s) := SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.main

/-- LEAF (unproved): geodesic-flow invariance (the analytic heart).  For `s ≥ 0`,
`K(u,s) = K(u,0)`: the great-circle flow `(x, v_a) ↦ (γ_{x,a}(s), γ'_{x,a}(s))` preserves
`dA(x) da`.  The case `s = 0` is the theorem `c2pK_zero` proved in this file; combined with the
previous lemma this gives `K(u,s) = 4 A(u)` for all `s`.  Numerically verified
(scripts/flow_check.py). -/
theorem int_a_shift (F : ℝ → ℝ → ℝ → ℝ) (c : ℝ)
    (hper : ∀ θ φ a, F θ φ (a + 2 * Real.pi) = F θ φ a) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ a)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        F θ φ (a + c)) := by
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  refine intervalIntegral.integral_congr (fun φ _ => ?_)
  have hgper : Function.Periodic (fun a : ℝ => F θ φ a) (2 * Real.pi) := by
    intro t
    exact hper θ φ t
  rw [intervalIntegral.integral_comp_add_right (fun a : ℝ => F θ φ a) c (a := 0) (b := 2 * Real.pi)]
  simp only [zero_add]
  rw [add_comm (2 * Real.pi) c]
  have h2 := hgper.intervalIntegral_add_eq c 0
  simp only [zero_add] at h2
  rw [h2]

theorem flow_pair1 (y z : Fin 3 → ℝ) (s t : ℝ) :
    Real.cos s • (Real.cos t • y + Real.sin t • z)
        + Real.sin s • (-Real.sin t • y + Real.cos t • z)
      = Real.cos (t + s) • y + Real.sin (t + s) • z := by
  have hA : Real.cos s * Real.cos t + Real.sin s * -Real.sin t = Real.cos (t + s) := by
    rw [Real.cos_add]
    ring
  have hB : Real.cos s * Real.sin t + Real.sin s * Real.cos t = Real.sin (t + s) := by
    rw [Real.sin_add]
    ring
  have e1 : (Real.cos s * Real.cos t) • y + (Real.sin s * -Real.sin t) • y
      = Real.cos (t + s) • y := by
    rw [← add_smul, hA]
  have e2 : (Real.cos s * Real.sin t) • z + (Real.sin s * Real.cos t) • z
      = Real.sin (t + s) • z := by
    rw [← add_smul, hB]
  simp only [smul_add, smul_smul]
  calc (Real.cos s * Real.cos t) • y + (Real.cos s * Real.sin t) • z
        + ((Real.sin s * -Real.sin t) • y + (Real.sin s * Real.cos t) • z)
        = ((Real.cos s * Real.cos t) • y + (Real.sin s * -Real.sin t) • y)
          + ((Real.cos s * Real.sin t) • z + (Real.sin s * Real.cos t) • z) := by abel
      _ = Real.cos (t + s) • y + Real.sin (t + s) • z := by rw [e1, e2]

theorem flow_pair2 (y z : Fin 3 → ℝ) (s t : ℝ) :
    -Real.sin s • (Real.cos t • y + Real.sin t • z)
        + Real.cos s • (-Real.sin t • y + Real.cos t • z)
      = -Real.sin (t + s) • y + Real.cos (t + s) • z := by
  have hA : -Real.sin s * Real.cos t + Real.cos s * -Real.sin t = -Real.sin (t + s) := by
    rw [Real.sin_add]
    ring
  have hB : -Real.sin s * Real.sin t + Real.cos s * Real.cos t = Real.cos (t + s) := by
    rw [Real.cos_add]
    ring
  have e1 : (-Real.sin s * Real.cos t) • y + (Real.cos s * -Real.sin t) • y
      = -Real.sin (t + s) • y := by
    rw [← add_smul, hA]
  have e2 : (-Real.sin s * Real.sin t) • z + (Real.cos s * Real.cos t) • z
      = Real.cos (t + s) • z := by
    rw [← add_smul, hB]
  simp only [smul_add, smul_smul]
  calc ((-Real.sin s * Real.cos t) • y + (-Real.sin s * Real.sin t) • z)
        + ((Real.cos s * -Real.sin t) • y + (Real.cos s * Real.cos t) • z)
        = ((-Real.sin s * Real.cos t) • y + (Real.cos s * -Real.sin t) • y)
          + ((-Real.sin s * Real.sin t) • z + (Real.cos s * Real.cos t) • z) := by abel
      _ = -Real.sin (t + s) • y + Real.cos (t + s) • z := by rw [e1, e2]

/-- the flow identity at the level of the kernel: Phi_s o Phi_t = Phi_{t+s} -/
theorem flow_compose (u : (Fin 3 → ℝ) → ℝ) (y z : Fin 3 → ℝ) (s t : ℝ) :
    c2pH u s (Real.cos t • y + Real.sin t • z) (-Real.sin t • y + Real.cos t • z)
      = c2pH u 0 (Real.cos (t + s) • y + Real.sin (t + s) • z)
          (-Real.sin (t + s) • y + Real.cos (t + s) • z) := by
  unfold c2pH
  simp only [Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, add_zero, one_smul, zero_add]
  rw [flow_pair1 y z s t, flow_pair2 y z s t]



noncomputable def c2pInt0 (u : (Fin 3 → ℝ) → ℝ) (θ φ a : ℝ) : ℝ :=
  |fderiv ℝ u (SphereLib.Slepian.toSphere θ φ) (c2pW θ φ a)| * Real.sin θ

noncomputable def c2pIntPi (u : (Fin 3 → ℝ) → ℝ) (θ φ a : ℝ) : ℝ :=
  |fderiv ℝ u (- SphereLib.Slepian.toSphere θ φ) (c2pW θ φ a)| * Real.sin θ

theorem c2pE1_pi (θ φ : ℝ) : c2pE1 (Real.pi - θ) (φ + Real.pi) = c2pE1 θ φ := by
  funext i
  fin_cases i <;> simp only [c2pE1, Matrix.cons_val_zero', Matrix.cons_val_succ', Real.sin_pi_sub,
    Real.cos_pi_sub, Real.sin_add_pi, Real.cos_add_pi] <;> ring

theorem c2pE2_pi (θ φ : ℝ) : c2pE2 (Real.pi - θ) (φ + Real.pi) = - c2pE2 θ φ := by
  funext i
  fin_cases i <;> simp only [c2pE2, Matrix.cons_val_zero', Matrix.cons_val_succ', Pi.neg_apply,
    Real.sin_add_pi, Real.cos_add_pi] <;> ring

theorem toSphere_pi (θ φ : ℝ) :
    SphereLib.Slepian.toSphere (Real.pi - θ) (φ + Real.pi)
      = - SphereLib.Slepian.toSphere θ φ := by
  funext i
  fin_cases i <;> simp only [SphereLib.Slepian.toSphere, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Pi.neg_apply, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add_pi, Real.cos_add_pi] <;> ring

theorem c2pW_pi (θ φ a : ℝ) : c2pW (Real.pi - θ) (φ + Real.pi) a = c2pW θ φ (-a) := by
  simp only [c2pW, c2pE1_pi, c2pE2_pi, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]
  <;> abel

theorem toSphere_per (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ (φ + 2 * Real.pi) = SphereLib.Slepian.toSphere θ φ := by
  funext i
  fin_cases i <;> simp only [SphereLib.Slepian.toSphere, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem c2pE1_per (θ φ : ℝ) : c2pE1 θ (φ + 2 * Real.pi) = c2pE1 θ φ := by
  funext i
  fin_cases i <;> simp only [c2pE1, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem c2pE2_per (θ φ : ℝ) : c2pE2 θ (φ + 2 * Real.pi) = c2pE2 θ φ := by
  funext i
  fin_cases i <;> simp only [c2pE2, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem c2pW_per (θ φ a : ℝ) : c2pW θ (φ + 2 * Real.pi) a = c2pW θ φ a := by
  simp only [c2pW, c2pE1_per, c2pE2_per]

theorem c2pW_aper (θ φ a : ℝ) : c2pW θ φ (a + 2 * Real.pi) = c2pW θ φ a := by
  simp only [c2pW, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! integral rearrangements -/

theorem int_theta_reflect (F : ℝ → ℝ → ℝ → ℝ) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ a)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        F (Real.pi - θ) φ a) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F t φ a)
    (Real.pi) (a := 0) (b := Real.pi)
  simp only [sub_self, sub_zero] at h
  exact h.symm

theorem int_phi_shift (F : ℝ → ℝ → ℝ → ℝ) (c : ℝ)
    (hper : ∀ θ φ a, F θ (φ + 2 * Real.pi) a = F θ φ a) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ a)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        F θ (φ + c) a) := by
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  have hgper : Function.Periodic (fun φ : ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ a)
      (2 * Real.pi) := by
    intro t
    exact intervalIntegral.integral_congr (fun a _ => hper θ t a)
  have h1 : (∫ φ in (0:ℝ)..(2 * Real.pi), (∫ a in (0:ℝ)..(2 * Real.pi), F θ (φ + c) a))
      = (∫ φ in (0:ℝ)..(2 * Real.pi), (∫ a in (0:ℝ)..(2 * Real.pi), F θ φ a)) := by
    rw [intervalIntegral.integral_comp_add_right
      (fun φ : ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ a) c (a := 0) (b := 2 * Real.pi)]
    simp only [zero_add]
    rw [add_comm (2 * Real.pi) c]
    have h2 := hgper.intervalIntegral_add_eq c 0
    simp only [zero_add] at h2
    rw [h2]
  exact h1.symm

theorem int_a_reflect (F : ℝ → ℝ → ℝ → ℝ)
    (hper : ∀ θ φ a, F θ φ (a + 2 * Real.pi) = F θ φ a) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F θ φ a)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        F θ φ (-a)) := by
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  refine intervalIntegral.integral_congr (fun φ _ => ?_)
  have hgper : Function.Periodic (fun a : ℝ => F θ φ a) (2 * Real.pi) := by
    intro t
    exact hper θ φ t
  rw [intervalIntegral.integral_comp_neg (fun a : ℝ => F θ φ a) (a := 0) (b := 2 * Real.pi)]
  simp only [neg_zero]
  have h2 := hgper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simp only [neg_add_cancel, zero_add] at h2
  exact h2.symm

theorem c2pK_per (u : (Fin 3 → ℝ) → ℝ) (s : ℝ) : c2pK u (s + 2 * Real.pi) = c2pK u s := by
  unfold c2pK
  refine int_congr3 _ _ (fun θ φ a => ?_)
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem c2pK_pi (u : (Fin 3 → ℝ) → ℝ) : c2pK u Real.pi = c2pK u 0 := by
  have hpi : c2pK u Real.pi
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pIntPi u θ φ a := by
    unfold c2pK
    refine int_congr3 _ _ (fun θ φ a => ?_)
    simp only [c2pIntPi, Real.cos_pi, Real.sin_pi, neg_zero, zero_smul, add_zero, one_smul,
      zero_add, neg_one_smul, c2pW, c2pE1, c2pE2]
    rw [(fderiv ℝ u (- SphereLib.Slepian.toSphere θ φ)).map_neg, abs_neg]
  have h0 : c2pK u 0
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pInt0 u θ φ a := by
    unfold c2pK
    refine int_congr3 _ _ (fun θ φ a => ?_)
    simp only [c2pInt0, Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, add_zero, one_smul,
      zero_add, c2pW, c2pE1, c2pE2]
  rw [hpi, h0]
  have step1 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), c2pIntPi u θ φ a)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        c2pIntPi u (Real.pi - θ) φ a) := int_theta_reflect _
  have step2 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), c2pIntPi u (Real.pi - θ) φ a)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        c2pIntPi u (Real.pi - θ) (φ + Real.pi) a) := by
    refine int_phi_shift (fun θ φ a => c2pIntPi u (Real.pi - θ) φ a) Real.pi
      (fun θ φ a => ?_)
    simp only [c2pIntPi, c2pW_per, toSphere_per]
  have step3 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), c2pIntPi u (Real.pi - θ) (φ + Real.pi) a)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        c2pIntPi u (Real.pi - θ) (φ + Real.pi) (-a)) := by
    refine int_a_reflect (fun θ φ a => c2pIntPi u (Real.pi - θ) (φ + Real.pi) a)
      (fun θ φ a => ?_)
    simp only [c2pIntPi, c2pW_aper]
  rw [step1, step2, step3]
  refine int_congr3 _ _ (fun θ φ a => ?_)
  simp only [c2pIntPi, c2pInt0, toSphere_pi, c2pW_pi, Real.sin_pi_sub, neg_neg]

/-! ## the one remaining identity (declared leaf) -/

theorem c2f_inv : ∀ (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ), Continuous F → c2fI (fun R => F R.transpose) = c2fI F := SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralTransposeInvariance.main

theorem c2f_left : ∀ (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ), Continuous F → ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    c2fI (fun R => F (Q * R)) = c2fI F := SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralRotationInvariance.main

theorem c2f_assemble :
    (∀ (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ), Continuous F → c2fI (fun R => F R.transpose) = c2fI F) →
    (∀ (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ), Continuous F → ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    c2fI (fun R => F (Q * R)) = c2fI F) →
    ∀ (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ),
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => H p.1 p.2) →
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      H (SphereLib.Slepian.toSphere θ φ) (c2pW θ φ a) * Real.sin θ)
    = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ t in (0:ℝ)..(2 * Real.pi),
      H (Real.cos t • c2pE1 θ φ + Real.sin t • c2pE2 θ φ)
        (-Real.sin t • c2pE1 θ φ + Real.cos t • c2pE2 θ φ) * Real.sin θ) := SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralSphericalFormula.main

theorem c2p_fibration : ∀ (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ),
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => H p.1 p.2) →
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      H (SphereLib.Slepian.toSphere θ φ) (c2pW θ φ a) * Real.sin θ)
    = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ t in (0:ℝ)..(2 * Real.pi),
      H (Real.cos t • c2pE1 θ φ + Real.sin t • c2pE2 θ φ)
        (-Real.sin t • c2pE1 θ φ + Real.cos t • c2pE2 θ φ) * Real.sin θ) :=
  c2f_assemble c2f_inv c2f_left

/-! ## reduction of the item to the leaf -/

theorem c2p_kernel_cont (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (s : ℝ) :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c2pH u s p.1 p.2) := by
  unfold c2pH
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  exact ((hd.comp (by fun_prop)).clm_apply (by fun_prop)).abs

theorem c2p_fibred (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (s : ℝ)
    (hfib : ∀ (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ),
      Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => H p.1 p.2) →
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        H (SphereLib.Slepian.toSphere θ φ) (c2pW θ φ a) * Real.sin θ)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ t in (0:ℝ)..(2 * Real.pi),
        H (Real.cos t • c2pE1 θ φ + Real.sin t • c2pE2 θ φ)
          (-Real.sin t • c2pE1 θ φ + Real.cos t • c2pE2 θ φ) * Real.sin θ)) :
    c2pK u s = c2pK u 0 := by
  have hpi0 : c2pK u 0
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pH u 0 (SphereLib.Slepian.toSphere θ φ) (c2pW θ φ a) * Real.sin θ := by
    unfold c2pK
    refine int_congr3 _ _ (fun θ φ a => ?_)
    simp only [c2pH, c2pW, c2pE1, c2pE2]
  have hpis : c2pK u s
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pH u s (SphereLib.Slepian.toSphere θ φ) (c2pW θ φ a) * Real.sin θ := by
    unfold c2pK
    refine int_congr3 _ _ (fun θ φ a => ?_)
    simp only [c2pH, c2pW, c2pE1, c2pE2]
  rw [hpis, hpi0]
  rw [hfib (c2pH u s) (c2p_kernel_cont u hu s)]
  have hshift : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ t in (0:ℝ)..(2 * Real.pi),
          c2pH u s (Real.cos t • c2pE1 θ φ + Real.sin t • c2pE2 θ φ)
            (-Real.sin t • c2pE1 θ φ + Real.cos t • c2pE2 θ φ) * Real.sin θ)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ t in (0:ℝ)..(2 * Real.pi),
          c2pH u 0 (Real.cos (t + s) • c2pE1 θ φ + Real.sin (t + s) • c2pE2 θ φ)
            (-Real.sin (t + s) • c2pE1 θ φ + Real.cos (t + s) • c2pE2 θ φ) * Real.sin θ) :=
    int_congr3 _ _ (fun θ φ t =>
      congrArg (fun w : ℝ => w * Real.sin θ)
        (flow_compose u (c2pE1 θ φ) (c2pE2 θ φ) s t))
  rw [hshift]
  have hper : ∀ θ φ t : ℝ,
      (c2pH u 0 (Real.cos (t + 2 * Real.pi) • c2pE1 θ φ
            + Real.sin (t + 2 * Real.pi) • c2pE2 θ φ)
          (-Real.sin (t + 2 * Real.pi) • c2pE1 θ φ
            + Real.cos (t + 2 * Real.pi) • c2pE2 θ φ) * Real.sin θ)
        = (c2pH u 0 (Real.cos t • c2pE1 θ φ + Real.sin t • c2pE2 θ φ)
          (-Real.sin t • c2pE1 θ φ + Real.cos t • c2pE2 θ φ) * Real.sin θ) := by
    intro θ φ t
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hback := int_a_shift
    (fun θ φ t => c2pH u 0 (Real.cos t • c2pE1 θ φ + Real.sin t • c2pE2 θ φ)
      (-Real.sin t • c2pE1 θ φ + Real.cos t • c2pE2 θ φ) * Real.sin θ) s hper
  rw [← hback]
  rw [← hfib (c2pH u 0) (c2p_kernel_cont u hu 0)]

theorem c2p_flow_invariance : ∀ (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (s : ℝ) (hs : 0 ≤ s),
    c2pK u s = c2pK u 0 := by
  intro u hu s hs
  exact c2p_fibred u hu s c2p_fibration

/-- The item statement, formally reduced to the two leaves above (machine-checked glue). -/

theorem c2_flow :
    ∀ (u : (Fin 3 → ℝ) → ℝ) (g : ℝ → ℝ), ContDiff ℝ 1 u → Measurable g → (∀ t, 0 ≤ g t) →
    (∃ M, ∀ t, g t ≤ M) →
    c2Pair
        (fun p => u (SphereLib.Slepian.toSphere p.1 p.2)) g ≤
      4 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        c2Sgrad u
          (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) *
      ∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r := by
  intro u g hu hg hg0 hgM
  have hK : ∀ s : ℝ, 0 ≤ s → c2pK u s = 4 * c2pA u := fun s hs =>
    (c2p_flow_invariance u hu s hs).trans (c2pK_zero u)
  have h1 : (∫ r in (0:ℝ)..Real.pi, g r * Real.sin r * (∫ s in (0:ℝ)..r, c2pK u s))
      = ∫ r in (0:ℝ)..Real.pi, g r * Real.sin r * ((r - 0) * (4 * c2pA u)) := by
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    have hr0 : 0 ≤ r := by
      have hrr := hr
      rw [Set.uIcc_of_le Real.pi_nonneg] at hrr
      exact hrr.1
    have hinner : (∫ s in (0:ℝ)..r, c2pK u s) = (r - 0) * (4 * c2pA u) := by
      have hcongr : Set.EqOn (fun s => c2pK u s) (fun _ => 4 * c2pA u) (Set.uIcc 0 r) := by
        intro s hs
        have hss := hs
        rw [Set.uIcc_of_le hr0] at hss
        exact hK s hss.1
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hinner]
  have h2 : (∫ r in (0:ℝ)..Real.pi, g r * Real.sin r * ((r - 0) * (4 * c2pA u)))
      = (4 * c2pA u) * ∫ r in (0:ℝ)..Real.pi, g r * r * Real.sin r := by
    have key : ∀ r : ℝ, g r * Real.sin r * ((r - 0) * (4 * c2pA u))
        = (4 * c2pA u) * (g r * r * Real.sin r) := by
      intro r
      rw [sub_zero]
      ring
    rw [intervalIntegral.integral_congr (fun r _ => key r),
      intervalIntegral.integral_const_mul]
  calc c2Pair
        (fun p => u (SphereLib.Slepian.toSphere p.1 p.2)) g
      ≤ ∫ r in (0:ℝ)..Real.pi, g r * Real.sin r * (∫ s in (0:ℝ)..r, c2pK u s) :=
        c2p_assembly u g hu hg hg0 hgM
    _ = (4 * c2pA u) * ∫ r in (0:ℝ)..Real.pi, g r * r * Real.sin r := by rw [h1, h2]
    _ = 4 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        c2Sgrad u
          (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) *
        ∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r := rfl

theorem c2_halve : ∀ (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ), MeasurableSet Ω → Measurable g → (∀ t, 0 ≤ g t) →
    (∃ M, ∀ t, g t ≤ M) →
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') =
      c2Pair (Ω.indicator (fun _ => (1 : ℝ))) g / 2 := SphereLib.Internal.Region.C2DomainCrossingBound.CrossingIntegralHalfSymmetry.main

theorem c2_chain : ∀ (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (x : Fin 3 → ℝ), ContDiff ℝ 2 f → 0 < ε →
    c2Sgrad (c2Smooth f ε) x = deriv Real.smoothTransition (f x / ε + 1 / 2) / ε * c2Sgrad f x := SphereLib.Internal.Region.C2DomainCrossingBound.SmoothTransitionGradientScale.main

theorem c2_limit : ∀ (f : (Fin 3 → ℝ) → ℝ) (B l : ℝ) (g : ℝ → ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → |fderiv ℝ f x v| ≤ B) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    Measurable g → (∀ t, 0 ≤ g t) → (∃ M, ∀ t, g t ≤ M) →
    Filter.Tendsto (fun ε : ℝ => c2Pair (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c2Pair ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator (fun _ => (1 : ℝ))) g)) := SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.main

theorem c2_omega_meas (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    MeasurableSet {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} := by
  have hcont : Continuous (fun p : ℝ × ℝ => f (SphereLib.Slepian.toSphere p.1 p.2)) :=
    hf.continuous.comp (SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere)
  have hcl : IsClosed {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} :=
    isClosed_le continuous_const hcont
  exact hcl.measurableSet

theorem c2_eps_nonneg (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    0 ≤ (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
        c2Sgrad f (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) := by
  have hpt : ∀ θ φ : ℝ, θ ∈ Set.Icc (0 : ℝ) Real.pi → φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      0 ≤ deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
        c2Sgrad f (SphereLib.Slepian.toSphere θ φ) * Real.sin θ := by
    intro θ φ hθ hφ
    have hder : 0 ≤ deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) :=
      Monotone.deriv_nonneg Real.smoothTransition.monotone
    have hdiv : 0 ≤ deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε :=
      div_nonneg hder (le_of_lt hε)
    have hsgr : 0 ≤ c2Sgrad f (SphereLib.Slepian.toSphere θ φ) := Real.sqrt_nonneg _
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    exact mul_nonneg (mul_nonneg hdiv hsgr) hsin
  exact intervalIntegral.integral_nonneg (Real.pi_pos.le) (fun θ hθ =>
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun φ hφ => hpt θ φ hθ hφ))

theorem c2_ig_nonneg (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) :
    0 ≤ ∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r :=
  intervalIntegral.integral_nonneg (Real.pi_pos.le) (fun r hr => by
    have hr0 : 0 ≤ r := (Set.mem_Icc.mp hr).1
    have hsin : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc (Set.mem_Icc.mp hr)
    exact mul_nonneg (mul_nonneg (hg0 r) hr0) hsin)

theorem main_of
    (hcross8 : ∀ (u : (Fin 3 → ℝ) → ℝ) (g : ℝ → ℝ), ContDiff ℝ 1 u → Measurable g →
      (∀ t, 0 ≤ g t) → (∃ M, ∀ t, g t ≤ M) →
      c2Pair (fun p => u (SphereLib.Slepian.toSphere p.1 p.2)) g ≤
        8 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          c2Sgrad u (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) *
        (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r))
    (hlimit : ∀ (f : (Fin 3 → ℝ) → ℝ) (B l : ℝ) (g : ℝ → ℝ), ContDiff ℝ 2 f → 0 < l →
      (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → |fderiv ℝ f x v| ≤ B) →
      (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
        ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
      Measurable g → (∀ t, 0 ≤ g t) → (∃ M, ∀ t, g t ≤ M) →
      Filter.Tendsto (fun ε : ℝ => c2Pair (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (c2Pair ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
          (fun _ => (1 : ℝ))) g))) :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → |fderiv ℝ f x v| ≤ B) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    Filter.Tendsto
      (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
          c2Sgrad f (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
    SphereLib.Slepian.crossingBound {p | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} P := by
  intro f B l P hf hl hB htr hlim
  have hΩ : MeasurableSet {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} :=
    c2_omega_meas f hf
  have hP : 0 ≤ P := by
    have hae : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
            c2Sgrad f (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) :=
      eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.of_forall (fun ε hε => c2_eps_nonneg f ε hε))
    exact ge_of_tendsto hlim hae
  intro g hg hg0 hgB
  obtain ⟨M, hM⟩ := hgB
  have hgB' : ∃ M, ∀ t, g t ≤ M := ⟨M, hM⟩
  have hIg : 0 ≤ ∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r := c2_ig_nonneg g hg0
  have hh : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
          (fun _ => (1 : ℝ)) (θ, φ) *
          (1 - {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
            (fun _ => (1 : ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      = c2Pair ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
          (fun _ => (1 : ℝ))) g / 2 :=
    c2_halve
      {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} g hΩ hg hg0 hgB'
  have hlim2 : Filter.Tendsto
      (fun ε : ℝ => c2Pair (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c2Pair ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
        (fun _ => (1 : ℝ))) g)) :=
    hlimit f B l g hf hl hB htr hg hg0 hgB'
  have hcross8ε : ∀ ε : ℝ, 0 < ε →
      c2Pair (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g ≤
        8 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
            c2Sgrad f (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) *
        (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r) := by
    intro ε hε
    have h1 := hcross8 (c2Smooth f ε) g
      (by
        have hinner : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => f x / ε + 1 / 2) := by
          have h1 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => f x) := hf.of_le (by norm_num)
          exact (h1.div_const ε).add (contDiff_const)
        have houter : ContDiff ℝ 1 Real.smoothTransition :=
          by simpa using Real.smoothTransition.contDiff (n := 1)
        show ContDiff ℝ 1 (fun x : Fin 3 → ℝ => Real.smoothTransition (f x / ε + 1 / 2))
        exact houter.comp hinner)
      hg hg0 hgB'
    have hchain : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        c2Sgrad (c2Smooth f ε) (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
        = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
            c2Sgrad f (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) := by
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      refine intervalIntegral.integral_congr (fun φ _ => ?_)
      rw [c2_chain f ε
        (SphereLib.Slepian.toSphere θ φ) hf hε]
    rw [hchain] at h1
    exact h1
  have hBlim : Filter.Tendsto
      (fun ε : ℝ => 8 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
          c2Sgrad f (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) *
        (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 * P * (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r))) :=
    ((hlim.const_mul 8).mul_const (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r))
  have hkey : c2Pair ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
      (fun _ => (1 : ℝ))) g ≤ 8 * P * (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r) := by
    refine le_of_tendsto_of_tendsto hlim2 hBlim ?_
    exact eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall (fun ε hε => hcross8ε ε hε))
  rw [hh]
  have h2 : c2Pair ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
      (fun _ => (1 : ℝ))) g / 2 ≤ 4 * P * (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r) := by
    have hd : c2Pair ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
        (fun _ => (1 : ℝ))) g / 2
        ≤ (8 * P * (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r)) / 2 :=
      div_le_div_of_nonneg_right hkey (by norm_num)
    have hre : (8 * P * (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r)) / 2
        = 4 * P * (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r) := by ring
    rw [hre] at hd
    exact hd
  exact h2

theorem c2_smooth_one (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (c2Smooth f ε) := by
  have hinner : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => f x / ε + 1 / 2) := by
    have h1 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => f x) := hf.of_le (by norm_num)
    exact (h1.div_const ε).add (contDiff_const)
  have houter : ContDiff ℝ 1 Real.smoothTransition :=
    by simpa using Real.smoothTransition.contDiff (n := 1)
  show ContDiff ℝ 1 (fun x : Fin 3 → ℝ => Real.smoothTransition (f x / ε + 1 / 2))
  exact houter.comp hinner

/- The single missing statement: the crossing estimate with constant 8 (the sharp constant is 4;
   any constant `C ≤ 8` suffices for `main`).  See answer.md for two proof routes and for the
   exact elementary lemma that closes the simplest route. -/

theorem c2_cross8 : ∀ (u : (Fin 3 → ℝ) → ℝ) (g : ℝ → ℝ), ContDiff ℝ 1 u → Measurable g →
    (∀ t, 0 ≤ g t) → (∃ M, ∀ t, g t ≤ M) →
    c2Pair (fun p => u (SphereLib.Slepian.toSphere p.1 p.2)) g ≤
      8 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        c2Sgrad u (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) *
      (∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r) := by
  intro u g hu hg hg0 hgM
  have h := c2_flow u g hu hg hg0 hgM
  have hA : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      c2Sgrad u (SphereLib.Slepian.toSphere θ φ) * Real.sin θ :=
    intervalIntegral.integral_nonneg Real.pi_pos.le (fun θ hθ =>
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun φ _ =>
        mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_mem_Icc hθ)))
  have hR : 0 ≤ ∫ r in (0 : ℝ)..Real.pi, g r * r * Real.sin r :=
    intervalIntegral.integral_nonneg Real.pi_pos.le (fun r hr =>
      mul_nonneg (mul_nonneg (hg0 r) hr.1) (Real.sin_nonneg_of_mem_Icc hr))
  nlinarith [mul_nonneg hA hR]

theorem c2_assemble : ∀ (f : (Fin 3 → ℝ) → ℝ) (B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → |fderiv ℝ f x v| ≤ B) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    Filter.Tendsto
      (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
          c2Sgrad f (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
    SphereLib.Slepian.crossingBound {p | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} P :=
  main_of c2_cross8 c2_limit

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
      (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
        |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
      (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
      let sg : (Fin 3 → ℝ) → ℝ := fun x =>
        Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)
      Filter.Tendsto
        (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
            sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
      SphereLib.Slepian.crossingBound {p | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} P
 := by
  intro f A B l P hf hl hAB htr sg hP
  exact c2_assemble f B l P hf hl (fun x hx v hv => (hAB x hx v v hv hv).1) htr hP


end SphereLib.Internal.Region.C2DomainCrossingBound
