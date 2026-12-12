import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.CapMoments.RotatedCapMomentInvariance
import SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
open Matrix

/-! leaf CAPSLIVER_whole of blueprint CAPSLIVER -/

namespace SphereLib.Internal.Region.CapSliverCrossingBound

theorem cs_so3 : ∀ (Θ φc : ℝ),
    (let s := Real.sin Θ
     let c := Real.cos Θ
     let U : Matrix (Fin 3) (Fin 3) ℝ := !![s * Real.cos φc, -Real.sin φc, -c * Real.cos φc;
                                            s * Real.sin φc,  Real.cos φc, -c * Real.sin φc;
                                            c,                0,           s]
     U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  intro Θ φc
  dsimp only []
  set U : Matrix (Fin 3) (Fin 3) ℝ := !![Real.sin Θ * Real.cos φc, -Real.sin φc,
                                           -Real.cos Θ * Real.cos φc;
                                         Real.sin Θ * Real.sin φc, Real.cos φc,
                                           -Real.cos Θ * Real.sin φc;
                                         Real.cos Θ, 0, Real.sin Θ] with hU
  have hΘ : Real.sin Θ ^ 2 + Real.cos Θ ^ 2 = 1 := Real.sin_sq_add_cos_sq Θ
  have hφ : Real.sin φc ^ 2 + Real.cos φc ^ 2 = 1 := Real.sin_sq_add_cos_sq φc
  have hΘφ : (Real.sin Θ ^ 2 + Real.cos Θ ^ 2) * (Real.sin φc ^ 2 + Real.cos φc ^ 2) = 1 := by
    rw [hΘ, hφ]
    ring
  have hΘcφ : (Real.sin Θ ^ 2 + Real.cos Θ ^ 2) * Real.cos φc ^ 2 = Real.cos φc ^ 2 := by
    rw [hΘ]
    ring
  have hΘsφ : (Real.sin Θ ^ 2 + Real.cos Θ ^ 2) * Real.sin φc ^ 2 = Real.sin φc ^ 2 := by
    rw [hΘ]
    ring
  have hΘsp : (Real.sin Θ ^ 2 + Real.cos Θ ^ 2) * (Real.sin φc * Real.cos φc) =
      Real.sin φc * Real.cos φc := by
    rw [hΘ]
    ring
  have h00 : (U * Uᵀ) 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := by
    rw [hU]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    linear_combination hΘcφ + hφ
  have h01 : (U * Uᵀ) 0 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 := by
    rw [hU]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    linear_combination hΘsp
  have h02 : (U * Uᵀ) 0 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 := by
    rw [hU]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    ring
  have h10 : (U * Uᵀ) 1 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 := by
    rw [hU]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    linear_combination hΘsp
  have h11 : (U * Uᵀ) 1 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 := by
    rw [hU]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    linear_combination hΘsφ + hφ
  have h12 : (U * Uᵀ) 1 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 := by
    rw [hU]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    ring
  have h20 : (U * Uᵀ) 2 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 0 := by
    rw [hU]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    ring
  have h21 : (U * Uᵀ) 2 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 1 := by
    rw [hU]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    ring
  have h22 : (U * Uᵀ) 2 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 := by
    rw [hU]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    linear_combination hΘ
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · refine Iff.mpr (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ) ?_
    refine Matrix.ext (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> assumption
  · rw [Matrix.det_fin_three, hU]
    simp [Matrix.of_apply]
    linear_combination hΘφ

theorem cs_refinv : ∀ (δ : ℝ) (y : Fin 3 → ℝ), 0 < δ → δ < Real.pi / 2 →
    (y ∈ SphereLib.Slepian.refCell δ 1 ↔
      (|y 1| < y 0 * Real.tan (δ / 2) ∧ 0 < y 0 ∧ 0 < y 2 ∧ y 2 < Real.sin δ)) := by
  intro δ y hδ0 hδ1
  have hhalf1 : -(Real.pi / 2) < δ / 2 := by linarith [Real.pi_pos]
  have hhalf2 : δ / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hδIoc : δ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨?_, le_of_lt hδ1⟩
    linarith [Real.pi_pos]
  have htan : Real.arctan (Real.tan (δ / 2)) = δ / 2 := Real.arctan_tan hhalf1 hhalf2
  have hneg : Real.arctan (-Real.tan (δ / 2)) = -(δ / 2) := by
    rw [Real.arctan_neg, htan]
  have harctan : ∀ z : ℝ, |Real.arctan z| < δ / 2 ↔ |z| < Real.tan (δ / 2) := by
    intro z
    rw [abs_lt, abs_lt]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have : Real.arctan (-Real.tan (δ / 2)) < Real.arctan z := by
          rw [hneg]
          exact h.1
        exact Real.arctan_lt_arctan_iff.mp this
      · have : Real.arctan z < Real.arctan (Real.tan (δ / 2)) := by
          rw [htan]
          exact h.2
        exact Real.arctan_lt_arctan_iff.mp this
    · intro h
      refine ⟨?_, ?_⟩
      · have : Real.arctan (-Real.tan (δ / 2)) < Real.arctan z := by
          exact Real.arctan_lt_arctan_iff.mpr h.1
        rw [hneg] at this
        exact this
      · have : Real.arctan z < Real.arctan (Real.tan (δ / 2)) := by
          exact Real.arctan_lt_arctan_iff.mpr h.2
        rw [htan] at this
        exact this
  have harcsin1 : 0 < Real.arcsin (y 2) ↔ 0 < y 2 := Real.arcsin_pos
  have harcsin2 : Real.arcsin (y 2) < δ ↔ y 2 < Real.sin δ :=
    Real.arcsin_lt_iff_lt_sin' (x := y 2) hδIoc
  simp only [SphereLib.Slepian.refCell, Set.mem_ofPred_eq, one_mul]
  constructor
  · intro h
    have h1 : |Real.arctan (y 1 / y 0)| < δ / 2 := h.1
    have h2 : 0 < y 0 := h.2.1
    have h3 : 0 < Real.arcsin (y 2) := h.2.2.1
    have h4 : Real.arcsin (y 2) < δ := h.2.2.2
    refine ⟨?_, h2, ?_, ?_⟩
    · rw [harctan] at h1
      rw [abs_div, abs_of_pos h2] at h1
      have : |y 1| < Real.tan (δ / 2) * y 0 := (div_lt_iff₀ h2).mp h1
      rw [mul_comm] at this
      exact this
    · exact harcsin1.mp h3
    · exact harcsin2.mp h4
  · intro h
    have h1 : |y 1| < y 0 * Real.tan (δ / 2) := h.1
    have h2 : 0 < y 0 := h.2.1
    have h3 : 0 < y 2 := h.2.2.1
    have h4 : y 2 < Real.sin δ := h.2.2.2
    refine ⟨?_, h2, ?_, ?_⟩
    · rw [harctan]
      have key : |y 1 / y 0| = |y 1| / y 0 := by
        rw [abs_div, abs_of_pos h2]
      rw [key]
      have h1' : |y 1| < Real.tan (δ / 2) * y 0 := by
        rw [mul_comm]
        exact h1
      exact (div_lt_iff₀ h2).mpr h1'
    · exact harcsin1.mpr h3
    · exact harcsin2.mpr h4

theorem cs_comps : ∀ (Θ φc θ φ : ℝ),
    (let s := Real.sin Θ
     let c := Real.cos Θ
     let U : Matrix (Fin 3) (Fin 3) ℝ := !![s * Real.cos φc, -Real.sin φc, -c * Real.cos φc;
                                            s * Real.sin φc,  Real.cos φc, -c * Real.sin φc;
                                            c,                0,           s]
     let y := Matrix.mulVec U.transpose (SphereLib.Slepian.toSphere θ φ)
     y 0 = s * Real.sin θ * Real.cos (φ - φc) + c * Real.cos θ ∧
       y 1 = Real.sin θ * Real.sin (φ - φc) ∧
       y 2 = s * Real.cos θ - c * Real.sin θ * Real.cos (φ - φc)) := by
  intro Θ φc θ φ
  dsimp only []
  have hcos : Real.cos φc * Real.cos φ + Real.sin φc * Real.sin φ = Real.cos (φ - φc) := by
    rw [Real.cos_sub]
    ring
  have hsin : Real.cos φc * Real.sin φ - Real.sin φc * Real.cos φ = Real.sin (φ - φc) := by
    rw [Real.sin_sub]
    ring
  have red : ∀ (i : Fin 3),
      Matrix.mulVec (Matrix.of ![![Real.sin Θ * Real.cos φc, -Real.sin φc,
                                     -Real.cos Θ * Real.cos φc],
                                 ![Real.sin Θ * Real.sin φc, Real.cos φc,
                                     -Real.cos Θ * Real.sin φc],
                                 ![Real.cos Θ, 0, Real.sin Θ]] : Matrix (Fin 3) (Fin 3) ℝ).transpose
          (SphereLib.Slepian.toSphere θ φ) i =
        Matrix.of ![![Real.sin Θ * Real.cos φc, -Real.sin φc,
                        -Real.cos Θ * Real.cos φc],
                    ![Real.sin Θ * Real.sin φc, Real.cos φc,
                        -Real.cos Θ * Real.sin φc],
                    ![Real.cos Θ, 0, Real.sin Θ]] 0 i * (Real.sin θ * Real.cos φ) +
          Matrix.of ![![Real.sin Θ * Real.cos φc, -Real.sin φc,
                          -Real.cos Θ * Real.cos φc],
                      ![Real.sin Θ * Real.sin φc, Real.cos φc,
                          -Real.cos Θ * Real.sin φc],
                      ![Real.cos Θ, 0, Real.sin Θ]] 1 i * (Real.sin θ * Real.sin φ) +
          Matrix.of ![![Real.sin Θ * Real.cos φc, -Real.sin φc,
                          -Real.cos Θ * Real.cos φc],
                      ![Real.sin Θ * Real.sin φc, Real.cos φc,
                          -Real.cos Θ * Real.sin φc],
                      ![Real.cos Θ, 0, Real.sin Θ]] 2 i * Real.cos θ := by
    intro i
    simp [Matrix.mulVec_apply, Matrix.transpose_apply, Matrix.row_apply,
      dotProduct, SphereLib.Slepian.toSphere, Fin.sum_univ_three]
  have hc1 : Real.sin Θ * Real.sin θ * (Real.cos φc * Real.cos φ + Real.sin φc * Real.sin φ) =
      Real.sin Θ * Real.sin θ * Real.cos (φ - φc) := by rw [hcos]
  have hs1 : Real.sin θ * (Real.cos φc * Real.sin φ - Real.sin φc * Real.cos φ) =
      Real.sin θ * Real.sin (φ - φc) := by rw [hsin]
  have hc2 : Real.cos Θ * Real.sin θ * (Real.cos φc * Real.cos φ + Real.sin φc * Real.sin φ) =
      Real.cos Θ * Real.sin θ * Real.cos (φ - φc) := by rw [hcos]
  refine ⟨?_, ?_, ?_⟩
  · rw [red]
    simp [Matrix.of_apply]
    linear_combination hc1
  · rw [red]
    simp [Matrix.of_apply]
    linear_combination hs1
  · rw [red]
    simp [Matrix.of_apply]
    linear_combination -hc2

theorem cs_mvt {f f' : ℝ → ℝ} {x M : ℝ}
    (hd : ∀ z, HasDerivAt f (f' z) z)
    (hb : ∀ z ∈ Set.uIcc 0 x, |f' z| ≤ M) : |f x - f 0| ≤ M * |x| := by
  have h := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z).differentiableAt) (fun z hz => by
      rw [(hd z).deriv, Real.norm_eq_abs]; exact hb z hz)
    (Set.left_mem_uIcc (a := (0 : ℝ)) (b := x)) Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

theorem cs_abs_uIcc {z x : ℝ} (hz : z ∈ Set.uIcc 0 x) : |z| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [Set.uIcc_of_le h] at hz
    rw [abs_of_nonneg hz.1, abs_of_nonneg h]; exact hz.2
  · rw [Set.uIcc_of_ge h] at hz
    rw [abs_of_nonpos hz.2, abs_of_nonpos h]; linarith [hz.1]

theorem cs_sin_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  simpa using Real.abs_sin_sub_sin_le x 0

theorem cs_cos_err (x : ℝ) : |1 - Real.cos x| ≤ |x| ^ 2 / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
  have hh : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (x / 2)]
    ring
  rw [hh, ← sq_abs (Real.sin (x / 2))]
  have h := cs_sin_abs (x / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg (Real.sin (x/2))) (by positivity : 0 ≤ |x|/2))]

theorem cs_scaled (s x : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    |s * Real.sin x - Real.sin (s*x)| ≤ s * (1-s) * |x|^2 ∧
    |s^2 * (1-Real.cos x) - (1-Real.cos (s*x))| ≤ 2*s*(1-s)* |x|^2 := by
  have hd (z : ℝ) : HasDerivAt (fun v => s*v) s z := by
    simpa using (hasDerivAt_id z).const_mul s
  constructor
  · have hh := cs_mvt (x := x) (M := s*(1-s)* |x|)
      (f := fun z => s * Real.sin z - Real.sin (s*z))
      (f' := fun z => s * (Real.cos z - Real.cos (s*z))) (fun z => by
        convert ((Real.hasDerivAt_sin z).const_mul s).sub ((Real.hasDerivAt_sin (s*z)).comp z (hd z)) using 1
        all_goals first | rfl | ring) (fun (z : ℝ) hz => by
        rw [abs_mul, abs_of_nonneg hs, mul_assoc s]
        apply mul_le_mul_of_nonneg_left _ hs
        calc
          |Real.cos z - Real.cos (s*z)| ≤ |z-s*z| := Real.abs_cos_sub_cos_le _ _
          _ = (1-s)* |z| := by rw [show z-s*z=(1-s)*z by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-s)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (cs_abs_uIcc hz) (by linarith))
    simpa [pow_two, mul_assoc] using hh
  · have hh := cs_mvt (x := x) (M := 2*s*(1-s)* |x|)
      (f := fun z => s^2 * (1-Real.cos z) - (1-Real.cos (s*z)))
      (f' := fun z => s*(s*Real.sin z - Real.sin (s*z))) (fun z => by
        convert (((Real.hasDerivAt_cos z).const_sub 1).const_mul (s^2)).sub
          (((Real.hasDerivAt_cos (s*z)).comp z (hd z)).const_sub 1) using 1
        all_goals first | rfl | ring) (fun (z : ℝ) hz => by
        have h1 := Real.abs_sin_sub_sin_le z (s*z)
        rw [show z-s*z=(1-s)*z by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-s)] at h1
        have h2 : |(s-1)*Real.sin z| ≤ (1-s)* |z| := by
          rw [abs_mul, abs_of_nonpos (by linarith : s-1 ≤ 0), neg_sub]
          exact mul_le_mul_of_nonneg_left (cs_sin_abs z) (by linarith)
        rw [abs_mul, abs_of_nonneg hs, show 2*s*(1-s)* |x| = s*((1-s)* |x|+(1-s)* |x|) by ring]
        apply mul_le_mul_of_nonneg_left _ hs
        rw [show s*Real.sin z - Real.sin (s*z) = (s-1)*Real.sin z + (Real.sin z - Real.sin (s*z)) by ring]
        exact (abs_add_le _ _).trans (add_le_add (h2.trans (mul_le_mul_of_nonneg_left (cs_abs_uIcc hz) (by linarith)))
          (h1.trans (mul_le_mul_of_nonneg_left (cs_abs_uIcc hz) (by linarith)))))
    simpa [pow_two, mul_assoc] using hh

theorem cs_sin_gap {a b : ℝ} (ha : -1/4 ≤ a) (hb : b ≤ 1/4) (hab : a ≤ b) :
    (b-a)/2 ≤ Real.sin b - Real.sin a := by
  rw [div_eq_mul_inv, mul_comm]
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn ?_ a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab) hab
  intro z hz
  rw [Real.deriv_sin]
  have hz' : z ∈ Set.Icc a b := interior_subset hz
  have hh := Real.abs_cos_sub_cos_le z 0
  rw [Real.cos_zero, sub_zero] at hh
  have : |z| ≤ 1/4 := abs_le.mpr ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have := (abs_le.mp (hh.trans this)).1
  norm_num at *
  linarith

theorem sanity : True := True.intro

theorem cs_abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem cs_sin_sign (x : ℝ) (hx : |x| ≤ 1/4) : |Real.sin x| = Real.sin |x| := by
  have hpos : 0 ≤ Real.sin |x| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three])
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hpos ⊢
    exact abs_of_nonneg hpos
  · rw [abs_of_nonpos h, Real.sin_neg] at hpos ⊢
    exact abs_of_nonpos (by linarith)

theorem cs_local (Θ d x t : ℝ) (hd : 0 < d) (hd1 : d < 1/64)
    (hsd : 64*d < Real.sin Θ) (ht : |t| ≤ d) (hx : |x| ≤ d/(2*Real.sin Θ)) :
    let s := Real.sin Θ
    let c := Real.cos Θ
    let r := Real.sin (Θ-t)
    let u := s*x
    let E := |c|/s*d^2
    |(Real.cos t - s*r*(1-Real.cos x)) - Real.cos t * Real.cos u| ≤ E ∧
    |r*Real.sin x - Real.cos t*Real.sin u| ≤ E ∧
    |(Real.sin t + c*r*(1-Real.cos x)) - Real.sin t| ≤ E := by
  dsimp only
  set s := Real.sin Θ
  set c := Real.cos Θ
  set r := Real.sin (Θ-t)
  set u := s*x
  set K := |c|/s
  have hs : 0 < s := by linarith
  have hs1 : s ≤ 1 := Real.sin_le_one Θ
  have hK : 0 ≤ K := by positivity
  have hKs : K*s = |c| := by dsimp [K]; field_simp
  have hx' : |x| ≤ 1/128 := by
    have hh := (le_div_iff₀ (show 0 < 2*s by positivity)).mp hx
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<128)).mpr
    change 64*d < s at hsd
    nlinarith [mul_le_mul_of_nonneg_right hsd.le (abs_nonneg x)]
  have hu : |u| ≤ d/2 := by
    rw [show |u| = s* |x| by simp [u, abs_mul, abs_of_pos hs]]
    have hh := (le_div_iff₀ (show 0 < 2*s by positivity)).mp hx
    linarith
  have hu2 : |u|^2 ≤ d^2/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (abs_nonneg u) (by positivity : 0 ≤ d/2))]
  have hr : |r| ≤ 2*s := by
    have hh : |r-s| ≤ |t| := by
      simpa [r, s] using Real.abs_sin_sub_sin_le (Θ-t) Θ
    calc |r| = |(r-s)+s| := by ring_nf
         _ ≤ |r-s|+|s| := abs_add_le _ _
         _ ≤ 2*s := by rw [abs_of_pos hs]; linarith
  have hcs : 1-s ≤ |c| := by
    have h1 : s^2+c^2=1 := Real.sin_sq_add_cos_sq Θ
    have h2 : |c|^2=c^2 := sq_abs c
    have h3 : |c| ≤ 1 := Real.abs_cos_le_one Θ
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1), mul_nonneg (abs_nonneg c) (sub_nonneg.mpr h3)]
  have hcst : s*(1-s)* |x|^2 ≤ K* |u|^2 := by
    rw [show |u| = s* |x| by simp [u, abs_mul, abs_of_pos hs]]
    calc _ ≤ s* |c| * |x|^2 := by gcongr
         _ = _ := by rw [← hKs]; ring
  have hS : |s*Real.sin x-Real.sin u| ≤ K*(d^2/4) :=
    (cs_scaled s x hs.le hs1).1.trans (hcst.trans (mul_le_mul_of_nonneg_left hu2 hK))
  have hC : |s^2*(1-Real.cos x)-(1-Real.cos u)| ≤ K*(d^2/2) := by
    calc _ ≤ 2*s*(1-s)* |x|^2 := (cs_scaled s x hs.le hs1).2
         _ ≤ 2*(K* |u|^2) := by linarith
         _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hu2 hK]
  have hR : r - s*Real.cos t = -c*Real.sin t := by simp [r, s, c, Real.sin_sub]
  have hR' : |r - s*Real.cos t| ≤ |c| *d := by
    rw [hR, neg_mul, abs_neg]
    exact cs_abs_mul_le le_rfl ((cs_sin_abs t).trans ht)
  have hsinx : |Real.sin x| ≤ |x| := cs_sin_abs x
  have hcosx : |1-Real.cos x| ≤ |x| := by
    exact (cs_cos_err x).trans (by nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx')])
  have hcsdx : |c| *d* |x| ≤ K*d^2/2 := by
    rw [← hKs, show K*s*d* |x| = K*d*(s* |x|) by ring]
    have : s* |x| ≤ d/2 := by simpa [u, abs_mul, abs_of_pos hs] using hu
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hK hd.le)]
  have hn : |c| *(2*s)*(|x|^2/2) ≤ K*d^2/4 := by
    rw [← hKs]
    have : (s* |x|)^2 ≤ d^2/4 := by simpa [u, abs_mul, abs_of_pos hs] using hu2
    nlinarith [mul_le_mul_of_nonneg_left this hK]
  refine ⟨?_, ?_, ?_⟩
  · rw [show Real.cos t-s*r*(1-Real.cos x)-Real.cos t*Real.cos u =
        -(s*(r-s*Real.cos t)*(1-Real.cos x) + Real.cos t*(s^2*(1-Real.cos x)-(1-Real.cos u))) by ring, abs_neg]
    have h0 := cs_abs_mul_le (cs_abs_mul_le (show |s| ≤ 1 by rwa [abs_of_pos hs]) hR') hcosx
    have h1 := cs_abs_mul_le (Real.abs_cos_le_one t) hC
    simp only [one_mul] at h0 h1
    exact (abs_add_le _ _).trans (by linarith)
  · rw [show r*Real.sin x-Real.cos t*Real.sin u =
        (r-s*Real.cos t)*Real.sin x+Real.cos t*(s*Real.sin x-Real.sin u) by ring]
    have h0 := cs_abs_mul_le hR' hsinx
    have h1 := cs_abs_mul_le (Real.abs_cos_le_one t) hS
    simp only [one_mul] at h1
    exact (abs_add_le _ _).trans (by linarith [mul_nonneg hK (sq_nonneg d)])
  · rw [add_sub_cancel_left]
    exact (cs_abs_mul_le (cs_abs_mul_le le_rfl hr) (cs_cos_err x)).trans (hn.trans (by nlinarith [mul_nonneg hK (sq_nonneg d)]))

theorem cs_ref (d σ : ℝ) (y : Fin 3 → ℝ) (hd : 0 < d) (hp : d < Real.pi/2)
    (hσ : σ = 1 ∨ σ = -1) :
    y ∈ SphereLib.Slepian.refCell d σ ↔
      |y 1| < y 0 * Real.tan (d/2) ∧ 0 < y 0 ∧ 0 < σ*y 2 ∧ σ*y 2 < Real.sin d := by
  rcases hσ with rfl | rfl
  · simpa using cs_refinv d y hd hp
  · let z : Fin 3 → ℝ := ![y 0, y 1, -y 2]
    simpa [SphereLib.Slepian.refCell, z, Real.arcsin_neg] using cs_refinv d z hd hp

theorem cs_inner (d t u K σ : ℝ) (y : Fin 3 → ℝ)
    (hd : 0 < d) (hd1 : d < 1/64) (hK : 0 ≤ K) (hKd : K*d < 1/64)
    (hσ : σ = 1 ∨ σ = -1) (ht : |t| ≤ d)
    (ht0 : 5*K*d^2 < σ*t) (ht1 : σ*t < d-5*K*d^2)
    (hu : |u| < d/2-5*K*d^2)
    (h0 : |y 0 - Real.cos t * Real.cos u| ≤ K*d^2)
    (h1 : |y 1 - Real.cos t * Real.sin u| ≤ K*d^2)
    (h2 : |y 2 - Real.sin t| ≤ K*d^2) : y ∈ SphereLib.Slepian.refCell d σ := by
  let E := K*d^2
  have hE : 0 ≤ E := by positivity
  have hEd : E < d/64 := by dsimp [E]; nlinarith [mul_lt_mul_of_pos_right hKd hd]
  have htc : 3/4 ≤ Real.cos t := by
    have hh := Real.abs_cos_sub_cos_le t 0
    simp only [Real.cos_zero, sub_zero] at hh
    linarith [(abs_le.mp (hh.trans ht)).1]
  have huc : 3/4 ≤ Real.cos u := by
    have hh := Real.abs_cos_sub_cos_le u 0
    simp only [Real.cos_zero, sub_zero] at hh
    linarith [(abs_le.mp hh).1]
  have hpos : 0 < y 0 := by
    have hprod := mul_le_mul htc huc (by norm_num) (by linarith : 0 ≤ Real.cos t)
    linarith [(abs_le.mp h0).1]
  have hσs : σ * Real.sin t = Real.sin (σ*t) := by
    rcases hσ with rfl | rfl <;> simp [Real.sin_neg]
  have h2' : |σ*y 2 - Real.sin (σ*t)| ≤ E := by
    rw [← hσs, ← mul_sub, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
    exact h2
  have hbot := cs_sin_gap (a := 0) (b := σ*t) (by norm_num) (by linarith) (by linarith)
  have htop := cs_sin_gap (a := σ*t) (b := d) (by linarith) (by linarith) (by linarith)
  simp only [Real.sin_zero, sub_zero] at hbot
  apply (cs_ref d σ y hd (by linarith [Real.pi_gt_three]) hσ).2
  refine ⟨?_, hpos, by linarith [(abs_le.mp h2').1], by linarith [(abs_le.mp h2').2]⟩
  let w := d/2
  have hcw : 0 < Real.cos w := Real.cos_pos_of_mem_Ioo ⟨by dsimp [w]; linarith [Real.pi_gt_three], by dsimp [w]; linarith [Real.pi_gt_three]⟩
  have hsw : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [w]; positivity) (by dsimp [w]; linarith [Real.pi_gt_three])
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, lt_div_iff₀ hcw]
  have hgap : 5*E/2 < Real.sin (w-|u|) := by
    have hh := cs_sin_gap (a := 0) (b := w-|u|) (by norm_num)
      (by dsimp [w]; linarith [abs_nonneg u]) (by dsimp [w]; linarith)
    simp at hh
    dsimp [E, w] at *
    linarith
  have hgap' : (3/4)*(5*E/2) < Real.cos t * Real.sin (w-|u|) := by
    exact (mul_lt_mul_of_pos_left hgap (by norm_num : (0:ℝ)<3/4)).trans_le
      (mul_le_mul_of_nonneg_right htc (by linarith))
  have hY1 : |y 1| ≤ Real.cos t * Real.sin |u| + E := by
    calc |y 1| = |(y 1 - Real.cos t * Real.sin u) + Real.cos t * Real.sin u| := by ring_nf
         _ ≤ _ := (abs_add_le _ _).trans (by
           rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.cos t), cs_sin_sign u (by linarith)]
           linarith)
  have hY0 : Real.cos t * Real.cos |u| - E ≤ y 0 := by
    rw [Real.cos_abs]; linarith [(abs_le.mp h0).1]
  have hupper := mul_le_mul_of_nonneg_right hY1 hcw.le
  have hlower := mul_le_mul_of_nonneg_right hY0 hsw
  have he0 := mul_le_mul_of_nonneg_left (Real.cos_le_one w) hE
  have he1 : E * Real.sin w ≤ E/2 := by
    have hw : Real.sin w ≤ 1/2 := by dsimp [w]; linarith [cs_sin_abs (d/2), le_abs_self (Real.sin (d/2)), abs_of_pos (show 0 < d/2 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hw hE]
  rw [Real.sin_sub] at hgap'
  nlinarith only [hgap', hupper, hlower, he0, he1, hE]

theorem cs_reduce_az (x : ℝ) : ∃ k : ℤ,
    |x-2*Real.pi*k| ≤ Real.pi ∧
    Real.cos (x-2*Real.pi*k) = Real.cos x ∧
    Real.sin (x-2*Real.pi*k) = Real.sin x := by
  let h := Real.two_pi_pos
  let k := toIocDiv h (-Real.pi) x
  refine ⟨k, ?_, ?_, ?_⟩
  · have hm := toIocMod_mem_Ioc h (-Real.pi) x
    have he := toIocMod_sub_self_eq_mul h (-Real.pi) x
    change toIocMod h (-Real.pi) x - x = _ at he
    have he' : toIocMod h (-Real.pi) x = x-2*Real.pi*k := by dsimp [k]; push_cast at he; linarith
    rw [← he']
    exact abs_le.mpr ⟨hm.1.le, by linarith [hm.2]⟩
  · convert Real.cos_sub_int_mul_two_pi x k using 2 <;> (first | exact Or.inl True.intro | ring)
  · convert Real.sin_sub_int_mul_two_pi x k using 2 <;> (first | exact Or.inl True.intro | ring)

theorem cs_cos_sector {x w : ℝ} (hx : |x| ≤ Real.pi) (hw : 0 ≤ w) (hw' : w ≤ Real.pi) :
    Real.cos w < Real.cos x ↔ |x| < w := by
  rw [← Real.cos_abs x]
  exact (Real.strictAntiOn_cos).lt_iff_gt ⟨hw, hw'⟩ ⟨abs_nonneg _, hx⟩

theorem cs_wrapped {x w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ Real.pi) :
    (∃ k : ℤ, |x-2*Real.pi*k| < w) ↔ Real.cos w < Real.cos x := by
  constructor
  · rintro ⟨k, hk⟩
    have he : Real.cos (x-2*Real.pi*k) = Real.cos x := by
      convert Real.cos_sub_int_mul_two_pi x k using 2 <;> (first | exact Or.inl True.intro | ring)
    rw [← he]
    exact (cs_cos_sector (hk.le.trans hw') hw hw').2 hk
  · intro H
    obtain ⟨k, hk, hc, _⟩ := cs_reduce_az x
    exact ⟨k, (cs_cos_sector hk hw hw').1 (hc ▸ H)⟩

noncomputable def cs_az (w φ : ℝ) : Set ℝ := {x | Real.cos w < Real.cos (x-φ)}

theorem cs_az_meas (w φ : ℝ) : MeasurableSet (cs_az w φ) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem cs_az_integral (w φ : ℝ) (hw : 0 ≤ w) (hw' : w ≤ Real.pi) :
    (∫ x in (0:ℝ)..(2*Real.pi), (cs_az w φ).indicator (fun _ => (1:ℝ)) x) = 2*w := by
  let f := (cs_az w φ).indicator (fun _ => (1:ℝ))
  have hp : Function.Periodic f (2*Real.pi) := by
    intro x
    have hx : x + 2*Real.pi ∈ cs_az w φ ↔ x ∈ cs_az w φ := by
      change Real.cos w < Real.cos (x+2*Real.pi-φ) ↔ Real.cos w < Real.cos (x-φ)
      rw [show x+2*Real.pi-φ=x-φ+2*Real.pi by ring, Real.cos_add_two_pi]
    by_cases hh : x ∈ cs_az w φ <;> simp [f, hh, hx]
  change (∫ x in (0:ℝ)..(2*Real.pi), f x) = _
  have he := hp.intervalIntegral_add_eq (φ-Real.pi) 0
  rw [zero_add] at he
  rw [← he, show φ-Real.pi+2*Real.pi=φ+Real.pi by ring]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hint : Set.Ioc (φ-Real.pi) (φ+Real.pi) ∩ cs_az w φ = Set.Ioo (φ-w) (φ+w) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨h, hx⟩
      have hh := (cs_cos_sector (x := x-φ) (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) hw hw').1 hx
      exact ⟨by linarith [(abs_lt.mp hh).1], by linarith [(abs_lt.mp hh).2]⟩
    · intro h
      have hh : |x-φ| < w := abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, (cs_cos_sector (hh.le.trans hw') hw hw').2 hh⟩
  change (∫ x in _, (cs_az w φ).indicator (fun _ => (1:ℝ)) x) = _
  rw [MeasureTheory.setIntegral_indicator (cs_az_meas w φ), hint]
  rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul, mul_one] <;> (first | exact Or.inl True.intro | ring)

theorem cs_product (S : Set ℝ) (hS : MeasurableSet S) (w φ : ℝ)
    (hw : 0 ≤ w) (hw' : w ≤ Real.pi) :
    SphereLib.Slepian.regionArea (S ×ˢ cs_az w φ) =
      (2*w) * (∫ θ in S ∩ Set.Ioc 0 Real.pi, Real.sin θ) := by
  unfold SphereLib.Slepian.regionArea
  have hh (θ : ℝ) :
      (∫ x in (0:ℝ)..(2*Real.pi), (S ×ˢ cs_az w φ).indicator (fun _ => (1:ℝ)) (θ,x)*Real.sin θ) =
      (2*w) * S.indicator Real.sin θ := by
    by_cases h : θ ∈ S
    · simp only [Set.indicator_of_mem h]
      have hp (x : ℝ) : (S ×ˢ cs_az w φ).indicator (fun _ => (1:ℝ)) (θ,x) =
          (cs_az w φ).indicator (fun _ => (1:ℝ)) x := by
        by_cases hx : x ∈ cs_az w φ <;> simp [Set.indicator_apply, h, hx]
      simp_rw [hp]
      rw [intervalIntegral.integral_mul_const, cs_az_integral w φ hw hw']
    · simp [Set.indicator_apply, h]
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.setIntegral_indicator hS, Set.inter_comm (Set.Ioc 0 Real.pi) S]

theorem cs_box_area (a b w φ : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hw : 0 ≤ w) (hw' : w ≤ Real.pi) :
    SphereLib.Slepian.regionArea (Set.Ioo a b ×ˢ cs_az w φ) = 2*w*(Real.cos a-Real.cos b) := by
  rw [cs_product _ measurableSet_Ioo w φ hw hw', Set.inter_eq_left.mpr (by
    intro x hx; exact ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩),
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab, integral_sin]

theorem cs_box_area_oc (a b w φ : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hw : 0 ≤ w) (hw' : w ≤ Real.pi) :
    SphereLib.Slepian.regionArea (Set.Ioc a b ×ˢ cs_az w φ) = 2*w*(Real.cos a-Real.cos b) := by
  rw [cs_product _ measurableSet_Ioc w φ hw hw', Set.inter_eq_left.mpr (by
    intro x hx; exact ⟨ha.trans_lt hx.1, hx.2.trans hb⟩),
    ← intervalIntegral.integral_of_le hab, integral_sin]

noncomputable def cs_mu := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAng

theorem cs_area_measure (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    SphereLib.Slepian.regionArea A = cs_mu.real A := by
  have : MeasureTheory.IsFiniteMeasure SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox :=
    SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_eq ▸ SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_finite
  have hI : MeasureTheory.Integrable (fun p : ℝ × ℝ => A.indicator (fun _ => (1:ℝ)) p * Real.sin p.1)
      SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox := by
    refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
    · exact ((measurable_const.indicator hA).mul (Real.continuous_sin.measurable.comp measurable_fst)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun p => by
        by_cases hp : p ∈ A <;> simp [Set.indicator_apply, hp, Real.norm_eq_abs, Real.abs_sin_le_one])
  have hh := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_int (A.indicator (fun _ => (1:ℝ)))
  rw [SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_eq] at hh
  change (∫ p, A.indicator (fun _ => (1:ℝ)) p ∂cs_mu) = _ at hh
  rw [show (fun _ : ℝ × ℝ => (1:ℝ)) = 1 from rfl, MeasureTheory.integral_indicator_one hA] at hh
  rw [hh]
  change _ = ∫ p, A.indicator (fun _ => (1:ℝ)) p * Real.sin p.1 ∂SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.sBox
  rw [SphereLib.Internal.CapMoments.SeparatedRegionMomentCoupling.s_box_eval _ hI]
  rfl

theorem cs_area_sliver (A R B : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hR : MeasurableSet R) (hB : MeasurableSet B)
    (h : B ⊆ A ∩ R) :
    SphereLib.Slepian.regionArea (symmDiff A R) ≤
      SphereLib.Slepian.regionArea A + SphereLib.Slepian.regionArea R - 2*SphereLib.Slepian.regionArea B := by
  letI : MeasureTheory.IsFiniteMeasure cs_mu := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_finite
  rw [cs_area_measure _ (hA.symmDiff hR), cs_area_measure _ hA, cs_area_measure _ hR, cs_area_measure _ hB]
  have hh := MeasureTheory.measureReal_mono h (μ := cs_mu)
  have ha := MeasureTheory.measureReal_sdiff_add_inter (μ := cs_mu) (s := A) hR
  have hr := MeasureTheory.measureReal_sdiff_add_inter (μ := cs_mu) (s := R) hA
  rw [Set.inter_comm R A] at hr
  calc
    cs_mu.real (symmDiff A R) ≤ cs_mu.real (A \ R) + cs_mu.real (R \ A) :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem cs_ref_meas (d σ : ℝ) (hd : 0 < d) (hp : d < Real.pi/2)
    (hσ : σ = 1 ∨ σ = -1) : MeasurableSet (SphereLib.Slepian.refCell d σ) := by
  have he : SphereLib.Slepian.refCell d σ = {y | |y 1| < y 0 * Real.tan (d/2) ∧
      0 < y 0 ∧ 0 < σ*y 2 ∧ σ*y 2 < Real.sin d} := Set.ext fun y => cs_ref d σ y hd hp hσ
  rw [he]
  change MeasurableSet (({y : Fin 3 → ℝ | |y 1| < y 0 * Real.tan (d/2)}) ∩
    ({y | 0 < y 0} ∩ ({y | 0 < σ*y 2} ∩ {y | σ*y 2 < Real.sin d})))
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt measurable_const (by fun_prop)).inter
      ((measurableSet_lt measurable_const (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) measurable_const)))

theorem cs_rot_meas (d σ : ℝ) (hd : 0 < d) (hp : d < Real.pi/2)
    (hσ : σ = 1 ∨ σ = -1) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    MeasurableSet (SphereLib.Slepian.rotCell d σ U) := by
  have hc := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere
  have hf : Continuous (fun p : ℝ × ℝ => U.transpose.mulVec (SphereLib.Slepian.toSphere p.1 p.2)) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec_apply, dotProduct]
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul ((continuous_apply j).comp hc))
  exact hf.measurable (cs_ref_meas d σ hd hp hσ)

theorem cs_longitude (w p : ℝ) (hw : 0 < w) (hw' : w < Real.pi/2) :
    (|Real.sin p| < Real.cos p * Real.tan w ∧ 0 < Real.cos p) ↔ Real.cos w < Real.cos p := by
  obtain ⟨k, hx, hc, hs⟩ := cs_reduce_az p
  rw [← hc, ← hs]
  set x := p - 2 * Real.pi * k
  have hwc : 0 < Real.cos w := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hw'⟩
  have hpos : 0 < Real.cos x ↔ |x| < Real.pi/2 := by
    simpa only [Real.cos_pi_div_two] using
      cs_cos_sector hx (by linarith [Real.pi_pos] : 0 ≤ Real.pi/2) (by linarith [Real.pi_pos])
  rw [cs_cos_sector hx hw.le (by linarith [Real.pi_pos]), Real.tan_eq_sin_div_cos, ← mul_div_assoc,
    lt_div_iff₀ hwc, hpos]
  have habs : |x| < Real.pi/2 → |Real.sin x| = Real.sin |x| := by
    intro hh
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos] : |x| ≤ Real.pi)
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at hn ⊢
      exact abs_of_nonneg hn
    · rw [abs_of_nonpos hx, Real.sin_neg] at hn ⊢
      exact abs_of_nonpos (by linarith)
  have htest (hh : |x| < Real.pi/2) :
      |Real.sin x| * Real.cos w < Real.cos x * Real.sin w ↔ |x| < w := by
    rw [habs hh, ← Real.cos_abs x, ← sub_pos, mul_comm (Real.cos |x|) (Real.sin w),
      mul_comm (Real.sin |x|) (Real.cos w), ← Real.sin_sub]
    constructor
    · intro h
      by_contra! hb
      have hh' : 0 ≤ |x|-w := by linarith
      have hn := Real.sin_nonneg_of_nonneg_of_le_pi hh' (by linarith [Real.pi_pos])
      rw [show w-|x| = -(|x|-w) by ring, Real.sin_neg] at h
      linarith
    · intro h
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_nonneg x, Real.pi_pos])
  exact ⟨fun h => (htest h.2).mp h.1, fun h => ⟨(htest (h.trans hw')).mpr h, h.trans hw'⟩⟩

theorem cs_ref_area (d σ : ℝ) (hd : 0 < d) (hp : d < Real.pi/2)
    (hσ : σ = 1 ∨ σ = -1) (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    SphereLib.Slepian.regionArea (SphereLib.Slepian.rotCell d σ U) = d * Real.sin d := by
  have hm := Matrix.mem_specialOrthogonalGroup_iff.mp hU
  have hUt : U.transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨
      (Matrix.mem_orthogonalGroup_iff _ _).mpr (by
        rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hm.1),
      by rw [Matrix.det_transpose]; exact hm.2⟩
  let G := (SphereLib.Slepian.refCell d σ).indicator (fun _ => (1:ℝ))
  have hg : Measurable G := measurable_const.indicator (cs_ref_meas d σ hd hp hσ)
  have hgb : ∃ B, ∀ x, |G x| ≤ B := ⟨1, fun x => by
    by_cases hx : x ∈ SphereLib.Slepian.refCell d σ <;> simp [G, hx]⟩
  have H := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.main U.transpose G hUt hg hgb
  let S := if σ = 1 then Set.Ioo (Real.pi/2-d) (Real.pi/2)
      else Set.Ioo (Real.pi/2) (Real.pi/2+d)
  have hbox : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2*Real.pi),
      G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) =
      SphereLib.Slepian.regionArea (S ×ˢ cs_az (d/2) 0) := by
    unfold SphereLib.Slepian.regionArea
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    apply intervalIntegral.integral_congr
    intro φ _
    by_cases hθ0 : θ = 0
    · simp [hθ0]
    by_cases hθp : θ = Real.pi
    · simp [hθp]
    have hs := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm hθ0))
      (lt_of_le_of_ne hθ.2 hθp)
    have hl := cs_longitude (d/2) φ (by linarith) (by linarith [Real.pi_pos])
    have hsine : Real.sin (Real.pi/2-θ) = Real.cos θ := by simp [Real.sin_sub]
    have hinv : Real.arcsin (Real.cos θ) = Real.pi/2-θ := by
      rw [← hsine, Real.arcsin_sin (by linarith [hθ.2]) (by linarith [hθ.1])]
    have he : SphereLib.Slepian.toSphere θ φ ∈ SphereLib.Slepian.refCell d σ ↔
        (θ,φ) ∈ S ×ˢ cs_az (d/2) 0 := by
      have he' := cs_ref d σ (SphereLib.Slepian.toSphere θ φ) hd hp hσ
      simp [SphereLib.Slepian.toSphere, abs_mul, abs_of_pos hs,
        mul_assoc, mul_lt_mul_iff_right₀ hs, mul_pos_iff_of_pos_left hs] at he'
      change ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] ∈
        SphereLib.Slepian.refCell d σ ↔ _
      rw [he']
      have ht (z : ℝ) (hz : - (Real.pi/2) ≤ z) (hz' : z ≤ Real.pi/2) :
          (0 < Real.sin z ∧ Real.sin z < Real.sin d) ↔ (0 < z ∧ z < d) := by
        have hm := Real.strictMonoOn_sin
        have hzI : z ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := ⟨hz, hz'⟩
        have h0I : (0:ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by constructor <;> linarith [Real.pi_pos]
        have hdI : d ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [Real.pi_pos], hp.le⟩
        simpa using and_congr (hm.lt_iff_lt h0I hzI) (hm.lt_iff_lt hzI hdI)
      change _ ↔ θ ∈ S ∧ Real.cos (d/2) < Real.cos (φ-0)
      rcases hσ with rfl | rfl
      · have Ht := ht (Real.pi/2-θ) (by linarith [hθ.2]) (by linarith [hθ.1])
        rw [hsine] at Ht
        simp only [one_mul, sub_zero, S, if_pos rfl, Set.mem_Ioo]
        constructor
        · rintro ⟨h1,h2,h3,h4⟩
          have hh := Ht.mp ⟨h3,h4⟩
          exact ⟨⟨by linarith [hh.2],by linarith [hh.1]⟩, hl.mp ⟨h1,h2⟩⟩
        · rintro ⟨⟨ha,hb⟩,hc⟩
          exact ⟨(hl.mpr hc).1,(hl.mpr hc).2, (Ht.mpr ⟨by linarith,by linarith⟩).1,
            (Ht.mpr ⟨by linarith,by linarith⟩).2⟩
      · have Ht := ht (θ-Real.pi/2) (by linarith [hθ.1]) (by linarith [hθ.2])
        rw [show θ-Real.pi/2 = -(Real.pi/2-θ) by ring, Real.sin_neg, hsine] at Ht
        simp only [neg_one_mul, sub_zero, S, show ¬ (-1:ℝ) = 1 by norm_num, if_false, Set.mem_Ioo]
        constructor
        · rintro ⟨h1,h2,h3,h4⟩
          have hh := Ht.mp ⟨h3,h4⟩
          exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩, hl.mp ⟨h1,h2⟩⟩
        · rintro ⟨⟨ha,hb⟩,hc⟩
          exact ⟨(hl.mpr hc).1,(hl.mpr hc).2, (Ht.mpr ⟨by linarith,by linarith⟩).1,
            (Ht.mpr ⟨by linarith,by linarith⟩).2⟩
    by_cases hh : (θ,φ) ∈ S ×ˢ cs_az (d/2) 0
    · simp [G, hh, he.mpr hh]
    · have hn : SphereLib.Slepian.toSphere θ φ ∉ SphereLib.Slepian.refCell d σ :=
        fun h => hh (he.mp h)
      simp [G, hh, hn]
  calc
    SphereLib.Slepian.regionArea (SphereLib.Slepian.rotCell d σ U) = _ := H
    _ = _ := hbox
    _ = d * Real.sin d := by
      rcases hσ with rfl | rfl
      · simp only [S, if_pos rfl]
        rw [cs_box_area _ _ _ _ (by linarith) (by linarith) (by linarith [Real.pi_pos])
          (by linarith) (by linarith [Real.pi_pos]), Real.cos_sub]
        simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add,
          zero_sub, sub_zero, neg_sub, sub_neg_eq_add]
        ring
      · simp only [S, show ¬ (-1:ℝ) = 1 by norm_num, if_false]
        rw [cs_box_area _ _ _ _ (by linarith [Real.pi_pos]) (by linarith) (by linarith)
          (by linarith) (by linarith [Real.pi_pos]), Real.cos_add]
        simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add,
          zero_sub, sub_zero, neg_sub, sub_neg_eq_add]
        ring

noncomputable def cs_frame (Θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sin Θ * Real.cos φ, -Real.sin φ, -Real.cos Θ * Real.cos φ;
     Real.sin Θ * Real.sin φ, Real.cos φ, -Real.cos Θ * Real.sin φ;
     Real.cos Θ, 0, Real.sin Θ]

theorem cs_include (Θ d φ : ℝ) (hd : 0 < d) (hd1 : d < 1/64)
    (hsd : 64*d < Real.sin Θ) (hKd : |Real.cos Θ| / Real.sin Θ * d < 1/64)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (p : ℝ × ℝ)
    (ht : |Θ-p.1| ≤ d)
    (hb : 5*(|Real.cos Θ| / Real.sin Θ*d^2) < σ*(Θ-p.1))
    (he : σ*(Θ-p.1) < d-5*(|Real.cos Θ| / Real.sin Θ*d^2))
    (hw : p.2 ∈ cs_az ((d/2-5*(|Real.cos Θ| / Real.sin Θ*d^2))/Real.sin Θ) φ) :
    p ∈ SphereLib.Slepian.rotCell d σ (cs_frame Θ φ) := by
  let s := Real.sin Θ
  let c := Real.cos Θ
  let K := |c|/s
  let E := K*d^2
  let w := (d/2-5*E)/s
  let t := Θ-p.1
  have hs : 0 < s := by dsimp [s]; linarith
  have hE : 0 ≤ E := by dsimp [E, K]; positivity
  have hEd : E < d/64 := by
    have h := mul_lt_mul_of_pos_right hKd hd
    dsimp [E, K, c, s]; nlinarith
  have hw0 : 0 ≤ w := by dsimp [w]; exact div_nonneg (by linarith) hs.le
  have hw1 : w ≤ d/(2*s) := by rw [show d/(2*s) = (d/2)/s by ring]; exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hwπ : w ≤ Real.pi := by
    apply hw1.trans
    apply (div_le_iff₀ (show 0 < 2*s by positivity)).2
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three]) (show 0 ≤ 2*s by positivity)
    change 64*d < s at hsd
    nlinarith
  obtain ⟨k, hk⟩ := (cs_wrapped (x := p.2-φ) hw0 hwπ).2 hw
  let x := p.2-φ-2*Real.pi*k
  have hsin : Real.sin x = Real.sin (p.2-φ) := by
    dsimp [x]; convert Real.sin_sub_int_mul_two_pi (p.2-φ) k using 2 <;> ring
  have hcos : Real.cos x = Real.cos (p.2-φ) := by
    dsimp [x]; convert Real.cos_sub_int_mul_two_pi (p.2-φ) k using 2 <;> ring
  have hu : |s*x| < d/2-5*E := by
    rw [abs_mul, abs_of_pos hs, mul_comm]
    exact (lt_div_iff₀ hs).mp hk
  let y := (cs_frame Θ φ).transpose.mulVec (SphereLib.Slepian.toSphere p.1 p.2)
  have hy : y 0 = Real.cos t - s * Real.sin (Θ-t) * (1-Real.cos x) ∧
      y 1 = Real.sin (Θ-t) * Real.sin x ∧
      y 2 = Real.sin t + c * Real.sin (Θ-t) * (1-Real.cos x) := by
    have H := cs_comps Θ φ p.1 p.2
    change y 0 = _ ∧ y 1 = _ ∧ y 2 = _ at H
    have ht' : Θ-t = p.1 := by dsimp [t]; ring
    rw [ht', hsin, hcos, show Real.cos t = c*Real.cos p.1+s*Real.sin p.1 by simp [t,c,s,Real.cos_sub],
      show Real.sin t = s*Real.cos p.1-c*Real.sin p.1 by simp [t,c,s,Real.sin_sub]]
    rcases H with ⟨h0,h1,h2⟩
    rw [h0,h1,h2]
    exact ⟨by ring,rfl,by ring⟩
  have H := cs_local Θ d x t hd hd1 hsd ht (hk.le.trans hw1)
  change y ∈ SphereLib.Slepian.refCell d σ
  apply cs_inner d t (s*x) K σ y hd hd1 (by dsimp [K]; positivity) hKd hσ ht (by dsimp [K,c,s,t]; nlinarith only [hb])
    (by dsimp [K,c,s,t]; nlinarith only [he]) (by dsimp [E] at hu; nlinarith only [hu])
  · rw [hy.1]; exact H.1
  · rw [hy.2.1]; exact H.2.1
  · rw [hy.2.2]; exact H.2.2

theorem cs_budget (d s E : ℝ) (hd : 0 < d) (hs : 0 < s)
    (hE : 0 ≤ E) (hEd : E < d/64) :
    4*d*Real.sin d - 8*((d/2-5*E)/s)*s*(Real.sin (d-5*E)-Real.sin (5*E)) ≤ 80*E*d := by
  have h₁ := Real.abs_sin_sub_sin_le d (d-5*E)
  have h₂ : Real.sin (5*E) ≤ 5*E := by
    calc _ ≤ |Real.sin (5*E)| := le_abs_self _
      _ ≤ |5*E| := cs_sin_abs _
      _ = _ := abs_of_nonneg (by positivity)
  have ht : Real.sin d - (Real.sin (d-5*E)-Real.sin (5*E)) ≤ 10*E := by
    have h₁' := le_trans (le_abs_self _) h₁
    rw [show d-(d-5*E)=5*E by ring, abs_of_nonneg (by positivity : 0 ≤ 5*E)] at h₁'
    linarith
  have hsd : Real.sin d ≤ d := (le_abs_self _).trans (by simpa [abs_of_pos hd] using cs_sin_abs d)
  have hprod := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*d-40*E by linarith)
  have hprod' := mul_le_mul_of_nonneg_left hsd (show 0 ≤ 40*E by positivity)
  have heq : 8*((d/2-5*E)/s)*s = 4*d-40*E := by field_simp; ring
  rw [heq]
  nlinarith only [hprod, hprod', sq_nonneg E]

theorem main : ∀ (Θ δ φc : ℝ), 0 < Θ → Θ < Real.pi → 0 < δ →
  δ < min (min (min Θ (Real.pi - Θ)) (min (Real.sin Θ) (2 * Real.pi * Real.sin Θ))) (min (1 / (1 + |Real.cot Θ|)) 1) / 64 →
  let s := Real.sin Θ
  let c := Real.cos Θ
  let Ω : Set (ℝ × ℝ) := {p | c ≤ Real.cos p.1}
  let cell : Set (ℝ × ℝ) := {p | |p.1 - Θ| < δ ∧ ∃ k : ℤ, |p.2 - φc - 2 * Real.pi * k| < δ / (2 * s)}
  let U : Matrix (Fin 3) (Fin 3) ℝ := !![s * Real.cos φc, -Real.sin φc, -c * Real.cos φc;
                                         s * Real.sin φc,  Real.cos φc, -c * Real.sin φc;
                                         c,                0,           s]
  U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
  SphereLib.Slepian.regionArea (symmDiff (Ω ∩ cell) (SphereLib.Slepian.rotCell δ 1 U)) +
      SphereLib.Slepian.regionArea (symmDiff (Ωᶜ ∩ cell) (SphereLib.Slepian.rotCell δ (-1) U)) ≤
    80 * |Real.cot Θ| * δ ^ 3 := by
  intro Θ d φ hΘ hΘπ hd hsmall
  dsimp only
  let U := cs_frame Θ φ
  have hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := cs_so3 Θ φ
  refine ⟨hU, ?_⟩
  let s := Real.sin Θ
  let c := Real.cos Θ
  let K := |c|/s
  let E := K*d^2
  let w := d/(2*s)
  let v := (d/2-5*E)/s
  let a := 5*E
  let b := d-5*E
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hΘ hΘπ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hcot : |Real.cot Θ| = K := by rw [Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hs]
  have hsml := (lt_div_iff₀ (by norm_num : (0:ℝ)<64)).mp hsmall
  simp only [lt_min_iff] at hsml
  obtain ⟨⟨⟨hlo,hhi⟩,hsd,_⟩,hK',h1⟩ := hsml
  have hlo' : 0 ≤ Θ-d := by linarith
  have hhi' : Θ+d ≤ Real.pi := by linarith
  have hsd' : 64*d < s := by dsimp [s]; linarith
  have hd1 : d < 1/64 := by linarith
  have hdp : d < Real.pi/2 := by linarith [Real.pi_gt_three]
  have hKd : K*d < 1/64 := by
    rw [hcot] at hK'
    have h := (lt_div_iff₀ (by positivity : 0 < 1+K)).mp hK'
    nlinarith
  have hEd : E < d/64 := by
    dsimp [E]; nlinarith [mul_lt_mul_of_pos_right hKd hd]
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw' : w ≤ Real.pi := by
    dsimp [w]
    apply (div_le_iff₀ (by positivity : 0 < 2*s)).mpr
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three]) (show 0 ≤ 2*s by positivity)
    nlinarith
  have hv : 0 ≤ v := by dsimp [v]; exact div_nonneg (by linarith) hs.le
  have hvw : v ≤ w := by
    dsimp [v,w]; rw [show d/(2*s)=(d/2)/s by ring];
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hv' := hvw.trans hw'
  let Ω : Set (ℝ × ℝ) := {p | c ≤ Real.cos p.1}
  let C : Set (ℝ × ℝ) := {p | |p.1-Θ| < d ∧ ∃ k : ℤ, |p.2-φ-2*Real.pi*k| < w}
  let A₁ := Set.Ioc (Θ-d) Θ ×ˢ cs_az w φ
  let A₂ := Set.Ioo Θ (Θ+d) ×ˢ cs_az w φ
  let B₁ := Set.Ioo (Θ-b) (Θ-a) ×ˢ cs_az v φ
  let B₂ := Set.Ioo (Θ+a) (Θ+b) ×ˢ cs_az v φ
  let R₁ := SphereLib.Slepian.rotCell d 1 U
  let R₂ := SphereLib.Slepian.rotCell d (-1) U
  change SphereLib.Slepian.regionArea (symmDiff (Ω ∩ C) R₁) +
    SphereLib.Slepian.regionArea (symmDiff (Ωᶜ ∩ C) R₂) ≤ 80 * |Real.cot Θ| * d^3
  have hcut (p : ℝ × ℝ) (ht : |p.1-Θ| < d) : p ∈ Ω ↔ p.1 ≤ Θ := by
    have hp := abs_lt.mp ht
    exact Real.strictAntiOn_cos.le_iff_ge ⟨hΘ.le,hΘπ.le⟩
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hA₁ : Ω ∩ C = A₁ := by
    ext p
    change (p ∈ Ω ∧ |p.1-Θ| < d ∧ (∃ k : ℤ, |p.2-φ-2*Real.pi*k| < w)) ↔
      (Θ-d < p.1 ∧ p.1 ≤ Θ) ∧ Real.cos w < Real.cos (p.2-φ)
    rw [cs_wrapped hw hw', abs_lt]
    constructor
    · rintro ⟨h, ht, hp⟩
      exact ⟨⟨by linarith [ht.1], (hcut p (abs_lt.mpr ht)).mp h⟩, hp⟩
    · rintro ⟨⟨hlo,hhi⟩,hp⟩
      have ht : -d < p.1-Θ ∧ p.1-Θ < d := ⟨by linarith, by linarith⟩
      exact ⟨(hcut p (abs_lt.mpr ht)).mpr hhi, ht, hp⟩
  have hA₂ : Ωᶜ ∩ C = A₂ := by
    ext p
    change (p ∉ Ω ∧ |p.1-Θ| < d ∧ (∃ k : ℤ, |p.2-φ-2*Real.pi*k| < w)) ↔
      (Θ < p.1 ∧ p.1 < Θ+d) ∧ Real.cos w < Real.cos (p.2-φ)
    rw [cs_wrapped hw hw', abs_lt]
    constructor
    · rintro ⟨h, ht, hp⟩
      exact ⟨⟨lt_of_not_ge (fun e => h ((hcut p (abs_lt.mpr ht)).mpr e)), by linarith [ht.2]⟩, hp⟩
    · rintro ⟨⟨hlo,hhi⟩,hp⟩
      have ht : -d < p.1-Θ ∧ p.1-Θ < d := ⟨by linarith, by linarith⟩
      exact ⟨fun h => (not_le_of_gt hlo) ((hcut p (abs_lt.mpr ht)).mp h), ht, hp⟩
  have haz : cs_az v φ ⊆ cs_az w φ := by
    intro x hx
    obtain ⟨k,hk⟩ := (cs_wrapped (x := x-φ) hv hv').mpr hx
    exact (cs_wrapped (x := x-φ) hw hw').mp ⟨k,hk.trans_le hvw⟩
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hbd : b ≤ d := by dsimp [b]; linarith
  have hB₁ : B₁ ⊆ A₁ ∩ R₁ := by
    rintro p ⟨⟨hx,hy⟩,hz⟩
    refine ⟨⟨⟨by linarith,by linarith⟩,haz hz⟩, ?_⟩
    apply cs_include Θ d φ hd hd1 hsd' hKd 1 (Or.inl rfl) p
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · change a < 1*(Θ-p.1); linarith
    · change 1*(Θ-p.1) < b; linarith
    · exact hz
  have hB₂ : B₂ ⊆ A₂ ∩ R₂ := by
    rintro p ⟨⟨hx,hy⟩,hz⟩
    refine ⟨⟨⟨by linarith,by linarith⟩,haz hz⟩, ?_⟩
    apply cs_include Θ d φ hd hd1 hsd' hKd (-1) (Or.inr rfl) p
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · change a < -1*(Θ-p.1); linarith
    · change -1*(Θ-p.1) < b; linarith
    · exact hz
  have hS₁ := cs_area_sliver A₁ R₁ B₁ (measurableSet_Ioc.prod (cs_az_meas _ _))
    (cs_rot_meas d 1 hd hdp (Or.inl rfl) U) (measurableSet_Ioo.prod (cs_az_meas _ _)) hB₁
  have hS₂ := cs_area_sliver A₂ R₂ B₂ (measurableSet_Ioo.prod (cs_az_meas _ _))
    (cs_rot_meas d (-1) hd hdp (Or.inr rfl) U) (measurableSet_Ioo.prod (cs_az_meas _ _)) hB₂
  have hAr : SphereLib.Slepian.regionArea A₁ + SphereLib.Slepian.regionArea A₂ = 2*d*Real.sin d := by
    dsimp [A₁,A₂]
    rw [cs_box_area_oc _ _ _ _ hlo' (by linarith) hΘπ.le hw hw',
      cs_box_area _ _ _ _ hΘ.le (by linarith) hhi' hw hw', Real.cos_sub, Real.cos_add]
    change _ = _
    dsimp only [w,s]
    have hn : Real.sin Θ ≠ 0 := ne_of_gt hs
    field_simp [hn] <;> ring
  have hBr : SphereLib.Slepian.regionArea B₁ + SphereLib.Slepian.regionArea B₂ =
      4*v*s*(Real.sin b-Real.sin a) := by
    dsimp [B₁,B₂]
    rw [cs_box_area _ _ _ _ (by linarith) (by linarith) (by linarith) hv hv',
      cs_box_area _ _ _ _ (by linarith) (by linarith) (by linarith) hv hv',
      Real.cos_sub Θ b, Real.cos_sub Θ a, Real.cos_add Θ a, Real.cos_add Θ b]
    dsimp [s]
    ring
  rw [hA₁,hA₂,hcot]
  have hR₁ := cs_ref_area d 1 hd hdp (Or.inl rfl) U hU
  have hR₂ := cs_ref_area d (-1) hd hdp (Or.inr rfl) U hU
  change SphereLib.Slepian.regionArea R₁ = _ at hR₁
  change SphereLib.Slepian.regionArea R₂ = _ at hR₂
  have hbud := cs_budget d s E hd hs hE hEd
  change 4*d*Real.sin d - 8*v*s*(Real.sin b-Real.sin a) ≤ 80*E*d at hbud
  have hscale : 80*E*d = 80*K*d^3 := by dsimp [E]; ring
  rw [← hscale]
  linarith only [hS₁,hS₂,hAr,hBr,hR₁,hR₂,hbud]


end SphereLib.Internal.Region.CapSliverCrossingBound
