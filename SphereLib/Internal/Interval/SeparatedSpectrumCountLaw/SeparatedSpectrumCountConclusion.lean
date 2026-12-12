import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity
import SphereLib.Internal.Interval.SeparatedSpectrumMomentLaw

/-! leaf GAPLAW_whole of blueprint GAPLAW -/

namespace SphereLib.Internal.Interval.SeparatedSpectrumCountLaw.SeparatedSpectrumCountConclusion

noncomputable def gapK (W : ℝ) : ℤ → ℝ :=
  fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)

noncomputable def gapS {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) : Finset ℤ :=
  (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)

noncomputable def gapA {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) :
    Matrix (gapS a b N) (gapS a b N) ℝ := fun x y => gapK W ((x : ℤ) - (y : ℤ))

noncomputable def gapB {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) :
    Matrix (gapS a b N) (gapS a b N) ℂ := (gapA W a b N).map (algebraMap ℝ ℂ)

theorem gapK_even (W : ℝ) (d : ℤ) : gapK W (-d) = gapK W d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [gapK]
  · have hnd : (-(d : ℤ) : ℤ) ≠ 0 := by simp [hd]
    simp only [gapK, hd, hnd]
    have c1 : ((-(d : ℤ) : ℤ) : ℝ) = -((d : ℤ) : ℝ) := by push_cast; rfl
    have c2 : (2 * Real.pi * W * -((d : ℤ) : ℝ)) = -(2 * Real.pi * W * ((d : ℤ) : ℝ)) := by ring
    have c3 : (Real.pi * -((d : ℤ) : ℝ)) = -(Real.pi * ((d : ℤ) : ℝ)) := by ring
    rw [c1, c2, c3, Real.sin_neg, neg_div_neg_eq]

theorem gapA_symm {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) :
    (gapA W a b N).transpose = gapA W a b N := by
  ext x y
  change gapK W ((y : ℤ) - (x : ℤ)) = gapK W ((x : ℤ) - (y : ℤ))
  rw [show ((y : ℤ) - (x : ℤ)) = -((x : ℤ) - (y : ℤ)) by ring, gapK_even]

theorem gapB_herm {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) :
    (gapB W a b N).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun i j => ?_)
  have h1 : gapA W a b N j i = gapA W a b N i j :=
    congrFun (congrFun (gapA_symm W a b N) i) j
  have h2 : star ((gapB W a b N) j i) = ((gapA W a b N j i : ℝ) : ℂ) := by
    simp [gapB, Complex.conj_ofReal]
  have h3 : (gapB W a b N) i j = ((gapA W a b N i j : ℝ) : ℂ) := by
    simp [gapB]
  rw [h2, h1, h3]

noncomputable def gapBH {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) :
    (gapB W a b N).IsHermitian := gapB_herm W a b N

noncomputable def gapLam {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) (x : gapS a b N) : ℝ :=
  (gapBH W a b N).eigenvalues x

theorem gap_charpoly {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) :
    (gapA W a b N).charpoly =
      ∏ x : gapS a b N, (Polynomial.X - Polynomial.C (gapLam W a b N x)) := by
  refine Polynomial.map_injective (f := algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective ?_
  rw [Polynomial.map_prod]
  have h1 : (gapB W a b N).charpoly
      = (Polynomial.map (algebraMap ℝ ℂ) ((gapA W a b N).charpoly)) :=
    Matrix.charpoly_map (gapA W a b N) (algebraMap ℝ ℂ)
  have h2 : (gapB W a b N).charpoly
      = ∏ x : gapS a b N,
          (Polynomial.X - Polynomial.C ((gapLam W a b N x : ℝ) : ℂ)) :=
    Matrix.IsHermitian.charpoly_eq (gapBH W a b N)
  have h3 : ∀ x : gapS a b N,
      Polynomial.map (algebraMap ℝ ℂ)
          (Polynomial.X - Polynomial.C (gapLam W a b N x))
        = (Polynomial.X - Polynomial.C ((gapLam W a b N x : ℝ) : ℂ)) := by
    intro x
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [← h1, h2]
  exact Finset.prod_congr rfl (fun x _ => (h3 x).symm)

theorem gap_roots {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) :
    (gapA W a b N).charpoly.roots
      = Multiset.map (gapLam W a b N) (Finset.univ : Finset (gapS a b N)).val := by
  rw [gap_charpoly]
  refine (Polynomial.roots_prod
      (fun x : gapS a b N => Polynomial.X - Polynomial.C (gapLam W a b N x))
      Finset.univ ?_).trans ?_
  · rw [Finset.prod_ne_zero_iff]
    intro x _
    exact Polynomial.X_sub_C_ne_zero _
  · simp_rw [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _

theorem gap_count {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) (ε : ℝ) :
    (((gapA W a b N).charpoly.roots.filter
        (fun x => ε < x ∧ x < 1 - ε)).card : ℝ)
      = (((Finset.univ.filter
        (fun x : gapS a b N =>
          ε < gapLam W a b N x ∧ gapLam W a b N x < 1 - ε)).card : ℕ) : ℝ) := by
  rw [gap_roots, Multiset.filter_map, Multiset.card_map]
  rfl


noncomputable def gapCu {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) (u : gapS a b N → ℝ) (t : ℝ) : ℝ :=
  ∑ x : gapS a b N, u x * Real.cos (2 * Real.pi * ((x : ℤ) : ℝ) * t)

noncomputable def gapSu {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) (u : gapS a b N → ℝ) (t : ℝ) : ℝ :=
  ∑ x : gapS a b N, u x * Real.sin (2 * Real.pi * ((x : ℤ) : ℝ) * t)

noncomputable def gapFu {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) (u : gapS a b N → ℝ) (t : ℝ) : ℝ :=
  gapCu a b N u t ^ 2 + gapSu a b N u t ^ 2


theorem gap_cos_int (W : ℝ) (d : ℤ) :
    ∫ t in (-W)..W, Real.cos (2 * Real.pi * ((d : ℤ) : ℝ) * t) = gapK W d := by
  by_cases hd : d = 0
  · subst hd
    have h1 : (fun t : ℝ => Real.cos (2 * Real.pi * (((0 : ℤ) : ℝ)) * t)) = fun _ => 1 := by
      funext t
      simp
    rw [h1, intervalIntegral.integral_const, gapK]
    simp only [Int.cast_zero, if_true]
    rw [smul_eq_mul, mul_one, sub_neg_eq_add]
    ring
  · set c : ℝ := 2 * Real.pi * ((d : ℤ) : ℝ) with hc
    have hnd : c ≠ 0 := by
      rw [hc]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hd)
    have hd1 : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => Real.sin (c * s) / c) (Real.cos (c * t)) t := by
      intro t
      have a1 : HasDerivAt (fun s : ℝ => c * s) (c * 1) t := (hasDerivAt_id t).const_mul c
      have a2 : HasDerivAt (fun s : ℝ => Real.sin (c * s)) (Real.cos (c * t) * (c * 1)) t :=
        (Real.hasDerivAt_sin (c * t)).comp t a1
      have a3 := a2.div_const c
      have a4 : (Real.cos (c * t) * (c * 1)) / c = Real.cos (c * t) := by field_simp [hnd]
      rw [a4] at a3
      exact a3
    have hcont : Continuous (fun t : ℝ => Real.cos (c * t)) := by fun_prop
    have hint : IntervalIntegrable (fun t : ℝ => Real.cos (c * t)) MeasureTheory.volume (-W) W :=
      Continuous.intervalIntegrable hcont (-W) W
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd1 x) hint
    rw [h2]
    rw [gapK, if_neg hd]
    have hval : Real.sin (c * W) / c - Real.sin (c * (-W)) / c
        = Real.sin (2 * Real.pi * W * ((d : ℤ) : ℝ)) / (Real.pi * ((d : ℤ) : ℝ)) := by
      have e1 : c * (-W) = -(c * W) := by rw [hc]; ring
      have e2 : c * W = 2 * Real.pi * W * ((d : ℤ) : ℝ) := by rw [hc]; ring
      rw [e1, e2, Real.sin_neg, hc]
      have hnd2 : 2 * Real.pi * ((d : ℤ) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hd)
      field_simp [hnd2, Real.pi_ne_zero, Int.cast_ne_zero.mpr hd]
      ring
    exact hval

theorem gapK_half (d : ℤ) : gapK (1 / 2) d = if d = 0 then (1 : ℝ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [gapK]
  · rw [gapK, if_neg hd, if_neg hd]
    have e1 : 2 * Real.pi * (1 / 2 : ℝ) * ((d : ℤ) : ℝ) = ((d : ℤ) : ℝ) * Real.pi := by ring
    rw [e1, Real.sin_int_mul_pi, zero_div]

theorem gap_trig {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) (u : gapS a b N → ℝ) (t : ℝ) :
    gapFu a b N u t
      = ∑ x : gapS a b N, ∑ y : gapS a b N,
          u x * u y * Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t) := by
  have hcu : gapCu a b N u t * gapCu a b N u t
      = ∑ x : gapS a b N, ∑ y : gapS a b N,
          u x * u y * (Real.cos (2 * Real.pi * ((x : ℤ) : ℝ) * t) *
            Real.cos (2 * Real.pi * ((y : ℤ) : ℝ) * t)) := by
    change (∑ x : gapS a b N, u x * Real.cos (2 * Real.pi * ((x : ℤ) : ℝ) * t))
        * (∑ y : gapS a b N, u y * Real.cos (2 * Real.pi * ((y : ℤ) : ℝ) * t)) = _
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
  have hsu : gapSu a b N u t * gapSu a b N u t
      = ∑ x : gapS a b N, ∑ y : gapS a b N,
          u x * u y * (Real.sin (2 * Real.pi * ((x : ℤ) : ℝ) * t) *
            Real.sin (2 * Real.pi * ((y : ℤ) : ℝ) * t)) := by
    change (∑ x : gapS a b N, u x * Real.sin (2 * Real.pi * ((x : ℤ) : ℝ) * t))
        * (∑ y : gapS a b N, u y * Real.sin (2 * Real.pi * ((y : ℤ) : ℝ) * t)) = _
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
  change gapCu a b N u t ^ 2 + gapSu a b N u t ^ 2 = _
  rw [pow_two, pow_two, hcu, hsu, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have earg : 2 * Real.pi * ((x : ℤ) : ℝ) * t - 2 * Real.pi * ((y : ℤ) : ℝ) * t
      = 2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t := by
    push_cast
    ring
  have ecos :
      Real.cos (2 * Real.pi * ((x : ℤ) : ℝ) * t) * Real.cos (2 * Real.pi * ((y : ℤ) : ℝ) * t)
        + Real.sin (2 * Real.pi * ((x : ℤ) : ℝ) * t) * Real.sin (2 * Real.pi * ((y : ℤ) : ℝ) * t)
        = Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t) := by
    rw [← Real.cos_sub, earg]
  rw [← mul_add, ecos]

theorem gap_int_swap {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ)
    (f : gapS a b N → gapS a b N → ℝ → ℝ) (hf : ∀ x y, Continuous (f x y)) :
    (∑ x : gapS a b N, ∑ y : gapS a b N, ∫ t in (-W)..W, f x y t)
      = ∫ t in (-W)..W, (∑ x : gapS a b N, ∑ y : gapS a b N, f x y t) := by
  have h1 : ∀ x : gapS a b N,
      (∑ y : gapS a b N, ∫ t in (-W)..W, f x y t)
        = ∫ t in (-W)..W, (∑ y : gapS a b N, f x y t) := by
    intro x
    exact (intervalIntegral.integral_finsetSum (fun y _ =>
      Continuous.intervalIntegrable (hf x y) (-W) W)).symm
  rw [Finset.sum_congr rfl (fun x _ => h1 x)]
  have hc : Continuous (fun t : ℝ => ∑ x : gapS a b N, ∑ y : gapS a b N, f x y t) := by
    fun_prop
  exact (intervalIntegral.integral_finsetSum (fun x _ =>
    Continuous.intervalIntegrable (by fun_prop) (-W) W)).symm

theorem gap_qf_int {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) (u : gapS a b N → ℝ) :
    ∑ x : gapS a b N, ∑ y : gapS a b N, u x * gapK W ((x : ℤ) - (y : ℤ)) * u y
      = ∫ t in (-W)..W, gapFu a b N u t := by
  have h1 : ∀ x y : gapS a b N,
      u x * gapK W ((x : ℤ) - (y : ℤ)) * u y
        = ∫ t in (-W)..W, u x * u y *
            Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t) := by
    intro x y
    have hk : gapK W ((x : ℤ) - (y : ℤ))
        = ∫ t in (-W)..W, Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t) :=
      (gap_cos_int W ((x : ℤ) - (y : ℤ))).symm
    rw [hk]
    have hr : u x * (∫ t in (-W)..W,
          Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t)) * u y
        = u x * u y * (∫ t in (-W)..W,
          Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t)) := by ring
    rw [hr]
    exact (intervalIntegral.integral_const_mul (u x * u y) _).symm
  have h2 : (∑ x : gapS a b N, ∑ y : gapS a b N, u x * gapK W ((x : ℤ) - (y : ℤ)) * u y)
      = (∑ x : gapS a b N, ∑ y : gapS a b N, ∫ t in (-W)..W, u x * u y *
          Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t)) :=
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h1 x y))
  have h3 : (∑ x : gapS a b N, ∑ y : gapS a b N, ∫ t in (-W)..W, u x * u y *
        Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t))
      = (∫ t in (-W)..W, (∑ x : gapS a b N, ∑ y : gapS a b N, u x * u y *
          Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t))) :=
    gap_int_swap W a b N (fun x y t => u x * u y *
      Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t)) (fun x y => by fun_prop)
  have h4 : (∫ t in (-W)..W, (∑ x : gapS a b N, ∑ y : gapS a b N, u x * u y *
        Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℤ) : ℝ) * t)))
      = (∫ t in (-W)..W, gapFu a b N u t) :=
    (congrArg (fun g : ℝ → ℝ => ∫ t in (-W)..W, g t)
      (funext (gap_trig a b N u))).symm
  rw [h2, h3, h4]

theorem gapFu_cont {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) (u : gapS a b N → ℝ) :
    Continuous (gapFu a b N u) := by
  have hcu : Continuous (gapCu a b N u) := by
    change Continuous
      (fun t : ℝ => ∑ x : gapS a b N, u x * Real.cos (2 * Real.pi * ((x : ℤ) : ℝ) * t))
    fun_prop
  have hsu : Continuous (gapSu a b N u) := by
    change Continuous
      (fun t : ℝ => ∑ x : gapS a b N, u x * Real.sin (2 * Real.pi * ((x : ℤ) : ℝ) * t))
    fun_prop
  change Continuous (fun t : ℝ => gapCu a b N u t ^ 2 + gapSu a b N u t ^ 2)
  exact (hcu.pow 2).add (hsu.pow 2)

theorem gap_qf_const {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) (u : gapS a b N → ℝ) :
    ∫ t in (-(1 / 2))..(1 / 2), gapFu a b N u t = ∑ x : gapS a b N, u x ^ 2 := by
  have h := gap_qf_int (1 / 2 : ℝ) a b N u
  rw [← h]
  have hs : ∀ x y : gapS a b N,
      u x * gapK (1 / 2) ((x : ℤ) - (y : ℤ)) * u y
        = u x * u y * (if (x : ℤ) - (y : ℤ) = 0 then (1 : ℝ) else 0) := by
    intro x y
    rw [gapK_half]
    by_cases hxy : (x : ℤ) - (y : ℤ) = 0
    · rw [if_pos hxy]
      ring
    · rw [if_neg hxy]
      ring
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hs x y))]
  have hcol : ∀ x : gapS a b N,
      (∑ y : gapS a b N, u x * u y * (if (x : ℤ) - (y : ℤ) = 0 then (1 : ℝ) else 0))
        = u x ^ 2 := by
    intro x
    have h1 : (∑ y : gapS a b N, u x * u y * (if (x : ℤ) - (y : ℤ) = 0 then (1 : ℝ) else 0))
        = u x * u x * (if (x : ℤ) - (x : ℤ) = 0 then (1 : ℝ) else 0) :=
      Fintype.sum_eq_single x (fun y hy => by
        have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by
          intro he
          have hxy : (x : ℤ) = (y : ℤ) := sub_eq_zero.mp he
          exact hy (Subtype.ext hxy).symm
        rw [if_neg hne]
        ring)
    rw [h1]
    simp only [sub_self, if_true]
    ring
  exact Finset.sum_congr rfl (fun x _ => hcol x)

theorem gap_qf_bounds {p : ℕ} (W : ℝ) (hW : 0 < W) (hW2 : W < 1 / 2) (a b : Fin p → ℝ)
    (N : ℕ) (u : gapS a b N → ℝ) :
    0 ≤ ∑ x : gapS a b N, ∑ y : gapS a b N, u x * gapK W ((x : ℤ) - (y : ℤ)) * u y ∧
      ∑ x : gapS a b N, ∑ y : gapS a b N, u x * gapK W ((x : ℤ) - (y : ℤ)) * u y ≤
        ∑ x : gapS a b N, u x ^ 2 := by
  rw [gap_qf_int W a b N u, ← gap_qf_const a b N u]
  have hc : Continuous (gapFu a b N u) := gapFu_cont a b N u
  have hnn : ∀ t : ℝ, 0 ≤ gapFu a b N u t := by
    intro t
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · refine intervalIntegral.integral_nonneg (by linarith) (fun t _ => hnn t)
  · refine intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (Filter.Eventually.of_forall hnn)
      (Continuous.intervalIntegrable (μ := MeasureTheory.volume) hc (-(1 / 2)) (1 / 2))




theorem gap_re_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    Complex.re (∑ i ∈ s, f i) = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

theorem gap_conj_mul_re (y z : ℂ) :
    Complex.re (star y * z) = y.re * z.re + y.im * z.im := by
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem gap_re_qf {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) (v : gapS a b N → ℂ) :
    Complex.re (dotProduct (star v) (Matrix.mulVec (gapB W a b N) v))
      = (∑ y : gapS a b N, ∑ z : gapS a b N,
          (v y).re * gapK W ((y : ℤ) - (z : ℤ)) * (v z).re)
      + (∑ y : gapS a b N, ∑ z : gapS a b N,
          (v y).im * gapK W ((y : ℤ) - (z : ℤ)) * (v z).im) := by
  have e3 : ∀ y z : gapS a b N,
      Complex.re (star (v y) * (gapB W a b N y z) * v z)
        = gapK W ((y : ℤ) - (z : ℤ)) *
            ((v y).re * (v z).re + (v y).im * (v z).im) := by
    intro y z
    have h0 : gapB W a b N y z = (((gapA W a b N) y z : ℝ) : ℂ) := rfl
    have h1 : star (v y) * (gapB W a b N y z) * v z
        = (((gapA W a b N) y z : ℝ) : ℂ) * (star (v y) * v z) := by
      rw [h0]
      ring_nf
    have h2 : (gapA W a b N y z) = gapK W ((y : ℤ) - (z : ℤ)) := rfl
    rw [h1, Complex.re_ofReal_mul, gap_conj_mul_re, h2]
  have e1 : dotProduct (star v) (Matrix.mulVec (gapB W a b N) v)
      = ∑ y : gapS a b N, ∑ z : gapS a b N,
          star (v y) * (gapB W a b N y z) * v z := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    exact (mul_assoc (star (v y)) (gapB W a b N y z) (v z)).symm
  have hpair : ∀ y z : gapS a b N,
      gapK W ((y : ℤ) - (z : ℤ)) *
          ((v y).re * (v z).re + (v y).im * (v z).im)
        = ((v y).re * gapK W ((y : ℤ) - (z : ℤ)) * (v z).re)
          + ((v y).im * gapK W ((y : ℤ) - (z : ℤ)) * (v z).im) := by
    intro y z
    rw [mul_add]
    ring_nf
  have step1 : Complex.re (dotProduct (star v) (Matrix.mulVec (gapB W a b N) v))
      = ∑ y : gapS a b N, ∑ z : gapS a b N,
          Complex.re (star (v y) * (gapB W a b N y z) * v z) := by
    rw [e1, gap_re_sum]
    exact Finset.sum_congr rfl (fun y _ => gap_re_sum _ _)
  have step2 : (∑ y : gapS a b N, ∑ z : gapS a b N,
        Complex.re (star (v y) * (gapB W a b N y z) * v z))
      = (∑ y : gapS a b N, ∑ z : gapS a b N,
          gapK W ((y : ℤ) - (z : ℤ)) *
            ((v y).re * (v z).re + (v y).im * (v z).im)) :=
    Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => e3 y z))
  have step3 : (∑ y : gapS a b N, ∑ z : gapS a b N,
        gapK W ((y : ℤ) - (z : ℤ)) *
          ((v y).re * (v z).re + (v y).im * (v z).im))
      = (∑ y : gapS a b N, ∑ z : gapS a b N,
          (((v y).re * gapK W ((y : ℤ) - (z : ℤ)) * (v z).re)
            + ((v y).im * gapK W ((y : ℤ) - (z : ℤ)) * (v z).im))) :=
    Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => hpair y z))
  have step4 : (∑ y : gapS a b N, ∑ z : gapS a b N,
        (((v y).re * gapK W ((y : ℤ) - (z : ℤ)) * (v z).re)
          + ((v y).im * gapK W ((y : ℤ) - (z : ℤ)) * (v z).im)))
      = (∑ y : gapS a b N, ∑ z : gapS a b N,
          (v y).re * gapK W ((y : ℤ) - (z : ℤ)) * (v z).re)
      + (∑ y : gapS a b N, ∑ z : gapS a b N,
          (v y).im * gapK W ((y : ℤ) - (z : ℤ)) * (v z).im) := by
    refine Eq.trans (Finset.sum_congr rfl (fun y _ => Finset.sum_add_distrib)) ?_
    exact Finset.sum_add_distrib
  exact step1.trans (step2.trans (step3.trans step4))

theorem gap_re_dot {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) (v : gapS a b N → ℂ) :
    Complex.re (dotProduct (star v) v)
      = ∑ y : gapS a b N, ((v y).re ^ 2 + (v y).im ^ 2) := by
  have e1 : dotProduct (star v) v
      = ∑ y : gapS a b N, star (v y) * v y := by
    simp only [dotProduct]
    rfl
  rw [e1, gap_re_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [gap_conj_mul_re, pow_two, pow_two]

theorem gap_norm_id {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) (u : EuclideanSpace ℂ (gapS a b N)) :
    (∑ y : gapS a b N, ((⇑u y).re ^ 2 + (⇑u y).im ^ 2)) = ‖u‖ ^ 2 := by
  have s1 : ∀ y : gapS a b N,
      ((⇑u y).re ^ 2 + (⇑u y).im ^ 2) = ‖⇑u y‖ ^ 2 := by
    intro y
    have h := (RCLike.norm_sq_eq_def (z := ⇑u y)).symm
    rw [pow_two, pow_two]
    exact h
  have s2 : (∑ y : gapS a b N, ‖⇑u y‖ ^ 2) = ‖u‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq u).symm
  rw [Finset.sum_congr rfl (fun y _ => s1 y), s2]

theorem gapLam_mem {p : ℕ} (W : ℝ) (hW : 0 < W) (hW2 : W < 1 / 2) (a b : Fin p → ℝ)
    (N : ℕ) (x : gapS a b N) :
    0 ≤ gapLam W a b N x ∧ gapLam W a b N x ≤ 1 := by
  have h := gapBH W a b N
  have hEq : gapLam W a b N x
      = Complex.re (dotProduct (star ⇑(h.eigenvectorBasis x))
          (Matrix.mulVec (gapB W a b N) ⇑(h.eigenvectorBasis x))) :=
    Matrix.IsHermitian.eigenvalues_eq h x
  have hre := gap_re_qf W a b N ⇑(h.eigenvectorBasis x)
  have hq1 := gap_qf_bounds W hW hW2 a b N (fun y => (⇑(h.eigenvectorBasis x) y).re)
  have hq2 := gap_qf_bounds W hW hW2 a b N (fun y => (⇑(h.eigenvectorBasis x) y).im)
  have hn : ‖h.eigenvectorBasis x‖ = 1 := h.eigenvectorBasis.orthonormal.1 x
  have hnorm := gap_norm_id a b N (h.eigenvectorBasis x)
  rw [hn, one_pow] at hnorm
  have hs : (∑ y : gapS a b N, (⇑(h.eigenvectorBasis x) y).re ^ 2)
      + (∑ y : gapS a b N, (⇑(h.eigenvectorBasis x) y).im ^ 2)
      = (∑ y : gapS a b N,
          ((⇑(h.eigenvectorBasis x) y).re ^ 2 + (⇑(h.eigenvectorBasis x) y).im ^ 2)) :=
    (Finset.sum_add_distrib).symm
  constructor
  · rw [hEq, hre]
    exact add_nonneg hq1.1 hq2.1
  · rw [hEq, hre]
    have hle : (∑ y : gapS a b N, (⇑(h.eigenvectorBasis x) y).re ^ 2)
        + (∑ y : gapS a b N, (⇑(h.eigenvectorBasis x) y).im ^ 2) ≤ 1 := by
      rw [hs, hnorm]
    linarith [hq1.2, hq2.2]

/- Batch 5: trace bridge. -/

theorem gap_map_sub {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) (M M' : Matrix (gapS a b N) (gapS a b N) ℝ) :
    (M - M').map (algebraMap ℝ ℂ)
      = M.map (algebraMap ℝ ℂ) - M'.map (algebraMap ℝ ℂ) := by
  ext i j
  show (algebraMap ℝ ℂ) ((M - M') i j) = (algebraMap ℝ ℂ) (M i j) - (algebraMap ℝ ℂ) (M' i j)
  rw [Matrix.sub_apply, RingHom.map_sub]

theorem gap_trace {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) (n : ℕ) :
    ((gapA W a b N - gapA W a b N * gapA W a b N) ^ n).trace
      = ∑ x : gapS a b N, (gapLam W a b N x * (1 - gapLam W a b N x)) ^ n := by
  have hsub : ((gapA W a b N - gapA W a b N * gapA W a b N).map (algebraMap ℝ ℂ))
      = (gapA W a b N).map (algebraMap ℝ ℂ)
        - (gapA W a b N * gapA W a b N).map (algebraMap ℝ ℂ) :=
    gap_map_sub a b N (gapA W a b N) (gapA W a b N * gapA W a b N)
  have hmul : ((gapA W a b N * gapA W a b N).map (algebraMap ℝ ℂ))
      = (gapA W a b N).map (algebraMap ℝ ℂ) * (gapA W a b N).map (algebraMap ℝ ℂ) :=
    Matrix.map_mul
  have hbase : ((gapA W a b N - gapA W a b N * gapA W a b N).map (algebraMap ℝ ℂ))
      = gapB W a b N - gapB W a b N * gapB W a b N := by
    rw [hsub, hmul]
    rfl
  have hpow : (((gapA W a b N - gapA W a b N * gapA W a b N) ^ n).map (algebraMap ℝ ℂ))
      = (((gapA W a b N - gapA W a b N * gapA W a b N).map (algebraMap ℝ ℂ)) ^ n) :=
    Matrix.map_pow (gapA W a b N - gapA W a b N * gapA W a b N) (algebraMap ℝ ℂ) n
  have hmap : (((gapA W a b N - gapA W a b N * gapA W a b N) ^ n).map (algebraMap ℝ ℂ))
      = (gapB W a b N - gapB W a b N * gapB W a b N) ^ n := by
    rw [hpow, hbase]
  have htr : (algebraMap ℝ ℂ)
        (Matrix.trace ((gapA W a b N - gapA W a b N * gapA W a b N) ^ n))
      = Matrix.trace (((gapA W a b N - gapA W a b N * gapA W a b N) ^ n).map (algebraMap ℝ ℂ)) :=
    AddMonoidHom.map_trace (algebraMap ℝ ℂ) ((gapA W a b N - gapA W a b N * gapA W a b N) ^ n)
  have hw : ∀ x : gapS a b N,
      (((gapLam W a b N x * (1 - gapLam W a b N x) : ℝ) : ℂ) ^ n)
        = (algebraMap ℝ ℂ) ((gapLam W a b N x * (1 - gapLam W a b N x)) ^ n) := by
    intro x
    rw [RingHom.map_pow]
    rfl
  have key : (algebraMap ℝ ℂ) (Matrix.trace ((gapA W a b N - gapA W a b N * gapA W a b N) ^ n))
      = (algebraMap ℝ ℂ) (∑ x : gapS a b N, (gapLam W a b N x * (1 - gapLam W a b N x)) ^ n) := by
    rw [htr, hmap,
      SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity.kform_trace_sub_pow
        (gapS a b N) (gapB W a b N) (gapBH W a b N) n,
      map_sum (algebraMap ℝ ℂ) (fun x : gapS a b N => (gapLam W a b N x * (1 - gapLam W a b N x)) ^ n) Finset.univ]
    exact Finset.sum_congr rfl (fun x _ => hw x)
  exact Complex.ofReal_injective key

/- Batch 6: moment constant identity. -/

theorem gap_const_id (p j : ℕ) :
    2 * p * SphereLib.Slepian.symMomentConstant (j + 1)
      = (p / Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j := by
  show 2 * p * (1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ ((j + 1) - 1))
      = (p / Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j
  rw [Nat.add_sub_cancel]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hπ : (Real.pi ^ 2 : ℝ) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero Real.pi_ne_zero)
  have h2π : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := mul_ne_zero h2 hπ
  field_simp [h2, hπ, h2π]
  try ring

/- Batch 7: family reindexing and assembly. -/

theorem gap_sym_sum {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) (j : ℕ) :
    (∑ i : Fin (Fintype.card (gapS a b N)),
        (gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i)
          * (1 - gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i))) ^ (j + 1))
      = ∑ x : gapS a b N, (gapLam W a b N x * (1 - gapLam W a b N x)) ^ (j + 1) :=
  Equiv.sum_comp ((Fintype.equivFin (gapS a b N)).symm)
    (fun x : gapS a b N => (gapLam W a b N x * (1 - gapLam W a b N x)) ^ (j + 1))

theorem gap_card_equiv {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (N : ℕ) (ε : ℝ) :
    ((Finset.univ.filter (fun i : Fin (Fintype.card (gapS a b N)) =>
        ε < gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i)
          ∧ gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i) < 1 - ε)).card : ℝ)
      = (((Finset.univ.filter (fun x : gapS a b N =>
          ε < gapLam W a b N x ∧ gapLam W a b N x < 1 - ε)).card : ℕ) : ℝ) := by
  have hcard : (Finset.univ.filter (fun i : Fin (Fintype.card (gapS a b N)) =>
        ε < gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i)
          ∧ gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i) < 1 - ε)).card
      = (Finset.univ.filter (fun x : gapS a b N =>
          ε < gapLam W a b N x ∧ gapLam W a b N x < 1 - ε)).card := by
    rw [← Finset.card_map (s := Finset.univ.filter
        (fun x : gapS a b N => ε < gapLam W a b N x ∧ gapLam W a b N x < 1 - ε))
        (f := (Fintype.equivFin (gapS a b N)).toEmbedding)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨(Fintype.equivFin (gapS a b N)).symm i, hi,
        (Fintype.equivFin (gapS a b N)).apply_symm_apply i⟩
    · intro hi
      obtain ⟨x, hx, he⟩ := hi
      have hxi : x = (Fintype.equivFin (gapS a b N)).symm i := by
        rw [← he]
        exact ((Fintype.equivFin (gapS a b N)).symm_apply_apply x).symm
      rw [← hxi]
      exact hx
  rw [hcard]

theorem main :
∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → Filter.Tendsto (fun N : ℕ =>
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  (((A.charpoly.roots.filter (fun x => ε < x ∧ x < 1 - ε)).card : ℝ) / Real.log N))
    Filter.atTop (nhds (2 * p / Real.pi ^ 2 * Real.log ((1 - ε) / ε))) := by
  intro W hW hW2 p a b c hp hc ha hb hgap hgap2 ε hε hε2
  show Filter.Tendsto (fun N : ℕ =>
      (((gapA W a b N).charpoly.roots.filter (fun x => ε < x ∧ x < 1 - ε)).card : ℝ)
        / Real.log N)
    Filter.atTop (nhds (2 * p / Real.pi ^ 2 * Real.log ((1 - ε) / ε)))
  have hlog : ∀ᶠ N : ℕ in Filter.atTop, 0 < Real.log N := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℕ)] with N hN
    exact Real.log_pos (by exact_mod_cast hN)
  have hmom : ∀ j : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in Filter.atTop, ∀ m : ℕ, m = 0 →
      |(∑ i : Fin (Fintype.card (gapS a b N)),
            (gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i)
              * (1 - gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i))) ^ (j + 1))
          / Real.log N - (p / Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j| ≤ η := by
    intro j η hη
    have hgm := SphereLib.Internal.Interval.SeparatedSpectrumMomentLaw.main W hW hW2 p a b c hp hc ha hb
      hgap hgap2 (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) η hη
    have hgm' : ∀ᶠ N : ℕ in Filter.atTop,
        |((gapA W a b N - gapA W a b N * gapA W a b N) ^ (j + 1)).trace / Real.log N
          - 2 * p * SphereLib.Slepian.symMomentConstant (j + 1)| ≤ η := hgm
    filter_upwards [hgm'] with N hN m hm
    subst hm
    rw [gap_sym_sum W a b N j]
    rw [← gap_trace W a b N (j + 1), ← gap_const_id p j]
    exact hN
  have hsym : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in Filter.atTop,
      |(((gapA W a b N).charpoly.roots.filter (fun x => ε < x ∧ x < 1 - ε)).card : ℝ)
          / Real.log N - 2 * (p / Real.pi ^ 2) * Real.log ((1 - ε) / ε)| ≤ η := by
    intro η hη
    have hsc := SphereLib.Analysis.Internal.SymmetricMomentsToCount.main
      (fun (N m : ℕ) => Fintype.card (gapS a b N))
      (fun (L m : ℕ) (i : Fin (Fintype.card (gapS a b L))) =>
        gapLam W a b L ((Fintype.equivFin (gapS a b L)).symm i))
      (fun (_N m : ℕ) => m = 0)
      (fun N : ℕ => Real.log N)
      (p / Real.pi ^ 2)
      (fun (L m : ℕ) (i : Fin (Fintype.card (gapS a b L))) =>
        gapLam_mem W hW hW2 a b L ((Fintype.equivFin (gapS a b L)).symm i))
      hlog hmom ε hε hε2 η hη
    have hsc' : ∀ᶠ N : ℕ in Filter.atTop,
        ∀ m : ℕ, m = 0 →
          |((Finset.univ.filter (fun i : Fin (Fintype.card (gapS a b N)) =>
              ε < gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i)
                ∧ gapLam W a b N ((Fintype.equivFin (gapS a b N)).symm i) < 1 - ε)).card : ℝ)
              / Real.log N - 2 * (p / Real.pi ^ 2) * Real.log ((1 - ε) / ε)| ≤ η := hsc
    filter_upwards [hsc'] with N hN
    have h0 := hN 0 rfl
    rw [gap_card_equiv W a b N ε, ← gap_count W a b N ε] at h0
    exact h0
  have hkey : (2 * (p / Real.pi ^ 2) * Real.log ((1 - ε) / ε))
      = (2 * p / Real.pi ^ 2 * Real.log ((1 - ε) / ε)) := by ring
  refine Metric.tendsto_atTop.mpr (fun δ hδ => ?_)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hsym (δ / 2) (half_pos hδ))
  refine ⟨N₀, fun n hn => ?_⟩
  have h := hN₀ n hn
  rw [Real.dist_eq, ← hkey]
  have h2 : (δ / 2 : ℝ) < δ := by linarith
  exact lt_of_le_of_lt h h2


end SphereLib.Internal.Interval.SeparatedSpectrumCountLaw.SeparatedSpectrumCountConclusion
