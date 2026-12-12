import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion
import SphereLib.Internal.Interval.SincRemainderSmoothness
import SphereLib.Internal.Interval.ExponentialRectangleFormula.SmoothRectangleIntegralFormula
import SphereLib.Internal.Interval.ExponentialSumIntegralDifference
import SphereLib.Internal.Interval.ExponentialRectangleFormula
import SphereLib.Internal.Interval.ExponentialCellContraction.ExponentialCellContractionProof
import SphereLib.Internal.Interval.ExponentialTraceExpansion
import SphereLib.Internal.Interval.ExponentialCellContraction
import SphereLib.Internal.Interval.ContractionTraceTelescoping
import SphereLib.Internal.Interval.ExponentialCellTraceFormula
import SphereLib.Internal.Interval.ExponentialFrequencyCorrelation
import SphereLib.Internal.Interval.ExponentialFrequencyDifference

/-! leaf EDGEO1_whole of blueprint EDGEO1 -/

namespace SphereLib.Internal.Interval.EdgeKernelLogLaw.EdgeKernelLogarithmicAsymptotic

-- EDGEO1_whole: O(1) bound |tr((H H^T)^n) - modelMoment| uniform in R₁ R₂
-- Route: ECFD2 + ECFC (cyclic integrals), ECCELL (cell discretization), ECCONTR2 (contractions),
-- ECDIFF + ECGSMOOTH + ECRECT (kernel difference), ECTRACE2 (single factor bound), ECTEL2 (telescoping).

noncomputable def gg (t : ℝ) : ℝ := if t = 0 then 0 else 1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t)

noncomputable def Dd (R : ℕ) (δ : ℝ) : ℂ :=
  ∑ u ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * δ : ℝ))

noncomputable def Dc (R : ℕ) (δ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(R : ℝ), Complex.exp (2 * Real.pi * Complex.I * ((t * δ : ℝ) : ℂ))

noncomputable def cellC (W : ℝ) (m : ℕ) (K : ℝ → ℝ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.Cm W m K

noncomputable def GG (σ : ℝ) (x y : ℝ) : ℂ := ((gg (σ * (x - y)) : ℝ) : ℂ) / (2 * Complex.I)

noncomputable def HH (σ : ℝ) (s t : ℝ) : ℂ :=
  ((- deriv (deriv gg) (σ * (s - t)) : ℝ) : ℂ) / (2 * Complex.I)

noncomputable def pp (R : ℕ) (σ : ℝ) : ℝ → ℝ := fun x => 2 * Real.pi * (R : ℝ) * σ * x

noncomputable def qq (R : ℕ) (σ : ℝ) : ℝ → ℝ := fun y => -(2 * Real.pi * (R : ℝ) * σ * y)

noncomputable def t1K (R : ℕ) (σ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  Complex.exp (Complex.I * ((pp R σ x + qq R σ y : ℝ) : ℂ)) * GG σ x y

noncomputable def t2K (σ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  Complex.exp (Complex.I * ((0 + 0 : ℝ) : ℂ)) * (- GG σ x y)

/- basic facts about gg -/
lemma gg_zero : gg 0 = 0 := by simp [gg]

lemma gg_eq (t : ℝ) (ht : t ≠ 0) : gg t = 1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t) := by
  simp [gg, ht]

lemma gg_smooth : ContDiffOn ℝ 2 gg (Set.Ioo (-1) 1) :=
  (SphereLib.Internal.Interval.SincRemainderSmoothness.main :
    ContDiffOn ℝ 2 (fun t : ℝ => if t = 0 then 0 else 1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t))
      (Set.Ioo (-1) 1))

lemma gg_cont : ContinuousOn gg (Set.Ioo (-1) 1) := gg_smooth.continuousOn

lemma gg_d2_cont : ContinuousOn (deriv (deriv gg)) (Set.Ioo (-1) 1) :=
  SphereLib.Internal.Interval.ExponentialRectangleFormula.SmoothRectangleIntegralFormula.ecContD2 gg gg_smooth

lemma Dd_zero (R : ℕ) : Dd R 0 = R := by
  have h : ∀ u : ℕ, Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * (0 : ℝ) : ℝ)) = 1 := by
    intro u; simp
  simp [Dd, h, Finset.sum_const, Finset.card_range]

lemma Dc_zero (R : ℕ) : Dc R 0 = R := by
  have h : (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((t * (0 : ℝ) : ℝ) : ℂ)))
      = fun _ => (1 : ℂ) := by
    funext t; simp
  simp [Dc, h, intervalIntegral.integral_const]

lemma diff_id (R : ℕ) (t : ℝ) (ht : |t| < 1) :
    Dd R t - Dc R t =
      (Complex.exp (2 * Real.pi * Complex.I * (((R : ℝ) * t : ℝ) : ℂ)) - 1) / (2 * Complex.I) *
        ((gg t : ℝ) : ℂ) := by
  by_cases h : t = 0
  · subst h
    rw [Dd_zero, Dc_zero, gg_zero]
    simp
  · have hE := SphereLib.Internal.Interval.ExponentialSumIntegralDifference.main R t h ht
    rw [gg_eq t h]
    exact hE

/- geometry of the box -/
lemma abs_le_of_mem {W x : ℝ} (hx : x ∈ Set.Icc (-W) W) : |x| ≤ W := abs_le.mpr ⟨hx.1, hx.2⟩

lemma arg_mem {W σ x y : ℝ} (hW1 : W < 1 / 2) (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) : σ * (x - y) ∈ Set.Ioo (-1) 1 := by
  have hs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have h1 : |σ * (x - y)| = |x - y| := by rw [abs_mul, hs, one_mul]
  have h2 : |x - y| ≤ |x| + |y| := by
    have := abs_sub_le x 0 y
    simpa using this
  have h3 : |x| + |y| ≤ W + W := add_le_add (abs_le_of_mem hx) (abs_le_of_mem hy)
  have h4 : W + W < 1 := by linarith
  have h5 : |x - y| < 1 := by linarith
  have h6 : |σ * (x - y)| < 1 := by linarith
  exact Set.mem_Ioo.mpr ((abs_lt.mp h6).imp (fun h => by linarith) (fun h => by linarith))

lemma comp_cast_contOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioo (-1) 1))
    (W σ : ℝ) (hW1 : W < 1 / 2) (hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (fun z : ℝ × ℝ => ((f (σ * (z.1 - z.2)) : ℝ) : ℂ))
      (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
  have hφ : Continuous (fun z : ℝ × ℝ => σ * (z.1 - z.2)) := by
    apply Continuous.mul continuous_const
    exact continuous_fst.sub continuous_snd
  have hmaps : Set.MapsTo (fun z : ℝ × ℝ => σ * (z.1 - z.2))
      (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) (Set.Ioo (-1) 1) := by
    intro z hz
    exact arg_mem hW1 hσ hz.1 hz.2
  have h1 : ContinuousOn (fun z : ℝ × ℝ => f (σ * (z.1 - z.2)))
      (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := hf.comp hφ.continuousOn hmaps
  exact Complex.continuous_ofReal.comp_continuousOn h1




/- phase algebra and the kernel difference split -/
lemma pp_qq (R : ℕ) (σ x y : ℝ) : pp R σ x + qq R σ y = 2 * Real.pi * (R : ℝ) * σ * (x - y) := by
  simp [pp, qq]
  ring

lemma phase_eq (R : ℕ) (σ x y : ℝ) :
    Complex.exp (Complex.I * ((pp R σ x + qq R σ y : ℝ) : ℂ))
      = Complex.exp (2 * Real.pi * Complex.I * (((R : ℝ) * (σ * (x - y)) : ℝ) : ℂ)) := by
  rw [pp_qq]
  congr 1
  push_cast
  ring

lemma exp_zero_phase : Complex.exp (Complex.I * ((0 + 0 : ℝ) : ℂ)) = 1 := by
  simp

lemma diff_split (R : ℕ) (σ x y : ℝ) (h : |σ * (x - y)| < 1) :
    Dd R (σ * (x - y)) - Dc R (σ * (x - y)) = t1K R σ x y + t2K σ x y := by
  have h1 := diff_id R (σ * (x - y)) h
  have hA : (Complex.exp (2 * Real.pi * Complex.I * (((R : ℝ) * (σ * (x - y)) : ℝ) : ℂ)) - 1) /
        (2 * Complex.I) * ((gg (σ * (x - y)) : ℝ) : ℂ)
      = Complex.exp (2 * Real.pi * Complex.I * (((R : ℝ) * (σ * (x - y)) : ℝ) : ℂ)) *
          (((gg (σ * (x - y)) : ℝ) : ℂ) / (2 * Complex.I))
        - ((gg (σ * (x - y)) : ℝ) : ℂ) / (2 * Complex.I) := by
    field_simp
  rw [h1, hA]
  simp only [t1K, t2K, GG, exp_zero_phase, one_mul]
  rw [← phase_eq R σ x y]
  ring




/- continuity of the composed kernels on the box -/
lemma GG_contOn {W σ : ℝ} (hW1 : W < 1 / 2) (hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (fun z : ℝ × ℝ => GG σ z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
  have h1 := comp_cast_contOn gg_cont W σ hW1 hσ
  have h2 : ContinuousOn (fun _ : ℝ × ℝ => (2 * Complex.I : ℂ))
      (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := continuousOn_const
  have h3 := ContinuousOn.div h1 h2 (fun z _ => by norm_num)
  exact h3

lemma HH_contOn {W σ : ℝ} (hW1 : W < 1 / 2) (hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (fun z : ℝ × ℝ => HH σ z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
  have h0 : ContinuousOn (fun t : ℝ => - deriv (deriv gg) t) (Set.Ioo (-1) 1) := gg_d2_cont.neg
  have h1 := comp_cast_contOn h0 W σ hW1 hσ
  have h2 : ContinuousOn (fun _ : ℝ × ℝ => (2 * Complex.I : ℂ))
      (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := continuousOn_const
  have h3 := ContinuousOn.div h1 h2 (fun z _ => by norm_num)
  exact h3

/- compactness bounds for gg and its second derivative on |t| ≤ 2 W -/
lemma gg_bound {W : ℝ} (hW1 : W < 1 / 2) : ∃ B : ℝ, ∀ t : ℝ, |t| ≤ 2 * W → |gg t| ≤ B := by
  have hsub : Set.Icc (-(2 * W)) (2 * W) ⊆ Set.Ioo (-1) 1 := by
    intro t ht
    have h2W : 2 * W < 1 := by linarith
    exact Set.mem_Ioo.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn gg (Set.Icc (-(2 * W)) (2 * W)) := gg_cont.mono hsub
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hcont
  refine ⟨C, ?_⟩
  intro t ht
  have hmem : t ∈ Set.Icc (-(2 * W)) (2 * W) := Set.mem_Icc.mpr (abs_le.mp ht)
  have := hC t hmem
  simpa [Real.norm_eq_abs] using this

lemma dd2_bound {W : ℝ} (hW1 : W < 1 / 2) :
    ∃ B : ℝ, ∀ t : ℝ, |t| ≤ 2 * W → |deriv (deriv gg) t| ≤ B := by
  have hsub : Set.Icc (-(2 * W)) (2 * W) ⊆ Set.Ioo (-1) 1 := by
    intro t ht
    have h2W : 2 * W < 1 := by linarith
    exact Set.mem_Ioo.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn (deriv (deriv gg)) (Set.Icc (-(2 * W)) (2 * W)) :=
    gg_d2_cont.mono hsub
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hcont
  refine ⟨C, ?_⟩
  intro t ht
  have hmem : t ∈ Set.Icc (-(2 * W)) (2 * W) := Set.mem_Icc.mpr (abs_le.mp ht)
  have := hC t hmem
  simpa [Real.norm_eq_abs] using this

/- norm formulas -/
lemma norm_GG (σ x y : ℝ) : ‖GG σ x y‖ = |gg (σ * (x - y))| / 2 := by
  simp only [GG, norm_div]
  have e1 : ‖((gg (σ * (x - y)) : ℝ) : ℂ)‖ = |gg (σ * (x - y))| := RCLike.norm_ofReal _
  have e2 : ‖(2 * Complex.I : ℂ)‖ = 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  rw [e1, e2]

lemma norm_HH (σ s t : ℝ) : ‖HH σ s t‖ = |deriv (deriv gg) (σ * (s - t))| / 2 := by
  simp only [HH, norm_div]
  have e1 : ‖((- deriv (deriv gg) (σ * (s - t)) : ℝ) : ℂ)‖
      = |- deriv (deriv gg) (σ * (s - t))| := RCLike.norm_ofReal _
  have e2 : ‖(2 * Complex.I : ℂ)‖ = 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  rw [e1, e2, abs_neg]

/- arguments stay in [-2 W, 2 W] -/
lemma arg_abs_le {W σ x y : ℝ} (hW0 : 0 < W) (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) : |σ * (x - y)| ≤ 2 * W := by
  have hs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have h2 : |x - y| ≤ |x| + |y| := by
    have := abs_sub_le x 0 y
    simpa using this
  have h3 : |x| + |y| ≤ W + W := add_le_add (abs_le_of_mem hx) (abs_le_of_mem hy)
  have h4 : |x - y| ≤ 2 * W := by linarith
  rw [abs_mul, hs, one_mul]
  linarith

lemma arg_abs_le' {W σ x y : ℝ} (hW0 : 0 < W) (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) : |σ * (x + y)| ≤ 2 * W := by
  have hs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have h2 : |x + y| ≤ |x| + |y| := by
    have := abs_sub_le x 0 (-y)
    simpa using this
  have h3 : |x| + |y| ≤ W + W := add_le_add (abs_le_of_mem hx) (abs_le_of_mem hy)
  have h4 : |x + y| ≤ 2 * W := by linarith
  rw [abs_mul, hs, one_mul]
  linarith

/- boundary bounds -/
lemma GG_bd1 {W σ : ℝ} (hW0 : 0 < W) (hσ : σ = 1 ∨ σ = -1) (B : ℝ)
    (hB : ∀ t : ℝ, |t| ≤ 2 * W → |gg t| ≤ B) (y : ℝ) (hy : y ∈ Set.Icc (-W) W) :
    ‖GG σ (-W) y‖ ≤ B / 2 := by
  rw [norm_GG]
  have h : |σ * (-W - y)| ≤ 2 * W := by
    have hy' : -y ∈ Set.Icc (-W) W := Set.mem_Icc.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hx' : -W ∈ Set.Icc (-W) W := Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    have h' := arg_abs_le' hW0 hσ hx' hy'
    rw [← sub_eq_add_neg] at h'
    exact h'
  have := hB _ h
  exact div_le_div_of_nonneg_right this (by norm_num)

lemma GG_bd2 {W σ : ℝ} (hW0 : 0 < W) (hσ : σ = 1 ∨ σ = -1) (B : ℝ)
    (hB : ∀ t : ℝ, |t| ≤ 2 * W → |gg t| ≤ B) (x : ℝ) (hx : x ∈ Set.Icc (-W) W) :
    ‖GG σ x (-W)‖ ≤ B / 2 := by
  rw [norm_GG]
  simp only [sub_neg_eq_add]
  have h : |σ * (x + W)| ≤ 2 * W := by
    have hW : W ∈ Set.Icc (-W) W := Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    have := arg_abs_le' hW0 hσ hx hW
    simpa using this
  have := hB _ h
  exact div_le_div_of_nonneg_right this (by norm_num)




/- rectangle identity from ECRECT -/
lemma GG_rect {W σ : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (hσ : σ = 1 ∨ σ = -1) (x y : ℝ)
    (hx : x ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) :
    GG σ x y = GG σ (-W) y + GG σ x (-W) - GG σ (-W) (-W) + ∫ s in (-W)..x, ∫ t in (-W)..y, HH σ s t := by
  have hrect := SphereLib.Internal.Interval.ExponentialRectangleFormula.main gg gg_smooth W hW0 hW1 σ hσ x hx y hy
  have hcast : ((gg (σ * (x - y)) : ℝ) : ℂ)
      = ((gg (σ * (-W - y)) : ℝ) : ℂ) + ((gg (σ * (x + W)) : ℝ) : ℂ) - ((gg 0 : ℝ) : ℂ)
          + (((∫ s in (-W)..x, ∫ t in (-W)..y, - deriv (deriv gg) (σ * (s - t))) : ℝ) : ℂ) := by
    rw [hrect]
    push_cast
    rfl
  have hInt : (∫ s in (-W)..x, ∫ t in (-W)..y, HH σ s t)
      = (((∫ s in (-W)..x, ∫ t in (-W)..y, - deriv (deriv gg) (σ * (s - t))) : ℝ) : ℂ) / (2 * Complex.I) := by
    have e0 : HH σ = fun s t => ((- deriv (deriv gg) (σ * (s - t)) : ℝ) : ℂ) / (2 * Complex.I) := rfl
    rw [e0]
    have hmul : ∀ s : ℝ, (∫ t in (-W)..y, ((- deriv (deriv gg) (σ * (s - t)) : ℝ) : ℂ) / (2 * Complex.I))
        = (∫ t in (-W)..y, ((- deriv (deriv gg) (σ * (s - t)) : ℝ) : ℂ)) / (2 * Complex.I) := by
      intro s
      simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    conv_lhs => simp only [hmul]
    have hmul2 : (∫ s in (-W)..x, (∫ t in (-W)..y, ((- deriv (deriv gg) (σ * (s - t)) : ℝ) : ℂ)) / (2 * Complex.I))
        = (∫ s in (-W)..x, ∫ t in (-W)..y, ((- deriv (deriv gg) (σ * (s - t)) : ℝ) : ℂ)) / (2 * Complex.I) := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [hmul2]
    congr 1
    simp only [intervalIntegral.integral_ofReal]
  have hyW : GG σ (-W) y = ((gg (σ * (-W - y)) : ℝ) : ℂ) / (2 * Complex.I) := rfl
  have hxW : GG σ x (-W) = ((gg (σ * (x + W)) : ℝ) : ℂ) / (2 * Complex.I) := by
    simp only [GG]
    have e : x - (-W) = x + W := by ring
    rw [e]
  have hg0 : GG σ (-W) (-W) = ((gg 0 : ℝ) : ℂ) / (2 * Complex.I) := by
    simp only [GG]
    have e : σ * (-W - -W) = 0 := by ring
    rw [e]
  simp only [hyW, hxW, hg0]
  rw [hInt]
  simp only [GG]
  rw [hcast]
  simp only [add_div, sub_div]

lemma GG_rect_neg {W σ : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (hσ : σ = 1 ∨ σ = -1) (x y : ℝ)
    (hx : x ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) :
    - GG σ x y = - GG σ (-W) y + (- GG σ x (-W)) - (- GG σ (-W) (-W))
        + ∫ s in (-W)..x, ∫ t in (-W)..y, - HH σ s t := by
  rw [GG_rect hW0 hW1 hσ x y hx hy]
  simp only [intervalIntegral.integral_neg]
  ring

/- continuity of the discrete and continuous kernels -/
lemma continuous_Dd (R : ℕ) (σ : ℝ) : Continuous (fun z : ℝ × ℝ => Dd R (σ * (z.1 - z.2))) := by
  show Continuous (fun z : ℝ × ℝ =>
      ∑ u ∈ Finset.range R, Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * (σ * (z.1 - z.2)) : ℝ)))
  fun_prop

lemma continuous_Dc (R : ℕ) (σ : ℝ) : Continuous (fun z : ℝ × ℝ => Dc R (σ * (z.1 - z.2))) := by
  have hF : Continuous (Function.uncurry
      (fun δ t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((t * δ : ℝ) : ℂ)))) := by
    fun_prop
  have h1 : Continuous (fun δ : ℝ => Dc R δ) := by
    show Continuous (fun δ : ℝ => ∫ t in (0 : ℝ)..(R : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * ((t * δ : ℝ) : ℂ)))
    exact SphereLib.Internal.Interval.ExponentialCellContraction.ExponentialCellContractionProof.winter_param_cont_int hF 0 (R : ℝ)
      (Nat.cast_nonneg R)
  exact Continuous.comp h1 (by fun_prop)

lemma continuous_pp (R : ℕ) (σ : ℝ) : Continuous (pp R σ) := by
  show Continuous (fun x : ℝ => 2 * Real.pi * (R : ℝ) * σ * x)
  fun_prop

lemma continuous_qq (R : ℕ) (σ : ℝ) : Continuous (qq R σ) := by
  show Continuous (fun y : ℝ => -(2 * Real.pi * (R : ℝ) * σ * y))
  fun_prop

lemma continuousOn_t1K {W σ : ℝ} (hW1 : W < 1 / 2) (hσ : σ = 1 ∨ σ = -1) (R : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => t1K R σ z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
  have hp : Continuous (fun z : ℝ × ℝ => Complex.exp (Complex.I * ((pp R σ z.1 + qq R σ z.2 : ℝ) : ℂ))) := by
    show Continuous (fun z : ℝ × ℝ => Complex.exp (Complex.I *
        ((2 * Real.pi * (R : ℝ) * σ * z.1 + -(2 * Real.pi * (R : ℝ) * σ * z.2) : ℝ) : ℂ)))
    fun_prop
  exact ContinuousOn.mul hp.continuousOn (GG_contOn hW1 hσ)

lemma continuousOn_t2K {W σ : ℝ} (hW1 : W < 1 / 2) (hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (fun z : ℝ × ℝ => t2K σ z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
  have h : Continuous (fun _ : ℝ × ℝ => Complex.exp (Complex.I * ((0 + 0 : ℝ) : ℂ))) :=
    continuous_const
  have h2 : ContinuousOn (fun z : ℝ × ℝ => - GG σ z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) :=
    ContinuousOn.neg (GG_contOn hW1 hσ)
  exact ContinuousOn.mul h.continuousOn h2






/- integrability of the kernel pieces on the cell rectangles -/
lemma cell_sub_box {W : ℝ} (hW0 : 0 ≤ W) (m i k : ℕ) (hi : i < m) (hk : k < m) :
    Set.Icc (SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cA W m k)
        (SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cB W m k) ×ˢ
      Set.Icc (SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cA W m i)
        (SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cB W m i)
      ⊆ Set.Icc (-W) W ×ˢ Set.Icc (-W) W := by
  intro z hz
  obtain ⟨hz1, hz2⟩ := Set.mem_prod.mp hz
  refine Set.mem_prod.mpr ⟨?_, ?_⟩
  · exact Set.mem_Icc.mpr
      ⟨by linarith [SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.negW_le_cA hW0 m k, hz1.1],
        by linarith [SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cB_le_W hW0 hk, hz1.2]⟩
  · exact Set.mem_Icc.mpr
      ⟨by linarith [SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.negW_le_cA hW0 m i, hz2.1],
        by linarith [SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cB_le_W hW0 hi, hz2.2]⟩

lemma integrable_cell {W : ℝ} (hW0 : 0 ≤ W) (m : ℕ) (K : ℝ → ℝ → ℂ)
    (hK : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W))
    (i k : Fin m) :
    MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Set.Icc (SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cA W m k.val)
        (SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cB W m k.val) ×ˢ
       Set.Icc (SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cA W m i.val)
        (SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.cB W m i.val))
      MeasureTheory.volume :=
  (hK.mono (cell_sub_box hW0 m i.val k.val i.isLt k.isLt)).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/- per-factor trace bounds via ECTRACE2 -/
lemma t1_trace_bound {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (B : ℝ) (hB : ∀ t : ℝ, |t| ≤ 2 * W → |gg t| ≤ B) (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (dotProduct (star (Matrix.mulVec T z)) (Matrix.mulVec T z)).re ≤ (dotProduct (star z) z).re) :
    ‖(T * cellC W m (t1K R σ)).trace‖ ≤
      2 * W * (B / 2 + B / 2 + ‖GG σ (-W) (-W)‖ + (∫ s in (-W)..W, ∫ t in (-W)..W, ‖HH σ s t‖)) :=
  SphereLib.Internal.Interval.ExponentialTraceExpansion.main W hW0 m (GG σ) (HH σ) (pp R σ) (qq R σ) T (B / 2) (B / 2)
    (GG_contOn hW1 hσ) (HH_contOn hW1 hσ) (continuous_pp R σ) (continuous_qq R σ)
    (fun x hx y hy => GG_rect hW0 hW1 hσ x y hx hy)
    (fun y hy => GG_bd1 hW0 hσ B hB y hy)
    (fun x hx => GG_bd2 hW0 hσ B hB x hx)
    hT

lemma t2_trace_bound {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (B : ℝ) (hB : ∀ t : ℝ, |t| ≤ 2 * W → |gg t| ≤ B) (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (dotProduct (star (Matrix.mulVec T z)) (Matrix.mulVec T z)).re ≤ (dotProduct (star z) z).re) :
    ‖(T * cellC W m (t2K σ)).trace‖ ≤
      2 * W * (B / 2 + B / 2 + ‖GG σ (-W) (-W)‖ + (∫ s in (-W)..W, ∫ t in (-W)..W, ‖HH σ s t‖)) := by
  have h := SphereLib.Internal.Interval.ExponentialTraceExpansion.main W hW0 m
    (fun x y : ℝ => - GG σ x y) (fun s t : ℝ => - HH σ s t) (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ))
    T (B / 2) (B / 2)
    (ContinuousOn.neg (GG_contOn hW1 hσ)) (ContinuousOn.neg (HH_contOn hW1 hσ))
    continuous_const continuous_const
    (fun x hx y hy => GG_rect_neg hW0 hW1 hσ x y hx hy)
    (fun y hy => by
      have := GG_bd1 hW0 hσ B hB y hy
      simpa using this)
    (fun x hx => by
      have := GG_bd2 hW0 hσ B hB x hx
      simpa using this)
    hT
  simp only [norm_neg] at h
  exact h

/- trace of the difference of one factor pair, via trace_sum4 -/
lemma diff_trace_bound {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (B : ℝ) (hB : ∀ t : ℝ, |t| ≤ 2 * W → |gg t| ≤ B) (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (dotProduct (star (Matrix.mulVec T z)) (Matrix.mulVec T z)).re ≤ (dotProduct (star z) z).re) :
    ‖(T * (cellC W m (fun x y => Dd R (σ * (x - y)))
        - cellC W m (fun x y => Dc R (σ * (x - y))))).trace‖ ≤
      2 * (2 * W * (B / 2 + B / 2 + ‖GG σ (-W) (-W)‖ + (∫ s in (-W)..W, ∫ t in (-W)..W, ‖HH σ s t‖))) := by
  have hsplit : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
      (fun x y => Dd R (σ * (x - y))) x y
        = (fun x y => Dc R (σ * (x - y))) x y + t1K R σ x y + t2K σ x y + (fun _ _ => (0 : ℂ)) x y := by
    intro x hx y hy
    have hdiff := diff_split R σ x y (abs_lt.mpr (Set.mem_Ioo.mp (arg_mem hW1 hσ hx hy)))
    have e0 : (fun _ _ => (0 : ℂ)) x y = (0 : ℂ) := rfl
    rw [e0, add_zero]
    have e1 : (fun x y => Dc R (σ * (x - y))) x y + t1K R σ x y + t2K σ x y
        = (fun x y => Dc R (σ * (x - y))) x y + (t1K R σ x y + t2K σ x y) := by ring
    rw [e1, ← hdiff]
    ring
  have hsum := SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.trace_sum4 (le_of_lt hW0) T
    (fun x y => Dd R (σ * (x - y))) (fun x y => Dc R (σ * (x - y))) (t1K R σ) (t2K σ) (fun _ _ => (0 : ℂ))
    hsplit
    (fun i k => integrable_cell (le_of_lt hW0) m (fun x y => Dd R (σ * (x - y)))
      ((continuous_Dd R σ).continuousOn.mono (Set.subset_univ _)) i k)
    (fun i k => integrable_cell (le_of_lt hW0) m (fun x y => Dc R (σ * (x - y)))
      ((continuous_Dc R σ).continuousOn.mono (Set.subset_univ _)) i k)
    (fun i k => integrable_cell (le_of_lt hW0) m (t1K R σ) (continuousOn_t1K hW1 hσ R) i k)
    (fun i k => integrable_cell (le_of_lt hW0) m (t2K σ) (continuousOn_t2K hW1 hσ) i k)
    (fun i k => integrable_cell (le_of_lt hW0) m (fun _ _ => (0 : ℂ)) continuousOn_const i k)
  have hzero : (T * cellC W m (fun _ _ => (0 : ℂ))).trace = 0 := by
    have e : cellC W m (fun _ _ => (0 : ℂ)) = 0 := by
      ext i j
      simp [cellC, SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.Cm_apply]
    rw [e, Matrix.mul_zero, Matrix.trace_zero]
  have hsub : (T * (cellC W m (fun x y => Dd R (σ * (x - y)))
        - cellC W m (fun x y => Dc R (σ * (x - y))))).trace
      = (T * cellC W m (fun x y => Dd R (σ * (x - y)))).trace
        - (T * cellC W m (fun x y => Dc R (σ * (x - y)))).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  have key : (T * cellC W m (fun x y => Dd R (σ * (x - y)))).trace
        - (T * cellC W m (fun x y => Dc R (σ * (x - y)))).trace
      = (T * cellC W m (t1K R σ)).trace + (T * cellC W m (t2K σ)).trace := by
    have hsum' : (T * cellC W m (fun x y => Dd R (σ * (x - y)))).trace
        = (T * cellC W m (fun x y => Dc R (σ * (x - y)))).trace + (T * cellC W m (t1K R σ)).trace
          + (T * cellC W m (t2K σ)).trace + (T * cellC W m (fun _ _ => (0 : ℂ))).trace := hsum
    rw [hzero] at hsum'
    rw [hsum']
    ring
  rw [hsub, key]
  refine le_trans (norm_add_le _ _) ?_
  have n1 := t1_trace_bound hW0 hW1 m R σ hσ B hB T hT
  have n2 := t2_trace_bound hW0 hW1 m σ hσ B hB T hT
  linarith [add_le_add n1 n2]






/- abbreviations for the per-factor bounds -/
noncomputable def Qb (W B σ : ℝ) : ℝ :=
  2 * (2 * W * (B / 2 + B / 2 + ‖GG σ (-W) (-W)‖ + (∫ s in (-W)..W, ∫ t in (-W)..W, ‖HH σ s t‖)))

/- the alternating word product -/
lemma word_prod {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) :
    ∀ n : ℕ, (List.ofFn (fun j : Fin (2 * n) => if Even j.val then X else Y)).prod = (X * Y) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (if Even (((0 : Fin ((2 * n + 1) + 1))).val) then X else Y) = X := by simp
    have h1 : (if Even (((0 : Fin (2 * n + 1)).succ).val) then X else Y) = Y := by simp
    have h2 : (List.ofFn (fun k : Fin (2 * n) => if Even (((k : Fin (2 * n)).succ).succ).val then X else Y))
        = List.ofFn (fun j : Fin (2 * n) => if Even j.val then X else Y) := by
      congr 1
      funext k
      have e : (((k : Fin (2 * n)).succ).succ).val = k.val + 2 := by simp
      have e2 : Even (k.val + 2) ↔ Even k.val := by
        simp only [Nat.even_iff]
        omega
      rw [e]
      simp only [e2]
    show (List.ofFn (fun j : Fin ((2 * n + 1) + 1) => if Even j.val then X else Y)).prod = (X * Y) ^ (n + 1)
    rw [List.ofFn_succ, List.prod_cons, h0]
    show X * (List.ofFn (fun i : Fin (2 * n + 1) =>
      if Even (((i : Fin (2 * n + 1)).succ : Fin (2 * n + 2)).val) then X else Y)).prod = _
    rw [List.ofFn_succ, List.prod_cons, h1, h2, ih]
    rw [pow_succ', mul_assoc]

/- contractions (ECCONTR2) -/
lemma contr_dd {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ z : Fin m → ℂ,
      (dotProduct (star (Matrix.mulVec (cellC W m (fun x y => Dd R (σ * (x - y)))) z))
          (Matrix.mulVec (cellC W m (fun x y => Dd R (σ * (x - y)))) z)).re
        ≤ (dotProduct (star z) z).re :=
  fun z => (SphereLib.Internal.Interval.ExponentialCellContraction.main W hW0 hW1 m R σ hσ z).1

lemma contr_dc {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ z : Fin m → ℂ,
      (dotProduct (star (Matrix.mulVec (cellC W m (fun x y => Dc R (σ * (x - y)))) z))
          (Matrix.mulVec (cellC W m (fun x y => Dc R (σ * (x - y)))) z)).re
        ≤ (dotProduct (star z) z).re :=
  fun z => (SphereLib.Internal.Interval.ExponentialCellContraction.main W hW0 hW1 m R σ hσ z).2

lemma contr_dd_neg {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ) :
    ∀ z : Fin m → ℂ,
      (dotProduct (star (Matrix.mulVec (cellC W m (fun x y => Dd R (y - x))) z))
          (Matrix.mulVec (cellC W m (fun x y => Dd R (y - x))) z)).re
        ≤ (dotProduct (star z) z).re := by
  have h := contr_dd hW0 hW1 m R (-1) (Or.inr rfl)
  have hk : (fun x y : ℝ => Dd R ((-1 : ℝ) * (x - y))) = (fun x y : ℝ => Dd R (y - x)) := by
    funext x y
    congr 1
    ring
  rw [hk] at h
  exact h

lemma contr_dd_pos {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ) :
    ∀ z : Fin m → ℂ,
      (dotProduct (star (Matrix.mulVec (cellC W m (fun x y => Dd R (x - y))) z))
          (Matrix.mulVec (cellC W m (fun x y => Dd R (x - y))) z)).re
        ≤ (dotProduct (star z) z).re := by
  have h := contr_dd hW0 hW1 m R 1 (Or.inl rfl)
  have hk : (fun x y : ℝ => Dd R ((1 : ℝ) * (x - y))) = (fun x y : ℝ => Dd R (x - y)) := by
    funext x y
    simp
  rw [hk] at h
  exact h

lemma contr_dc_neg {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ) :
    ∀ z : Fin m → ℂ,
      (dotProduct (star (Matrix.mulVec (cellC W m (fun x y => Dc R (y - x))) z))
          (Matrix.mulVec (cellC W m (fun x y => Dc R (y - x))) z)).re
        ≤ (dotProduct (star z) z).re := by
  have h := contr_dc hW0 hW1 m R (-1) (Or.inr rfl)
  have hk : (fun x y : ℝ => Dc R ((-1 : ℝ) * (x - y))) = (fun x y : ℝ => Dc R (y - x)) := by
    funext x y
    congr 1
    ring
  rw [hk] at h
  exact h

lemma contr_dc_pos {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ) :
    ∀ z : Fin m → ℂ,
      (dotProduct (star (Matrix.mulVec (cellC W m (fun x y => Dc R (x - y))) z))
          (Matrix.mulVec (cellC W m (fun x y => Dc R (x - y))) z)).re
        ≤ (dotProduct (star z) z).re := by
  have h := contr_dc hW0 hW1 m R 1 (Or.inl rfl)
  have hk : (fun x y : ℝ => Dc R ((1 : ℝ) * (x - y))) = (fun x y : ℝ => Dc R (x - y)) := by
    funext x y
    simp
  rw [hk] at h
  exact h






/- the domain of the cyclic integrals -/
noncomputable def boxD (W : ℝ) (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
    (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W))

/- continuity of the kernels in the (x, y) variables -/
lemma continuous_A (R : ℕ) : Continuous (fun p : ℝ × ℝ => Dd R (p.2 - p.1)) := by
  have h := continuous_Dd R (-1)
  convert h using 1
  funext z
  congr 1
  ring

lemma continuous_B (R : ℕ) : Continuous (fun p : ℝ × ℝ => Dd R (p.1 - p.2)) := by
  have h := continuous_Dd R 1
  convert h using 1
  funext z
  congr 1
  ring

lemma continuous_Ac (R : ℕ) : Continuous (fun p : ℝ × ℝ => Dc R (p.2 - p.1)) := by
  have h := continuous_Dc R (-1)
  convert h using 1
  funext z
  congr 1
  ring

lemma continuous_Bc (R : ℕ) : Continuous (fun p : ℝ × ℝ => Dc R (p.1 - p.2)) := by
  have h := continuous_Dc R 1
  convert h using 1
  funext z
  congr 1
  ring

/- per-position difference bounds in the y-x and x-y forms -/
lemma factor_bound_neg {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ)
    (B : ℝ) (hB : ∀ t : ℝ, |t| ≤ 2 * W → |gg t| ≤ B) (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ,
      (dotProduct (star (Matrix.mulVec T z)) (Matrix.mulVec T z)).re ≤ (dotProduct (star z) z).re) :
    ‖(T * (cellC W m (fun x y => Dd R (y - x)) - cellC W m (fun x y => Dc R (y - x)))).trace‖
      ≤ Qb W B (-1) := by
  have h := diff_trace_bound hW0 hW1 m R (-1) (Or.inr rfl) B hB T hT
  have hkD : (fun x y : ℝ => Dd R ((-1 : ℝ) * (x - y))) = (fun x y : ℝ => Dd R (y - x)) := by
    funext x y; congr 1; ring
  have hkC : (fun x y : ℝ => Dc R ((-1 : ℝ) * (x - y))) = (fun x y : ℝ => Dc R (y - x)) := by
    funext x y; congr 1; ring
  rw [hkD, hkC] at h
  exact h

lemma factor_bound_pos {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (m R : ℕ)
    (B : ℝ) (hB : ∀ t : ℝ, |t| ≤ 2 * W → |gg t| ≤ B) (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ,
      (dotProduct (star (Matrix.mulVec T z)) (Matrix.mulVec T z)).re ≤ (dotProduct (star z) z).re) :
    ‖(T * (cellC W m (fun x y => Dd R (x - y)) - cellC W m (fun x y => Dc R (x - y)))).trace‖
      ≤ Qb W B 1 := by
  have h := diff_trace_bound hW0 hW1 m R 1 (Or.inl rfl) B hB T hT
  have hkD : (fun x y : ℝ => Dd R ((1 : ℝ) * (x - y))) = (fun x y : ℝ => Dd R (x - y)) := by
    funext x y; simp
  have hkC : (fun x y : ℝ => Dc R ((1 : ℝ) * (x - y))) = (fun x y : ℝ => Dc R (x - y)) := by
    funext x y; simp
  rw [hkD, hkC] at h
  exact h

/- the 2n-factor telescoping (ECTEL2) -/
lemma tel_bound {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1 / 2) (n m R₁ R₂ : ℕ)
    (B : ℝ) (hB : ∀ t : ℝ, |t| ≤ 2 * W → |gg t| ≤ B) :
    ‖((cellC W m (fun x y => Dd R₁ (y - x)) * cellC W m (fun x y => Dd R₂ (x - y))) ^ n).trace
      - ((cellC W m (fun x y => Dc R₁ (y - x)) * cellC W m (fun x y => Dc R₂ (x - y))) ^ n).trace‖ ≤
      (2 * n : ℕ) * max (Qb W B (-1)) (Qb W B 1) := by
  set X1 : Matrix (Fin m) (Fin m) ℂ := cellC W m (fun x y => Dd R₁ (y - x))
  set Y2 : Matrix (Fin m) (Fin m) ℂ := cellC W m (fun x y => Dd R₂ (x - y))
  set X1c : Matrix (Fin m) (Fin m) ℂ := cellC W m (fun x y => Dc R₁ (y - x))
  set Y2c : Matrix (Fin m) (Fin m) ℂ := cellC W m (fun x y => Dc R₂ (x - y))
  have cA : ∀ j : Fin (2 * n),
      ∀ z : Fin m → ℂ,
        (dotProduct (star (Matrix.mulVec (if Even j.val then X1 else Y2) z))
          (Matrix.mulVec (if Even j.val then X1 else Y2) z)).re
        ≤ (dotProduct (star z) z).re := by
    intro j z
    by_cases h : Even j.val
    · rw [if_pos h]
      exact contr_dd_neg hW0 hW1 m R₁ z
    · rw [if_neg h]
      exact contr_dd_pos hW0 hW1 m R₂ z
  have cB : ∀ j : Fin (2 * n),
      ∀ z : Fin m → ℂ,
        (dotProduct (star (Matrix.mulVec (if Even j.val then X1c else Y2c) z))
          (Matrix.mulVec (if Even j.val then X1c else Y2c) z)).re
        ≤ (dotProduct (star z) z).re := by
    intro j z
    by_cases h : Even j.val
    · rw [if_pos h]
      exact contr_dc_neg hW0 hW1 m R₁ z
    · rw [if_neg h]
      exact contr_dc_pos hW0 hW1 m R₂ z
  have dAB : ∀ j : Fin (2 * n), ∀ T : Matrix (Fin m) (Fin m) ℂ,
      (∀ z : Fin m → ℂ,
        (dotProduct (star (Matrix.mulVec T z)) (Matrix.mulVec T z)).re ≤ (dotProduct (star z) z).re) →
      ‖(T * ((if Even j.val then X1 else Y2) - (if Even j.val then X1c else Y2c))).trace‖
        ≤ max (Qb W B (-1)) (Qb W B 1) := by
    intro j T hT
    by_cases h : Even j.val
    · rw [if_pos h, if_pos h]
      exact le_trans (factor_bound_neg hW0 hW1 m R₁ B hB T hT) (le_max_left _ _)
    · rw [if_neg h, if_neg h]
      exact le_trans (factor_bound_pos hW0 hW1 m R₂ B hB T hT) (le_max_right _ _)
  have htel := SphereLib.Internal.Interval.ContractionTraceTelescoping.main m (2 * n) (max (Qb W B (-1)) (Qb W B 1))
    (fun j : Fin (2 * n) => if Even j.val then X1 else Y2)
    (fun j : Fin (2 * n) => if Even j.val then X1c else Y2c)
    cA cB dAB
  have p1 := word_prod X1 Y2 n
  have p2 := word_prod X1c Y2c n
  rw [p1, p2] at htel
  exact htel

/- cell-discretization limits (ECCELL + ECFD2 + ECFC) -/
lemma lim_disc {W : ℝ} (hW0 : 0 < W) (n : ℕ) (hn : 1 ≤ n) (R₁ R₂ : ℕ) :
    Filter.Tendsto
      (fun m : ℕ => ((cellC W m (fun x y => Dd R₁ (y - x)) * cellC W m (fun x y => Dd R₂ (x - y))) ^ n).trace)
      Filter.atTop
      (nhds (∫ w in boxD W n, ∏ i : Fin n, Dd R₁ (w.1 i - w.2 ((finRotate n).symm i)) * Dd R₂ (w.1 i - w.2 i))) :=
  SphereLib.Internal.Interval.ExponentialCellTraceFormula.main W hW0 n hn
    (fun x y : ℝ => Dd R₁ (y - x)) (fun x y : ℝ => Dd R₂ (x - y))
    (continuous_A R₁) (continuous_B R₂)

lemma lim_cont {W : ℝ} (hW0 : 0 < W) (n : ℕ) (hn : 1 ≤ n) (R₁ R₂ : ℕ) :
    Filter.Tendsto
      (fun m : ℕ => ((cellC W m (fun x y => Dc R₁ (y - x)) * cellC W m (fun x y => Dc R₂ (x - y))) ^ n).trace)
      Filter.atTop
      (nhds ((SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂) : ℝ) : ℂ)) := by
  have hcell : Filter.Tendsto
      (fun m : ℕ => ((cellC W m (fun x y => Dc R₁ (y - x)) * cellC W m (fun x y => Dc R₂ (x - y))) ^ n).trace)
      Filter.atTop
      (nhds (∫ w in boxD W n, ∏ i : Fin n, Dc R₁ (w.1 i - w.2 ((finRotate n).symm i)) * Dc R₂ (w.1 i - w.2 i))) :=
    SphereLib.Internal.Interval.ExponentialCellTraceFormula.main W hW0 n hn
      (fun x y : ℝ => Dc R₁ (y - x)) (fun x y : ℝ => Dc R₂ (x - y))
      (continuous_Ac R₁) (continuous_Bc R₂)
  have hfc : ((SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂) : ℝ) : ℂ)
      = (∫ w in boxD W n, ∏ i : Fin n, Dc R₁ (w.1 i - w.2 ((finRotate n).symm i)) * Dc R₂ (w.1 i - w.2 i)) :=
    SphereLib.Internal.Interval.ExponentialFrequencyCorrelation.main W n R₁ R₂ hW0 hn
  rw [hfc]
  exact hcell





theorem main : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 1 ≤ n → ∃ Q : ℝ, ∀ R₁ R₂ : ℕ,
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  |((H * H.transpose) ^ n).trace -
      SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤ Q := by
  intro W hW0 hW1 n hn
  obtain ⟨B, hB⟩ := gg_bound hW1
  refine ⟨((2 * n : ℕ) : ℝ) * max (Qb W B (-1)) (Qb W B 1), ?_⟩
  intro R₁ R₂
  intro k H
  have htel : ∀ m : ℕ,
      ‖((cellC W m (fun x y => Dd R₁ (y - x)) * cellC W m (fun x y => Dd R₂ (x - y))) ^ n).trace
        - ((cellC W m (fun x y => Dc R₁ (y - x)) * cellC W m (fun x y => Dc R₂ (x - y))) ^ n).trace‖ ≤
      ((2 * n : ℕ) : ℝ) * max (Qb W B (-1)) (Qb W B 1) := by
    intro m
    exact tel_bound hW0 hW1 n m R₁ R₂ B hB
  have lim1 : Filter.Tendsto
      (fun m : ℕ => ((cellC W m (fun x y => Dd R₁ (y - x)) * cellC W m (fun x y => Dd R₂ (x - y))) ^ n).trace)
      Filter.atTop (nhds ((((H * H.transpose) ^ n).trace : ℝ) : ℂ)) := by
    have hfd : ((((H * H.transpose) ^ n).trace : ℝ) : ℂ)
        = (∫ w in boxD W n, ∏ i : Fin n, Dd R₁ (w.1 i - w.2 ((finRotate n).symm i)) * Dd R₂ (w.1 i - w.2 i)) :=
      SphereLib.Internal.Interval.ExponentialFrequencyDifference.main W n R₁ R₂ hn (le_of_lt hW0)
    rw [hfd]
    exact lim_disc hW0 n hn R₁ R₂
  have lim2 : Filter.Tendsto
      (fun m : ℕ => ((cellC W m (fun x y => Dc R₁ (y - x)) * cellC W m (fun x y => Dc R₂ (x - y))) ^ n).trace)
      Filter.atTop (nhds ((SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂) : ℝ) : ℂ)) :=
    lim_cont hW0 n hn R₁ R₂
  have hmain : ‖((((H * H.transpose) ^ n).trace : ℝ) : ℂ)
      - ((SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂) : ℝ) : ℂ)‖
      ≤ ((2 * n : ℕ) : ℝ) * max (Qb W B (-1)) (Qb W B 1) := by
    refine le_of_tendsto_of_tendsto (β := ℕ) (b := Filter.atTop)
        (f := fun m : ℕ =>
          ‖((cellC W m (fun x y => Dd R₁ (y - x)) * cellC W m (fun x y => Dd R₂ (x - y))) ^ n).trace
            - ((cellC W m (fun x y => Dc R₁ (y - x)) * cellC W m (fun x y => Dc R₂ (x - y))) ^ n).trace‖)
        (g := fun _ : ℕ => ((2 * n : ℕ) : ℝ) * max (Qb W B (-1)) (Qb W B 1)) ?_ ?_ ?_
    · exact (lim1.sub lim2).norm
    · exact tendsto_const_nhds
    · exact Filter.Eventually.of_forall htel
  have hre : |((H * H.transpose) ^ n).trace
        - SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)|
      = ‖((((H * H.transpose) ^ n).trace : ℝ) : ℂ)
          - ((SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂) : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub]
    exact (RCLike.norm_ofReal _).symm
  rw [hre]
  exact hmain



end SphereLib.Internal.Interval.EdgeKernelLogLaw.EdgeKernelLogarithmicAsymptotic
