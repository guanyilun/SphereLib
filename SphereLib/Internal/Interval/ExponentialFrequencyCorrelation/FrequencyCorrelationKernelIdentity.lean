import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.EdgeKernelOscillatorySum

/-! leaf ECFC_whole of blueprint ECFC -/

namespace SphereLib.Internal.Interval.ExponentialFrequencyCorrelation.FrequencyCorrelationKernelIdentity

-- Stage 1: helper definitions and exponential algebra.

noncomputable def ecfcE : ℝ → ℝ → ℂ :=
  fun τ δ => Complex.exp (2 * Real.pi * Complex.I * ((τ * δ : ℝ) : ℂ))

noncomputable def ecfcD : ℕ → ℝ → ℂ :=
  fun R δ => ∫ t in (0 : ℝ)..(R : ℝ), ecfcE t δ

noncomputable def ecfcKap (W c : ℝ) : ℝ :=
  if c = 0 then 2 * W else Real.sin (2 * Real.pi * W * c) / (Real.pi * c)

theorem ecfcE_symm (τ δ : ℝ) : ecfcE τ δ = ecfcE δ τ := by
  simp only [ecfcE, mul_comm τ δ]

theorem ecfcE_add (τ₁ τ₂ δ : ℝ) : ecfcE τ₁ δ * ecfcE τ₂ δ = ecfcE (τ₁ + τ₂) δ := by
  simp only [ecfcE]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ecfcE_neg (τ δ : ℝ) : ecfcE τ (-δ) = ecfcE (-τ) δ := by
  simp only [ecfcE]
  congr 1
  push_cast
  ring

theorem ecfcE_sub (τ a b : ℝ) : ecfcE τ (a - b) = ecfcE τ a * ecfcE τ (-b) := by
  simp only [ecfcE]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ecfcE_norm (τ δ : ℝ) : ‖ecfcE τ δ‖ = 1 := by
  have harg : (2 * Real.pi * Complex.I * ((τ * δ : ℝ) : ℂ)) = (((2 * Real.pi * τ * δ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [ecfcE, harg, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

theorem ecfcKap_even (W c : ℝ) : ecfcKap W (-c) = ecfcKap W c := by
  by_cases hc : c = 0
  · subst c
    simp [ecfcKap]
  have hc' : -c ≠ 0 := neg_ne_zero.mpr hc
  rw [ecfcKap, ecfcKap, if_neg hc', if_neg hc]
  have h1 : 2 * Real.pi * W * -c = -(2 * Real.pi * W * c) := by ring
  have h2 : Real.pi * -c = -(Real.pi * c) := by ring
  rw [h1, h2, Real.sin_neg, neg_div_neg_eq]

-- Stage 2: band integral and D as set integral.

theorem ecfc_band (W c : ℝ) (hW : 0 ≤ W) :
    ∫ x in Set.Ioo (-W) W, ecfcE x c = ((ecfcKap W c : ℝ) : ℂ) := by
  have hle : -W ≤ W := by linarith
  have h1 : (∫ x in (-W)..W, ecfcE x c) = ∫ x in Set.Ioo (-W) W, ecfcE x c := by
    rw [intervalIntegral.integral_of_le hle]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  rw [← h1]
  have h2 : (fun x : ℝ => ecfcE x c) =
      (fun x : ℝ => Complex.exp (((2 * Real.pi * c : ℝ) : ℂ) * Complex.I * (x : ℂ))) := by
    funext x
    simp only [ecfcE]
    congr 1
    push_cast
    ring
  rw [h2]
  exact SphereLib.Internal.Interval.EdgeKernelOscillatorySum.ec_band_integral W c

theorem ecfcD_eq (R : ℕ) (δ : ℝ) :
    ecfcD R δ = ∫ t in Set.Ioo 0 (R : ℝ), ecfcE t δ := by
  rw [ecfcD, intervalIntegral.integral_of_le (Nat.cast_nonneg R)]
  exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm

-- Stage 3: product of integrals = integral of product over a product of pi boxes.

theorem ecfc_prod_split {n : ℕ} (s t : Set ℝ) (f g : Fin n → ℝ → ℂ) :
    (∏ i : Fin n, ∫ x in s, f i x) * (∏ i : Fin n, ∫ y in t, g i y) =
      ∫ w in (Set.pi Set.univ (fun _ : Fin n => s)) ×ˢ (Set.pi Set.univ (fun _ : Fin n => t)),
        (∏ i : Fin n, f i (w.1 i)) * (∏ i : Fin n, g i (w.2 i)) := by
  have hmeas : (MeasureTheory.Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict s)).prod
        (MeasureTheory.Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict t)) =
      MeasureTheory.volume.restrict
      ((Set.pi Set.univ (fun _ : Fin n => s)) ×ˢ (Set.pi Set.univ (fun _ : Fin n => t))) := by
    rw [SphereLib.Analysis.Internal.CyclicTelescoping.Proof.piRestrict_box,
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.piRestrict_box,
      MeasureTheory.Measure.prod_restrict]
    rfl
  have hA : (∏ i : Fin n, ∫ x in s, f i x) =
      ∫ x : Fin n → ℝ, (∏ i : Fin n, f i (x i))
        ∂(MeasureTheory.Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict s)) :=
    (MeasureTheory.integral_fintype_prod_eq_prod (fun i : Fin n => f i)).symm
  have hB : (∏ i : Fin n, ∫ y in t, g i y) =
      ∫ y : Fin n → ℝ, (∏ i : Fin n, g i (y i))
        ∂(MeasureTheory.Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict t)) :=
    (MeasureTheory.integral_fintype_prod_eq_prod (fun i : Fin n => g i)).symm
  rw [hA, hB, ← MeasureTheory.integral_prod_mul, ← hmeas]

-- Stage 4: the two time-expanded kernels.

noncomputable def ecfcKT {n : ℕ} (p q : (Fin n → ℝ) × (Fin n → ℝ)) : ℂ :=
  (∏ i : Fin n, ecfcE (q.1 i) (p.1 (finRotate n i) - p.2 i)) *
    (∏ i : Fin n, ecfcE (q.2 i) (p.1 i - p.2 i))

noncomputable def ecfcKF {n : ℕ} (p q : (Fin n → ℝ) × (Fin n → ℝ)) : ℂ :=
  (∏ i : Fin n, ecfcE (p.1 i) (q.1 ((finRotate n).symm i) + q.2 i)) *
    (∏ i : Fin n, ecfcE (p.2 i) (-(q.1 i + q.2 i)))

theorem ecfcKT_eq {n : ℕ} (p q : (Fin n → ℝ) × (Fin n → ℝ)) :
    ecfcKT p q = ecfcKF p q := by
  have h1 : (∏ i : Fin n, ecfcE (q.1 i) (p.1 (finRotate n i) - p.2 i)) =
      (∏ i : Fin n, ecfcE (q.1 i) (p.1 (finRotate n i)) * ecfcE (q.1 i) (- p.2 i)) :=
    Finset.prod_congr rfl (fun i _ => ecfcE_sub (q.1 i) (p.1 (finRotate n i)) (p.2 i))
  have h2 : (∏ i : Fin n, ecfcE (q.2 i) (p.1 i - p.2 i)) =
      (∏ i : Fin n, ecfcE (q.2 i) (p.1 i) * ecfcE (q.2 i) (- p.2 i)) :=
    Finset.prod_congr rfl (fun i _ => ecfcE_sub (q.2 i) (p.1 i) (p.2 i))
  rw [ecfcKT, h1, h2, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [show ((∏ i : Fin n, ecfcE (q.1 i) (p.1 (finRotate n i))) * ∏ i : Fin n, ecfcE (q.1 i) (- p.2 i)) *
      ((∏ i : Fin n, ecfcE (q.2 i) (p.1 i)) * ∏ i : Fin n, ecfcE (q.2 i) (- p.2 i)) =
      ((∏ i : Fin n, ecfcE (q.1 i) (p.1 (finRotate n i))) * ∏ i : Fin n, ecfcE (q.2 i) (p.1 i)) *
      ((∏ i : Fin n, ecfcE (q.1 i) (- p.2 i)) * ∏ i : Fin n, ecfcE (q.2 i) (- p.2 i)) by ring]
  have h3 : (∏ i : Fin n, ecfcE (q.1 i) (p.1 (finRotate n i))) =
      (∏ i : Fin n, ecfcE (q.1 ((finRotate n).symm i)) (p.1 i)) := by
    simpa only [Equiv.symm_apply_apply] using
      Equiv.prod_comp (finRotate n)
        (fun i : Fin n => ecfcE (q.1 ((finRotate n).symm i)) (p.1 i))
  have h4 : (∏ i : Fin n, ecfcE (q.1 ((finRotate n).symm i)) (p.1 i) *
      ecfcE (q.2 i) (p.1 i)) =
      (∏ i : Fin n, ecfcE (q.1 ((finRotate n).symm i) + q.2 i) (p.1 i)) :=
    Finset.prod_congr rfl (fun i _ => ecfcE_add (q.1 ((finRotate n).symm i)) (q.2 i) (p.1 i))
  have h5 : (∏ i : Fin n, ecfcE (q.1 i) (- p.2 i) * ecfcE (q.2 i) (- p.2 i)) =
      (∏ i : Fin n, ecfcE (q.1 i + q.2 i) (- p.2 i)) :=
    Finset.prod_congr rfl (fun i _ => ecfcE_add (q.1 i) (q.2 i) (- p.2 i))
  have h6 : (∏ i : Fin n, ecfcE (q.1 i + q.2 i) (- p.2 i)) =
      (∏ i : Fin n, ecfcE (p.2 i) (-(q.1 i + q.2 i))) :=
    Finset.prod_congr rfl (fun i _ => by
      rw [ecfcE_neg, ecfcE_symm])
  have h7 : (∏ i : Fin n, ecfcE (q.1 ((finRotate n).symm i) + q.2 i) (p.1 i)) =
      (∏ i : Fin n, ecfcE (p.1 i) (q.1 ((finRotate n).symm i) + q.2 i)) :=
    Finset.prod_congr rfl (fun i _ => ecfcE_symm _ _)
  rw [h3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, h4, h5, h6, h7, ecfcKF]

-- Stage 5: continuity / norm bound / ofReal products.

theorem ecfcKT_cont {n : ℕ} :
    Continuous (Function.uncurry fun (p q : (Fin n → ℝ) × (Fin n → ℝ)) => ecfcKT p q) := by
  apply Continuous.mul
  · refine continuous_finsetProd Finset.univ (fun i _ => ?_)
    simp only [ecfcE]
    fun_prop
  · refine continuous_finsetProd Finset.univ (fun i _ => ?_)
    simp only [ecfcE]
    fun_prop

theorem ecfcKT_norm {n : ℕ} (p q : (Fin n → ℝ) × (Fin n → ℝ)) : ‖ecfcKT p q‖ ≤ 1 := by
  rw [ecfcKT, Complex.norm_mul]
  have hA : ‖∏ i : Fin n, ecfcE (q.1 i) (p.1 (finRotate n i) - p.2 i)‖ ≤ 1 := by
    refine (Finset.norm_prod_le _ _).trans_eq ?_
    simp only [ecfcE_norm, Finset.prod_const_one]
  have hB : ‖∏ i : Fin n, ecfcE (q.2 i) (p.1 i - p.2 i)‖ ≤ 1 := by
    refine (Finset.norm_prod_le _ _).trans_eq ?_
    simp only [ecfcE_norm, Finset.prod_const_one]
  nlinarith [norm_nonneg (∏ i : Fin n, ecfcE (q.1 i) (p.1 (finRotate n i) - p.2 i)),
    norm_nonneg (∏ i : Fin n, ecfcE (q.2 i) (p.1 i - p.2 i))]

theorem ecfc_ofReal_prod {n : ℕ} (f : Fin n → ℝ) :
    (∏ i : Fin n, ((f i : ℝ) : ℂ)) = (((∏ i : Fin n, f i : ℝ)) : ℂ) :=
  (RCLike.ofReal_prod Finset.univ f).symm

-- Stage 6: the Fubini exchange.

theorem ecfc_exchange (W : ℝ) (hW : 0 < W) (n M N : ℕ) :
    ∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
        (∏ i : Fin n, ecfcD M (p.1 i - p.2 ((finRotate n).symm i)) * ecfcD N (p.1 i - p.2 i)) =
    ((∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
             (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
        (∏ i : Fin n, ecfcKap W (q.1 i + q.2 i) * ecfcKap W (q.1 i + q.2 (finRotate n i))) : ℝ) : ℂ) := by
  have hreindex (x y : Fin n → ℝ) :
      (∏ i : Fin n, ecfcD M (x i - y ((finRotate n).symm i))) =
        (∏ i : Fin n, ecfcD M (x (finRotate n i) - y i)) := by
    simpa only [Equiv.apply_symm_apply] using
      Equiv.prod_comp (finRotate n).symm
        (fun i : Fin n => ecfcD M (x (finRotate n i) - y i))
  have hsplit (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      (∏ i : Fin n, ecfcD M (p.1 i - p.2 ((finRotate n).symm i)) * ecfcD N (p.1 i - p.2 i)) =
        ((∏ i : Fin n, ecfcD M (p.1 (finRotate n i) - p.2 i)) *
          (∏ i : Fin n, ecfcD N (p.1 i - p.2 i))) := by
    rw [Finset.prod_mul_distrib, hreindex]
  have htime (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      ((∏ i : Fin n, ecfcD M (p.1 (finRotate n i) - p.2 i)) *
        (∏ i : Fin n, ecfcD N (p.1 i - p.2 i))) =
        ∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
                (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))), ecfcKT p q := by
    have hM : (∏ i : Fin n, ecfcD M (p.1 (finRotate n i) - p.2 i)) =
        (∏ i : Fin n, ∫ x in Set.Ioo 0 (M : ℝ), ecfcE x (p.1 (finRotate n i) - p.2 i)) :=
      Finset.prod_congr rfl (fun i _ => ecfcD_eq M (p.1 (finRotate n i) - p.2 i))
    have hN : (∏ i : Fin n, ecfcD N (p.1 i - p.2 i)) =
        (∏ i : Fin n, ∫ y in Set.Ioo 0 (N : ℝ), ecfcE y (p.1 i - p.2 i)) :=
      Finset.prod_congr rfl (fun i _ => ecfcD_eq N (p.1 i - p.2 i))
    rw [hM, hN, ecfc_prod_split]
    rfl
  have h0 : (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
        (∏ i : Fin n, ecfcD M (p.1 i - p.2 ((finRotate n).symm i)) * ecfcD N (p.1 i - p.2 i))) =
      (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
        (∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))), ecfcKT p q)) := by
    refine MeasureTheory.setIntegral_congr_fun ?_ ?_
    · exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod
        (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo))
    · intro p hp
      exact (hsplit p).trans (htime p)
  have hK : MeasureTheory.Integrable
      (Function.uncurry fun (p q : (Fin n → ℝ) × (Fin n → ℝ)) => ecfcKT p q)
      ((MeasureTheory.volume.restrict
          ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)))).prod
        (MeasureTheory.volume.restrict
          ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ)))))) := by
    have hneF : MeasureTheory.volume
        ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W))) ≠ ⊤ := by
      have hF : (MeasureTheory.volume : MeasureTheory.Measure ((Fin n → ℝ) × (Fin n → ℝ))) =
          ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)).prod
            (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))) := rfl
      rw [hF, MeasureTheory.Measure.prod_prod, MeasureTheory.volume_pi_pi]
      refine ENNReal.mul_ne_top ?_ ?_
      · exact ENNReal.prod_ne_top (fun i _ => ne_of_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
      · exact ENNReal.prod_ne_top (fun i _ => ne_of_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
    have hneT : MeasureTheory.volume
        ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ)))) ≠ ⊤ := by
      have hF : (MeasureTheory.volume : MeasureTheory.Measure ((Fin n → ℝ) × (Fin n → ℝ))) =
          ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)).prod
            (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))) := rfl
      rw [hF, MeasureTheory.Measure.prod_prod, MeasureTheory.volume_pi_pi,
        MeasureTheory.volume_pi_pi]
      refine ENNReal.mul_ne_top ?_ ?_
      · exact ENNReal.prod_ne_top (fun i _ => ne_of_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
      · exact ENNReal.prod_ne_top (fun i _ => ne_of_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
    haveI hIF : MeasureTheory.IsFiniteMeasure
        (MeasureTheory.volume.restrict
          ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)))) :=
      MeasureTheory.isFiniteMeasure_restrict.mpr hneF
    haveI hIT : MeasureTheory.IsFiniteMeasure
        (MeasureTheory.volume.restrict
          ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))))) :=
      MeasureTheory.isFiniteMeasure_restrict.mpr hneT
    refine MeasureTheory.Integrable.of_bound ecfcKT_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => ?_)
    show ‖ecfcKT z.1 z.2‖ ≤ 1
    exact ecfcKT_norm z.1 z.2
  have hswap : (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
        (∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))), ecfcKT p q)) =
      (∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
        (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)), ecfcKT p q)) :=
    MeasureTheory.integral_integral_swap hK
  have hinner (q : (Fin n → ℝ) × (Fin n → ℝ)) :
      (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)), ecfcKT p q) =
        (((∏ i : Fin n, ecfcKap W (q.1 i + q.2 i)) *
          (∏ i : Fin n, ecfcKap W (q.1 i + q.2 (finRotate n i))) : ℝ) : ℂ) := by
    have hc : (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)), ecfcKT p q) =
        (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)), ecfcKF p q) :=
      MeasureTheory.setIntegral_congr_fun
        ((MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod
          (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)))
        (fun p _ => ecfcKT_eq p q)
    have h2 : (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)), ecfcKF p q) =
        (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
          (∏ i : Fin n, ecfcE (p.1 i) (q.1 ((finRotate n).symm i) + q.2 i)) *
            (∏ i : Fin n, ecfcE (p.2 i) (-(q.1 i + q.2 i)))) :=
      MeasureTheory.setIntegral_congr_fun
        ((MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod
          (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)))
        (fun p _ => rfl)
    rw [hc, h2]
    rw [← ecfc_prod_split (s := Set.Ioo (-W) W) (t := Set.Ioo (-W) W)
      (fun i x => ecfcE x (q.1 ((finRotate n).symm i) + q.2 i))
      (fun i y => ecfcE y (-(q.1 i + q.2 i)))]
    have ha : (∏ i : Fin n, ∫ x in Set.Ioo (-W) W, ecfcE x (q.1 ((finRotate n).symm i) + q.2 i)) =
        (∏ i : Fin n, ((ecfcKap W (q.1 ((finRotate n).symm i) + q.2 i) : ℝ) : ℂ)) :=
      Finset.prod_congr rfl (fun i _ => ecfc_band W (q.1 ((finRotate n).symm i) + q.2 i) (le_of_lt hW))
    have hb : (∏ i : Fin n, ∫ y in Set.Ioo (-W) W, ecfcE y (-(q.1 i + q.2 i))) =
        (∏ i : Fin n, ((ecfcKap W (-(q.1 i + q.2 i)) : ℝ) : ℂ)) :=
      Finset.prod_congr rfl (fun i _ => ecfc_band W (-(q.1 i + q.2 i)) (le_of_lt hW))
    rw [ha, hb, ecfc_ofReal_prod, ecfc_ofReal_prod, Complex.ofReal_mul]
    have e1 : (∏ i : Fin n, ecfcKap W (q.1 ((finRotate n).symm i) + q.2 i)) =
        (∏ i : Fin n, ecfcKap W (q.1 i + q.2 (finRotate n i))) := by
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.prod_comp (finRotate n)
          (fun i : Fin n => ecfcKap W (q.1 ((finRotate n).symm i) + q.2 i))).symm
    have e2 : (∏ i : Fin n, ecfcKap W (-(q.1 i + q.2 i))) =
        (∏ i : Fin n, ecfcKap W (q.1 i + q.2 i)) :=
      Finset.prod_congr rfl (fun i _ => ecfcKap_even W (q.1 i + q.2 i))
    rw [e1, e2]
    exact mul_comm _ _
  have houter : (∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
        (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)), ecfcKT p q)) =
      ((∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
             (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
        (∏ i : Fin n, ecfcKap W (q.1 i + q.2 i) * ecfcKap W (q.1 i + q.2 (finRotate n i))) : ℝ) : ℂ) := by
    have h2 : (∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
        (∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)), ecfcKT p q)) =
        (∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
          (((∏ i : Fin n, ecfcKap W (q.1 i + q.2 i)) *
            (∏ i : Fin n, ecfcKap W (q.1 i + q.2 (finRotate n i))) : ℝ) : ℂ)) := by
      refine MeasureTheory.setIntegral_congr_fun ?_ ?_
      · exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod
          (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo))
      · intro q hq
        exact hinner q
    rw [h2]
    have h3 : (∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
        (((∏ i : Fin n, ecfcKap W (q.1 i + q.2 i)) *
          (∏ i : Fin n, ecfcKap W (q.1 i + q.2 (finRotate n i))) : ℝ) : ℂ)) =
        (∫ q in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
            (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
          (((∏ i : Fin n, ecfcKap W (q.1 i + q.2 i) * ecfcKap W (q.1 i + q.2 (finRotate n i))) : ℝ) : ℂ)) :=
      MeasureTheory.setIntegral_congr_fun
        ((MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod
          (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)))
        (fun q _ => by
          congr 1
          exact Finset.prod_mul_distrib.symm)
    rw [h3]
    exact integral_ofReal
  calc
    ∫ p in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
        (∏ i : Fin n, ecfcD M (p.1 i - p.2 ((finRotate n).symm i)) * ecfcD N (p.1 i - p.2 i))
        = _ := h0
    _ = _ := hswap
    _ = _ := houter

-- Stage 7: main.

theorem main : ∀ (W : ℝ) (n M N : ℕ), 0 < W → 1 ≤ n →
    let D : ℕ → ℝ → ℂ := fun R δ => ∫ t in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((t * δ : ℝ) : ℂ))
    ((SphereLib.Slepian.modelMoment n (2 * Real.pi * W * M) (2 * Real.pi * W * N) : ℝ) : ℂ) =
      ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
        ∏ i : Fin n, D M (w.1 i - w.2 ((finRotate n).symm i)) * D N (w.1 i - w.2 i) := by
  intro W n M N hW hn
  show ((SphereLib.Slepian.modelMoment n (2 * Real.pi * W * M) (2 * Real.pi * W * N) : ℝ) : ℂ) =
    ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
      ∏ i : Fin n, ecfcD M (w.1 i - w.2 ((finRotate n).symm i)) * ecfcD N (w.1 i - w.2 i)
  rw [ecfc_exchange W hW n M N]
  congr 1
  have hmod : SphereLib.Slepian.modelMoment n (2 * Real.pi * W * (M : ℝ)) (2 * Real.pi * W * (N : ℝ))
      = SphereLib.Analysis.cycMoment n (Set.Ioo 0 (M : ℝ)) (Set.Ioo 0 (N : ℝ))
          (fun x y => Real.sin (2 * Real.pi * W * (x + y)) / (Real.pi * (x + y))) :=
    SphereLib.Internal.Interval.EdgeKernelOscillatorySum.ec_model_scaled n (2 * Real.pi * W) (M : ℝ) (N : ℝ)
      (by positivity)
  rw [hmod]
  show (∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
      ∏ i : Fin n,
        (fun x y => Real.sin (2 * Real.pi * W * (x + y)) / (Real.pi * (x + y))) (w.1 i) (w.2 i) *
          (fun x y => Real.sin (2 * Real.pi * W * (x + y)) / (Real.pi * (x + y))) (w.1 i) (w.2 (finRotate n i))) =
    ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (M : ℝ))) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 (N : ℝ))),
      ∏ i : Fin n, ecfcKap W (w.1 i + w.2 i) * ecfcKap W (w.1 i + w.2 (finRotate n i))
  refine MeasureTheory.setIntegral_congr_fun
    ((MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod
      (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo))) (fun w hw => ?_)
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hx : 0 < w.1 i :=
    (Set.mem_pi.mp (Set.mem_prod.mp hw).1 i (Set.mem_univ i)).1
  have hy : 0 < w.2 i :=
    (Set.mem_pi.mp (Set.mem_prod.mp hw).2 i (Set.mem_univ i)).1
  have hy' : 0 < w.2 (finRotate n i) :=
    (Set.mem_pi.mp (Set.mem_prod.mp hw).2 (finRotate n i) (Set.mem_univ _)).1
  show (fun x y => Real.sin (2 * Real.pi * W * (x + y)) / (Real.pi * (x + y))) (w.1 i) (w.2 i) *
      (fun x y => Real.sin (2 * Real.pi * W * (x + y)) / (Real.pi * (x + y))) (w.1 i) (w.2 (finRotate n i)) =
    ecfcKap W (w.1 i + w.2 i) * ecfcKap W (w.1 i + w.2 (finRotate n i))
  simp only [ecfcKap, if_neg (ne_of_gt (add_pos hx hy)), if_neg (ne_of_gt (add_pos hx hy'))]


end SphereLib.Internal.Interval.ExponentialFrequencyCorrelation.FrequencyCorrelationKernelIdentity
