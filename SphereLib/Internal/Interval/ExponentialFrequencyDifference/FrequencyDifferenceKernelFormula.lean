import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.EdgeKernelOscillatorySum

/-! leaf ECFD2_whole of blueprint ECFD2 -/

namespace SphereLib.Internal.Interval.ExponentialFrequencyDifference.FrequencyDifferenceKernelFormula

noncomputable def ecfdK (W : ℝ) (d : ℤ) : ℝ :=
  if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)

noncomputable def ecfdE (a t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a * t : ℝ) : ℂ))

theorem ecfd_band (W : ℝ) (hW : 0 ≤ W) (d : ℤ) :
    (∫ t in Set.Ioo (-W) W, ecfdE (d : ℝ) t) = (ecfdK W d : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -W ≤ W by linarith)]
  have he (t : ℝ) : ecfdE (d : ℝ) t =
      Complex.exp (((2 * Real.pi * (d : ℝ) : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
    unfold ecfdE
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [SphereLib.Internal.Interval.EdgeKernelOscillatorySum.ec_band_integral]
  simp [ecfdK]

theorem ecfd_even (W : ℝ) (d : ℤ) : ecfdK W (-d) = ecfdK W d := by
  by_cases hd : d = 0
  · simp [hd]
  · simp [ecfdK, hd, mul_neg, Real.sin_neg]

theorem ecfd_add (a b t : ℝ) : ecfdE a t * ecfdE b t = ecfdE (a + b) t := by
  unfold ecfdE
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem ecfd_sub (a t s : ℝ) : ecfdE a (t - s) = ecfdE a t * ecfdE (-a) s := by
  unfold ecfdE
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

abbrev ecfdBox (n : ℕ) (W : ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
  (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W))

theorem ecfd_box_mul (n : ℕ) (W : ℝ) (f g : Fin n → ℝ → ℂ) :
    (∫ w in ecfdBox n W, (∏ i, f i (w.1 i)) * (∏ i, g i (w.2 i))) =
    (∏ i, ∫ t in Set.Ioo (-W) W, f i t) * (∏ i, ∫ t in Set.Ioo (-W) W, g i t) := by
  change (∫ w, (∏ i, f i (w.1 i)) * (∏ i, g i (w.2 i)) ∂
    (MeasureTheory.volume.restrict (ecfdBox n W))) = _
  rw [← SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox_eq]
  rw [MeasureTheory.integral_prod_mul
    (fun x : Fin n → ℝ => ∏ i, f i (x i)) (fun y : Fin n → ℝ => ∏ i, g i (y i))]
  rw [MeasureTheory.integral_fintype_prod_eq_prod, MeasureTheory.integral_fintype_prod_eq_prod]

theorem ecfd_continuous_integrable (n : ℕ) (W : ℝ)
    (F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℂ) (hF : Continuous F) :
    MeasureTheory.IntegrableOn F (ecfdBox n W) := by
  have hC : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-W) W)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply (hF.continuousOn.integrableOn_compact (hC.prod hC)).mono_set
  exact Set.prod_mono (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)
    (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)

theorem ecfd_reindex {n : ℕ} (r : Equiv.Perm (Fin n))
    (a b x y : Fin n → ℝ) :
    (∏ i, ecfdE (a i) (x i - y (r.symm i)) * ecfdE (b i) (x i - y i)) =
      (∏ i, ecfdE (a i + b i) (x i)) * (∏ i, ecfdE (-(a (r i) + b i)) (y i)) := by
  simp only [ecfd_sub, Finset.prod_mul_distrib]
  have hp : (∏ i, ecfdE (-a i) (y (r.symm i))) = ∏ i, ecfdE (-a (r i)) (y i) := by
    calc
      _ = ∏ i, ecfdE (-a (r (r.symm i))) (y (r.symm i)) := by
        simp only [Equiv.apply_symm_apply]
      _ = _ := Equiv.prod_comp r.symm (fun i => ecfdE (-a (r i)) (y i))
  rw [hp]
  calc
    _ = ((∏ i, ecfdE (a i) (x i)) * ∏ i, ecfdE (b i) (x i)) *
        ((∏ i, ecfdE (-a (r i)) (y i)) * ∏ i, ecfdE (-b i) (y i)) := by ac_rfl
    _ = _ := by simp only [← Finset.prod_mul_distrib, ecfd_add, ← neg_add]

noncomputable def ecfdTerm {n M N : ℕ} (a : Fin n → Fin M) (b : Fin n → Fin N)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) : ℂ :=
  ∏ i, ecfdE ((a i : ℝ) + 1/2) (w.1 i - w.2 ((finRotate n).symm i)) *
    ecfdE ((b i : ℝ) + 1/2) (w.1 i - w.2 i)

theorem ecfd_term_cont {n M N : ℕ} (a : Fin n → Fin M) (b : Fin n → Fin N) :
    Continuous (ecfdTerm a b) := by
  unfold ecfdTerm ecfdE
  fun_prop

theorem ecfd_term_eval {n M N : ℕ} (W : ℝ) (hW : 0 ≤ W)
    (a : Fin n → Fin M) (b : Fin n → Fin N) :
    (∫ w in ecfdBox n W, ecfdTerm a b w) = ∏ i,
      (ecfdK W ((a i : ℤ) + (b i : ℤ) + 1) : ℂ) *
      (ecfdK W ((a (finRotate n i) : ℤ) + (b i : ℤ) + 1) : ℂ) := by
  simp_rw [ecfdTerm, ecfd_reindex]
  rw [ecfd_box_mul, Finset.prod_mul_distrib]
  have hcast (u : Fin M) (v : Fin N) :
      ((u : ℝ) + 1/2) + ((v : ℝ) + 1/2) = (((u : ℤ) + (v : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  simp_rw [hcast, ← Int.cast_neg, ecfd_band W hW, ecfd_even]

theorem ecfd_expand {n M N : ℕ} (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    (∏ i, (∑ u ∈ Finset.range M, ecfdE ((u : ℝ) + 1/2) (w.1 i - w.2 ((finRotate n).symm i))) *
      (∑ v ∈ Finset.range N, ecfdE ((v : ℝ) + 1/2) (w.1 i - w.2 i))) =
    ∑ a : Fin n → Fin M, ∑ b : Fin n → Fin N, ecfdTerm a b w := by
  classical
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum]
  simp only [ecfdTerm, Finset.prod_mul_distrib]

theorem main : ∀ (W : ℝ) (n M N : ℕ), 1 ≤ n → 0 ≤ W →
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let H : Matrix (Fin M) (Fin N) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  let D : ℕ → ℝ → ℂ := fun R δ => ∑ u ∈ Finset.range R,
    Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * δ : ℝ))
  ((((H * H.transpose) ^ n).trace : ℝ) : ℂ) =
    ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
      ∏ i : Fin n, D M (w.1 i - w.2 ((finRotate n).symm i)) * D N (w.1 i - w.2 i) := by
  classical
  intro W n M N hn hW k H D
  change (((H * H.transpose) ^ n).trace : ℂ) =
    ∫ w in ecfdBox n W,
      ∏ i, (∑ u ∈ Finset.range M, ecfdE ((u : ℝ) + 1/2) (w.1 i - w.2 ((finRotate n).symm i))) *
        (∑ v ∈ Finset.range N, ecfdE ((v : ℝ) + 1/2) (w.1 i - w.2 i))
  simp_rw [ecfd_expand]
  rw [SphereLib.Internal.Interval.EdgeKernelOscillatorySum.edgec_trace_hankel_word M N n k H (fun _ _ => rfl) hn]
  push_cast
  have hi (a : Fin n → Fin M) (b : Fin n → Fin N) :
      MeasureTheory.IntegrableOn (ecfdTerm a b) (ecfdBox n W) :=
    ecfd_continuous_integrable n W _ (ecfd_term_cont a b)
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (f := fun (a : Fin n → Fin M) w => ∑ b : Fin n → Fin N, ecfdTerm a b w)
    (fun a _ => MeasureTheory.integrable_finsetSum _ (fun b _ => hi a b))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun b _ => hi a b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  exact (ecfd_term_eval W hW a b).symm


end SphereLib.Internal.Interval.ExponentialFrequencyDifference.FrequencyDifferenceKernelFormula
