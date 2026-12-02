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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Slepian.Internal.TotalVariance.BlockCross
import SphereLib.Slepian.Internal.TotalVariance

/-! The proof of `CapFormBound`. -/

namespace SphereLib.Slepian.Internal.CapFormBound.Proof

-- CAPFORM_whole: IsHS and FormBound for the cap kernel on cap x complement.
-- Bridge lemmas (capform_assoc_memLp .. capform_basis_inner) follow stage-1's checked helpers
-- in work/CAPFORM_whole-stage1/CAPFORM_whole-0/CAPFORM_whole/proof.lean.

theorem capform_kernel_eq (L m : ℕ) (x y : ℝ) :
    SphereLib.Slepian.capKernel L m x y
      = ∑ i : Fin (L + 1 - m),
        SphereLib.Slepian.assocLegendreN (m + i.val) m x *
        SphereLib.Slepian.assocLegendreN (m + i.val) m y := rfl

theorem capform_assoc_cont (L m : ℕ) (i : Fin (L + 1 - m)) :
    Continuous (SphereLib.Slepian.assocLegendreN (m + i.val) m) :=
  SphereLib.Slepian.Internal.TotalVariance.BlockCross.assoc_cont (m + i.val) m

theorem capform_kernel_cont (L m : ℕ) :
    Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.capKernel L m p.1 p.2) := by
  have hp : (fun p : ℝ × ℝ => SphereLib.Slepian.capKernel L m p.1 p.2)
      = fun p : ℝ × ℝ => ∑ i : Fin (L + 1 - m),
        SphereLib.Slepian.assocLegendreN (m + i.val) m p.1 *
        SphereLib.Slepian.assocLegendreN (m + i.val) m p.2 := by
    funext p
    exact capform_kernel_eq L m p.1 p.2
  rw [hp]
  refine continuous_finsetSum Finset.univ (fun i _ => ?_)
  exact ((capform_assoc_cont L m i).comp continuous_fst).mul
    ((capform_assoc_cont L m i).comp continuous_snd)

theorem capform_setIntegral_prod_mul (A B : ℝ → ℝ) (s t : Set ℝ) :
    ∫ p in s ×ˢ t, A p.1 * B p.2
      = (∫ x in s, A x) * (∫ y in t, B y) := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.setIntegral_prod_mul A B s t

theorem capform_assoc_memLp2 {s : Set ℝ} (hs : s ⊆ Set.Ioo (-1 : ℝ) 1) (l m : ℕ) :
    MeasureTheory.MemLp (SphereLib.Slepian.assocLegendreN l m) 2
      (MeasureTheory.volume.restrict s) := by
  have hc : Continuous (SphereLib.Slepian.assocLegendreN l m) :=
    SphereLib.Slepian.Internal.TotalVariance.BlockCross.assoc_cont l m
  have hsm : MeasureTheory.AEStronglyMeasurable (SphereLib.Slepian.assocLegendreN l m)
      (MeasureTheory.volume.restrict s) := hc.aestronglyMeasurable
  rw [MeasureTheory.memLp_two_iff_integrable_sq hsm]
  have hcont : Continuous (fun x : ℝ => SphereLib.Slepian.assocLegendreN l m x ^ 2) :=
    hc.pow 2
  have hIcc : MeasureTheory.IntegrableOn
      (fun x : ℝ => SphereLib.Slepian.assocLegendreN l m x ^ 2)
      (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume :=
    hcont.locallyIntegrable.integrableOn_isCompact isCompact_Icc
  refine MeasureTheory.IntegrableOn.mono_set hIcc ?_
  exact hs.trans Set.Ioo_subset_Icc_self

theorem capform_assoc_orth (L m : ℕ) (i j : Fin (L + 1 - m)) :
    ∫ x in Set.Ioo (-1 : ℝ) 1,
      SphereLib.Slepian.assocLegendreN (m + i.val) m x *
      SphereLib.Slepian.assocLegendreN (m + j.val) m x
      = if i = j then 1 else 0 := by
  have h1 : (∫ x in Set.Ioo (-1 : ℝ) 1,
      SphereLib.Slepian.assocLegendreN (m + i.val) m x *
      SphereLib.Slepian.assocLegendreN (m + j.val) m x)
      = ∫ x in (-1 : ℝ)..1,
      SphereLib.Slepian.assocLegendreN (m + i.val) m x *
      SphereLib.Slepian.assocLegendreN (m + j.val) m x := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [h1]
  rw [SphereLib.Slepian.Internal.TotalVariance.t2_orthonormal (m + i.val) (m + j.val) m
    (Nat.le_add_right m i.val) (Nat.le_add_right m j.val)]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : m + i.val ≠ m + j.val := by
      intro h
      exact hij (Fin.ext (Nat.add_left_cancel h))
    rw [if_neg hne, if_neg hij]

theorem capform_sum_cs {ι : Type} [Fintype ι] (a b : ι → ℝ) :
    |∑ i : ι, a i * b i| ≤ Real.sqrt (∑ i : ι, a i ^ 2) * Real.sqrt (∑ i : ι, b i ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -a i) b
  have h2' : ∑ i ∈ Finset.univ, (-a i) * b i = -(∑ i ∈ Finset.univ, a i * b i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h2'] at h2
  have hs : (0 : ℝ) ≤ Real.sqrt (∑ i : ι, a i ^ 2) := Real.sqrt_nonneg _
  have ht : (0 : ℝ) ≤ Real.sqrt (∑ i : ι, b i ^ 2) := Real.sqrt_nonneg _
  have hsq : ∀ i : ι, (-a i) ^ 2 = a i ^ 2 := fun i => by ring
  simp only [hsq] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem capform_bessel {ι : Type} [Fintype ι] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ι → H) (he : Orthonormal ℝ e) (u : H) :
    (∑ i : ι, inner ℝ u (e i) ^ 2) ≤ inner ℝ u u := by
  classical
  have hwu : inner ℝ u (∑ i : ι, inner ℝ u (e i) • e i)
      = ∑ i : ι, inner ℝ u (e i) ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_right, pow_two]
  have hww : inner ℝ (∑ i : ι, inner ℝ u (e i) • e i) (∑ i : ι, inner ℝ u (e i) • e i)
      = ∑ i : ι, inner ℝ u (e i) ^ 2 := by
    rw [Orthonormal.inner_sum he (fun i => inner ℝ u (e i)) (fun i => inner ℝ u (e i))
      Finset.univ]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [conj_trivial, pow_two]
  have h0 : 0 ≤ inner ℝ
      (u - ∑ i : ι, inner ℝ u (e i) • e i) (u - ∑ i : ι, inner ℝ u (e i) • e i) :=
    real_inner_self_nonneg
  rw [real_inner_sub_sub_self u (∑ i : ι, inner ℝ u (e i) • e i), hwu, hww] at h0
  linarith

theorem capform_assoc_memLp (l m : ℕ) :
    MeasureTheory.MemLp (SphereLib.Slepian.assocLegendreN l m) 2
      (MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  classical
  let f : ℝ → ℝ := SphereLib.Slepian.assocLegendreN l m
  have hf : Continuous f := SphereLib.Slepian.Internal.TotalVariance.BlockCross.assoc_cont l m
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-1 : ℝ) 1).Nonempty by exact ⟨0, by norm_num⟩)
    hf.norm.continuousOn
  have hbound : ∀ᵐ y ∂(MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      ‖f y‖ ≤ ‖f x‖ := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
    exact hmax ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  exact MeasureTheory.MemLp.of_bound hf.aestronglyMeasurable ‖f x‖ hbound

theorem capform_indicator_memLp {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : s ⊆ Set.Ioo (-1 : ℝ) 1)
    {f : ℝ → ℝ} (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s)) :
    MeasureTheory.MemLp (s.indicator f) 2
      (MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  rw [MeasureTheory.memLp_indicator_iff_restrict hs.nullMeasurableSet]
  rw [MeasureTheory.Measure.restrict_restrict hs]
  have hset : s ∩ Set.Ioo (-1 : ℝ) 1 = s := Set.inter_eq_left.mpr hsub
  rw [hset]
  exact hf

noncomputable def capform_basis (l m : ℕ) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  (capform_assoc_memLp l m).toLp (SphereLib.Slepian.assocLegendreN l m)

noncomputable def capform_extension {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ioo (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s)) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  (capform_indicator_memLp hs hsub hf).toLp (s.indicator f)

theorem capform_inner_indicator {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ioo (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s))
    (l m : ℕ) :
    inner ℝ (capform_basis l m) (capform_extension hs hsub hf) =
      ∫ x in s, SphereLib.Slepian.assocLegendreN l m x * f x := by
  rw [MeasureTheory.L2.inner_def]
  let μ := MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have hP : (fun x : ℝ => capform_basis l m x) =ᵐ[μ]
      SphereLib.Slepian.assocLegendreN l m := by
    dsimp [capform_basis]
    exact (capform_assoc_memLp l m).coeFn_toLp
  have hF : (fun x : ℝ => capform_extension hs hsub hf x) =ᵐ[μ]
      s.indicator f := by
    dsimp [capform_extension]
    exact (capform_indicator_memLp hs hsub hf).coeFn_toLp
  have hP' : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo (-1 : ℝ) 1 → capform_basis l m x =
        SphereLib.Slepian.assocLegendreN l m x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hP
  have hF' : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo (-1 : ℝ) 1 → capform_extension hs hsub hf x = s.indicator f x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hF
  calc
    (∫ x in Set.Ioo (-1 : ℝ) 1,
        inner ℝ (capform_basis l m x) (capform_extension hs hsub hf x)) =
        ∫ x in Set.Ioo (-1 : ℝ) 1,
          SphereLib.Slepian.assocLegendreN l m x * s.indicator f x := by
      apply MeasureTheory.setIntegral_congr_ae measurableSet_Ioo
      filter_upwards [hP', hF'] with x hpx hfx hx
      simp [RCLike.inner_apply, hfx hx, hpx hx, mul_comm]
    _ = ∫ x in s, SphereLib.Slepian.assocLegendreN l m x * f x := by
      let q : ℝ → ℝ := fun x => SphereLib.Slepian.assocLegendreN l m x * f x
      have hq : (fun x => SphereLib.Slepian.assocLegendreN l m x * s.indicator f x) =
          s.indicator q := by
        funext x
        by_cases hx : x ∈ s <;> simp [q, hx]
      rw [hq]
      change (∫ x, s.indicator q x ∂μ) = ∫ x, q x ∂(MeasureTheory.volume.restrict s)
      rw [MeasureTheory.integral_indicator₀ hs.nullMeasurableSet]
      have hmeasure : μ.restrict s = MeasureTheory.volume.restrict s := by
        dsimp [μ]
        rw [MeasureTheory.Measure.restrict_restrict hs]
        congr 1
        exact Set.inter_eq_left.mpr hsub
      rw [hmeasure]

theorem capform_basis_inner (L m : ℕ) (i j : Fin (L + 1 - m)) :
    inner ℝ (capform_basis (m + i.val) m) (capform_basis (m + j.val) m) =
      if i = j then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  let μ := MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have hi : (fun x : ℝ => capform_basis (m + i.val) m x) =ᵐ[μ]
      SphereLib.Slepian.assocLegendreN (m + i.val) m := by
    dsimp [capform_basis]
    exact (capform_assoc_memLp (m + i.val) m).coeFn_toLp
  have hj : (fun x : ℝ => capform_basis (m + j.val) m x) =ᵐ[μ]
      SphereLib.Slepian.assocLegendreN (m + j.val) m := by
    dsimp [capform_basis]
    exact (capform_assoc_memLp (m + j.val) m).coeFn_toLp
  have hi' : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo (-1 : ℝ) 1 → capform_basis (m + i.val) m x =
        SphereLib.Slepian.assocLegendreN (m + i.val) m x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hi
  have hj' : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo (-1 : ℝ) 1 → capform_basis (m + j.val) m x =
        SphereLib.Slepian.assocLegendreN (m + j.val) m x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hj
  calc
    (∫ x in Set.Ioo (-1 : ℝ) 1,
        inner ℝ (capform_basis (m + i.val) m x) (capform_basis (m + j.val) m x))
        = ∫ x in Set.Ioo (-1 : ℝ) 1,
            SphereLib.Slepian.assocLegendreN (m + i.val) m x *
              SphereLib.Slepian.assocLegendreN (m + j.val) m x := by
          apply MeasureTheory.setIntegral_congr_ae measurableSet_Ioo
          filter_upwards [hi', hj'] with x hxi hxj hxs
          simp [hxi hxs, hxj hxs, mul_comm]
    _ = ∫ x in (-1 : ℝ)..1,
          SphereLib.Slepian.assocLegendreN (m + i.val) m x *
            SphereLib.Slepian.assocLegendreN (m + j.val) m x := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    _ = if i = j then 1 else 0 := by
          rw [SphereLib.Slepian.Internal.TotalVariance.t2_orthonormal
            (m + i.val) (m + j.val) m (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
          by_cases hij : i = j
          · subst j
            simp
          · have hne : m + i.val ≠ m + j.val := by
              intro h
              apply hij
              exact Fin.ext (Nat.add_left_cancel h)
            rw [if_neg hne, if_neg hij]

theorem capform_inner_ext_basis {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ioo (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s)) (l m : ℕ) :
    inner ℝ (capform_extension hs hsub hf) (capform_basis l m)
      = ∫ x in s, f x * SphereLib.Slepian.assocLegendreN l m x := by
  rw [real_inner_comm (capform_basis l m) (capform_extension hs hsub hf)]
  rw [capform_inner_indicator hs hsub hf l m]
  refine MeasureTheory.integral_congr_ae ?_
  exact MeasureTheory.ae_restrict_of_forall_mem hs (fun x _ => mul_comm _ _)

theorem capform_inner_ext_self {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ioo (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s)) :
    inner ℝ (capform_extension hs hsub hf) (capform_extension hs hsub hf)
      = ∫ x in s, f x * f x := by
  rw [MeasureTheory.L2.inner_def]
  let μ := MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have hF : (fun x : ℝ => capform_extension hs hsub hf x) =ᵐ[μ]
      s.indicator f := by
    dsimp [capform_extension]
    exact (capform_indicator_memLp hs hsub hf).coeFn_toLp
  have hF' : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo (-1 : ℝ) 1 → capform_extension hs hsub hf x = s.indicator f x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hF
  calc
    (∫ x in Set.Ioo (-1 : ℝ) 1,
        inner ℝ (capform_extension hs hsub hf x) (capform_extension hs hsub hf x)) =
        ∫ x in Set.Ioo (-1 : ℝ) 1, s.indicator f x * s.indicator f x := by
      apply MeasureTheory.setIntegral_congr_ae measurableSet_Ioo
      filter_upwards [hF'] with x hfx hx
      simp [hfx hx, pow_two]
    _ = ∫ x in s, f x * f x := by
      let q : ℝ → ℝ := fun x => f x * f x
      have hq : (fun x => s.indicator f x * s.indicator f x) = s.indicator q := by
        funext x
        by_cases hx : x ∈ s <;> simp [q, hx]
      rw [hq]
      change (∫ x, s.indicator q x ∂μ) = ∫ x, q x ∂(MeasureTheory.volume.restrict s)
      rw [MeasureTheory.integral_indicator₀ hs.nullMeasurableSet]
      have hmeasure : μ.restrict s = MeasureTheory.volume.restrict s := by
        dsimp [μ]
        rw [MeasureTheory.Measure.restrict_restrict hs]
        congr 1
        exact Set.inter_eq_left.mpr hsub
      rw [hmeasure]

theorem capform_bessel_cap (L m : ℕ) (s : Set ℝ) (hsm : MeasurableSet s)
    (hs : s ⊆ Set.Ioo (-1 : ℝ) 1) (f : ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s)) :
    (∑ i : Fin (L + 1 - m),
        (∫ x in s, f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x) ^ 2)
      ≤ ∫ x in s, f x ^ 2 := by
  have hite : ∀ i j : Fin (L + 1 - m),
      inner ℝ (capform_basis (m + i.val) m) (capform_basis (m + j.val) m)
        = if i = j then (1 : ℝ) else (0 : ℝ) := fun i j => capform_basis_inner L m i j
  have he : Orthonormal ℝ (fun i : Fin (L + 1 - m) => capform_basis (m + i.val) m) :=
    orthonormal_iff_ite.2 hite
  have hb := capform_bessel (fun i : Fin (L + 1 - m) => capform_basis (m + i.val) m) he
    (capform_extension hsm hs hf)
  have h1 : ∀ i : Fin (L + 1 - m),
      inner ℝ (capform_extension hsm hs hf) (capform_basis (m + i.val) m)
        = ∫ x in s, f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x :=
    fun i => capform_inner_ext_basis hsm hs hf (m + i.val) m
  have h2 : inner ℝ (capform_extension hsm hs hf) (capform_extension hsm hs hf)
      = ∫ x in s, f x * f x := capform_inner_ext_self hsm hs hf
  have h3 : (∫ x in s, f x * f x) = ∫ x in s, f x ^ 2 := by
    refine MeasureTheory.integral_congr_ae ?_
    exact MeasureTheory.ae_restrict_of_forall_mem hsm (fun x _ => (pow_two (f x)).symm)
  have h4 : (∑ i : Fin (L + 1 - m),
        (∫ x in s, f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x) ^ 2)
      = (∑ i : Fin (L + 1 - m),
        (inner ℝ (capform_extension hsm hs hf) (capform_basis (m + i.val) m)) ^ 2) :=
    Finset.sum_congr rfl (fun i _ => by rw [h1 i])
  rw [h4, ← h3, ← h2]
  exact hb

theorem capform_prod_integrable {s t : Set ℝ} (f g : ℝ → ℝ) (L m : ℕ)
    (hs : s ⊆ Set.Ioo (-1 : ℝ) 1) (ht : t ⊆ Set.Ioo (-1 : ℝ) 1)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict t))
    (i : Fin (L + 1 - m)) :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ =>
        (f p.1 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.1) *
        (g p.2 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.2))
      (MeasureTheory.volume.restrict (s ×ˢ t)) := by
  haveI htri : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
  refine MeasureTheory.Integrable.mul_prod (L := ℝ)
    (f := fun x => f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x)
    (g := fun y => g y * SphereLib.Slepian.assocLegendreN (m + i.val) m y) ?_ ?_
  · exact MeasureTheory.MemLp.integrable_mul hf (capform_assoc_memLp2 hs (m + i.val) m)
  · exact MeasureTheory.MemLp.integrable_mul hg (capform_assoc_memLp2 ht (m + i.val) m)

theorem capform_formbound (L m : ℕ) (s t : Set ℝ) (hsm : MeasurableSet s) (htm : MeasurableSet t)
    (hs : s ⊆ Set.Ioo (-1 : ℝ) 1) (ht : t ⊆ Set.Ioo (-1 : ℝ) 1) :
    SphereLib.Analysis.FormBound s t (SphereLib.Slepian.capKernel L m) 1 := by
  intro f g hf hg
  have hkey : (∫ p in s ×ˢ t, f p.1 * SphereLib.Slepian.capKernel L m p.1 p.2 * g p.2)
      = ∑ i : Fin (L + 1 - m),
          (∫ x in s, f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x) *
          (∫ y in t, g y * SphereLib.Slepian.assocLegendreN (m + i.val) m y) := by
    have hp : ∀ p : ℝ × ℝ,
        f p.1 * SphereLib.Slepian.capKernel L m p.1 p.2 * g p.2
          = ∑ i : Fin (L + 1 - m),
              (f p.1 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.1) *
              (g p.2 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.2) := by
      intro p
      rw [capform_kernel_eq L m p.1 p.2, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hFG : (fun p : ℝ × ℝ => f p.1 * SphereLib.Slepian.capKernel L m p.1 p.2 * g p.2)
        = (fun p : ℝ × ℝ => ∑ i : Fin (L + 1 - m),
              (f p.1 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.1) *
              (g p.2 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.2)) :=
      funext hp
    rw [hFG]
    have hsum : (∫ p in s ×ˢ t, ∑ i : Fin (L + 1 - m),
          (f p.1 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.1) *
          (g p.2 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.2))
        = ∑ i : Fin (L + 1 - m), ∫ p in s ×ˢ t,
          (f p.1 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.1) *
          (g p.2 * SphereLib.Slepian.assocLegendreN (m + i.val) m p.2) :=
      MeasureTheory.integral_finsetSum Finset.univ
        (fun i _ => capform_prod_integrable f g L m hs ht hf hg i)
    rw [hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact capform_setIntegral_prod_mul
      (fun x => f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x)
      (fun y => g y * SphereLib.Slepian.assocLegendreN (m + i.val) m y) s t
  have ha : (∑ i : Fin (L + 1 - m),
      (∫ x in s, f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x) ^ 2)
      ≤ ∫ x in s, f x ^ 2 := capform_bessel_cap L m s hsm hs f hf
  have hb : (∑ i : Fin (L + 1 - m),
      (∫ y in t, g y * SphereLib.Slepian.assocLegendreN (m + i.val) m y) ^ 2)
      ≤ ∫ y in t, g y ^ 2 := capform_bessel_cap L m t htm ht g hg
  have hcs : |∑ i : Fin (L + 1 - m),
        (∫ x in s, f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x) *
        (∫ y in t, g y * SphereLib.Slepian.assocLegendreN (m + i.val) m y)|
      ≤ Real.sqrt (∑ i : Fin (L + 1 - m),
          (∫ x in s, f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x) ^ 2) *
        Real.sqrt (∑ i : Fin (L + 1 - m),
          (∫ y in t, g y * SphereLib.Slepian.assocLegendreN (m + i.val) m y) ^ 2) :=
    @capform_sum_cs (Fin (L + 1 - m)) inferInstance
      (fun i => ∫ x in s, f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x)
      (fun i => ∫ y in t, g y * SphereLib.Slepian.assocLegendreN (m + i.val) m y)
  have hle : Real.sqrt (∑ i : Fin (L + 1 - m),
        (∫ x in s, f x * SphereLib.Slepian.assocLegendreN (m + i.val) m x) ^ 2) *
      Real.sqrt (∑ i : Fin (L + 1 - m),
        (∫ y in t, g y * SphereLib.Slepian.assocLegendreN (m + i.val) m y) ^ 2)
      ≤ Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ y in t, g y ^ 2) :=
    mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hkey, one_mul]
  exact le_trans hcs hle

theorem capform_kernel_bound (L m : ℕ) :
    ∃ M : ℝ, ∀ p : ℝ × ℝ, p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 →
      |SphereLib.Slepian.capKernel L m p.1 p.2| ≤ M := by
  have hne : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1).Nonempty :=
    Set.prod_nonempty_iff.mpr ⟨Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1),
      Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)⟩
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne
    (Continuous.abs (capform_kernel_cont L m)).continuousOn
  exact ⟨|SphereLib.Slepian.capKernel L m p.1 p.2|, fun q hq => hmax hq⟩

theorem capform_isHS (L m : ℕ) (s t : Set ℝ) (hsm : MeasurableSet s) (htm : MeasurableSet t)
    (hs : s ⊆ Set.Ioo (-1 : ℝ) 1) (ht : t ⊆ Set.Ioo (-1 : ℝ) 1) :
    SphereLib.Analysis.IsHS s t (SphereLib.Slepian.capKernel L m) := by
  obtain ⟨M, hM⟩ := capform_kernel_bound L m
  have hsub : s ×ˢ t ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
    Set.prod_mono (hs.trans Set.Ioo_subset_Icc_self) (ht.trans Set.Ioo_subset_Icc_self)
  have hsm2 : MeasureTheory.AEStronglyMeasurable
      (fun p : ℝ × ℝ => SphereLib.Slepian.capKernel L m p.1 p.2)
      (MeasureTheory.volume.restrict (s ×ˢ t)) :=
    (capform_kernel_cont L m).aestronglyMeasurable
  have hbound : ∀ᵐ p ∂(MeasureTheory.volume.restrict (s ×ˢ t)),
      ‖SphereLib.Slepian.capKernel L m p.1 p.2‖ ≤ M := by
    filter_upwards [MeasureTheory.ae_restrict_mem (hsm.prod htm)] with p hp
    rw [Real.norm_eq_abs]
    exact hM p (hsub hp)
  have hs2 : (MeasureTheory.volume : MeasureTheory.Measure ℝ) s ≠ ⊤ := by
    have h1 : (MeasureTheory.volume : MeasureTheory.Measure ℝ) s
        ≤ (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (-1 : ℝ) 1) :=
      MeasureTheory.measure_mono (hs.trans Set.Ioo_subset_Icc_self)
    rw [Real.volume_Icc] at h1
    exact ne_of_lt (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top)
  have ht2 : (MeasureTheory.volume : MeasureTheory.Measure ℝ) t ≠ ⊤ := by
    have h1 : (MeasureTheory.volume : MeasureTheory.Measure ℝ) t
        ≤ (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (-1 : ℝ) 1) :=
      MeasureTheory.measure_mono (ht.trans Set.Ioo_subset_Icc_self)
    rw [Real.volume_Icc] at h1
    exact ne_of_lt (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top)
  haveI hμ : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (s ×ˢ t)) := by
    rw [MeasureTheory.isFiniteMeasure_restrict]
    have hv : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
        = MeasureTheory.volume.prod MeasureTheory.volume := rfl
    rw [hv, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_ne_top hs2 ht2
  exact MeasureTheory.MemLp.of_bound hsm2 M hbound

theorem main : ∀ (Θ : ℝ) (L m : ℕ),
  SphereLib.Analysis.IsHS (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ))
      (SphereLib.Slepian.capKernel L m) ∧
    SphereLib.Analysis.FormBound (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ))
      (SphereLib.Slepian.capKernel L m) 1 := by
  intro Θ L m
  have hs : Set.Ioo (Real.cos Θ) 1 ⊆ Set.Ioo (-1 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (Real.neg_one_le_cos Θ) le_rfl
  have ht : Set.Ioo (-1 : ℝ) (Real.cos Θ) ⊆ Set.Ioo (-1 : ℝ) 1 :=
    Set.Ioo_subset_Ioo le_rfl (Real.cos_le_one Θ)
  constructor
  · exact capform_isHS L m (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ))
      measurableSet_Ioo measurableSet_Ioo hs ht
  · exact capform_formbound L m (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ))
      measurableSet_Ioo measurableSet_Ioo hs ht


end SphereLib.Slepian.Internal.CapFormBound.Proof
