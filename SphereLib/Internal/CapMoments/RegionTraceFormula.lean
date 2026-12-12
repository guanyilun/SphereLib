import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapBlocks

/-! leaf TRACEFORM_whole of blueprint TRACEFORM -/

namespace SphereLib.Internal.CapMoments.RegionTraceFormula

noncomputable def tfY (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ) : ℂ :=
  let l : ℕ := a.1
  let m : ℤ := (a.2 : ℤ) - (l : ℤ)
  (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)

noncomputable def tfChi (Ω : Set (ℝ × ℝ)) : ℝ → ℝ → ℝ :=
  fun θ φ => Ω.indicator (fun _ => (1 : ℝ)) (θ, φ)

noncomputable def tfA (L : ℕ) (Ω : Set (ℝ × ℝ))
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ) : ℂ :=
  ((tfChi Ω θ φ : ℝ) : ℂ) * tfY L a θ φ * star (tfY L b θ φ) * (Real.sin θ : ℂ)

noncomputable def tfK (L : ℕ) (θ φ θ' φ' : ℝ) : ℂ :=
  ∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), tfY L a θ φ * star (tfY L a θ' φ')

noncomputable def tfG (L : ℕ) (Ω : Set (ℝ × ℝ)) :
    Matrix (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1))
      (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) ℂ :=
  fun a b => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), tfA L Ω a b θ φ

noncomputable def tfBox : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)

noncomputable def tfBoxPi (k : ℕ) : Set (Fin k → ℝ × ℝ) :=
  Set.pi Set.univ (fun _ : Fin k => tfBox)

noncomputable def tfKz (L : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) *
    (SphereLib.Slepian.legendrePoly l).eval t

noncomputable def tfCd (p q : ℝ × ℝ) : ℝ :=
  Real.sin p.1 * Real.sin q.1 * Real.cos (p.2 - q.2) + Real.cos p.1 * Real.cos q.1

lemma tfBox_measurable : MeasurableSet tfBox :=
  MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo

lemma tfBoxPi_measurable (k : ℕ) : MeasurableSet (tfBoxPi k) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => tfBox_measurable)

lemma tfBox_volume : MeasureTheory.volume tfBox ≠ ⊤ := by
  have h : MeasureTheory.volume tfBox
      = MeasureTheory.volume (Set.Ioo (0 : ℝ) Real.pi) *
        MeasureTheory.volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    change MeasureTheory.volume
        (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = _
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  rw [h, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma tfA_split (L : ℕ) (Ω : Set (ℝ × ℝ))
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ) :
    tfA L Ω a b θ φ
      = ((tfChi Ω θ φ * Real.sin θ : ℝ) : ℂ) * (tfY L a θ φ * star (tfY L b θ φ)) := by
  simp only [tfA, Complex.ofReal_mul]
  ring

lemma tfCd_eq (θ φ θ' φ' : ℝ) :
    tfCd (θ, φ) (θ', φ')
      = Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
  simp only [tfCd]
  ring

lemma tfCd_symm (p q : ℝ × ℝ) : tfCd p q = tfCd q p := by
  have h : Real.cos (p.2 - q.2) = Real.cos (q.2 - p.2) := by
    rw [← Real.cos_neg, neg_sub]
  simp only [tfCd, h]
  ring

lemma tf_kernel (L : ℕ) (θ φ θ' φ' : ℝ) (h1 : 0 ≤ θ) (h2 : θ ≤ Real.pi)
    (h3 : 0 ≤ θ') (h4 : θ' ≤ Real.pi) :
    tfK L θ φ θ' φ' = ((tfKz L (tfCd (θ, φ) (θ', φ')) : ℝ) : ℂ) := by
  have h := SphereLib.Slepian.addition_theorem L θ φ θ' φ' h1 h2 h3 h4
  dsimp only [] at h
  rw [tfCd_eq]
  exact h

lemma tfA_integrableOn (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => tfA L Ω a b p.1 p.2) tfBox
      MeasureTheory.volume := by
  obtain ⟨M, hM⟩ :=
    SphereLib.Slepian.Internal.VarianceAsCrossing.Proof.pgA_bound L Ω a b
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) tfBox_volume ?_
    (Filter.Eventually.of_forall ?_)
  · exact (SphereLib.Slepian.Internal.VarianceAsCrossing.Proof.pgA_measurable L Ω hΩ
      a b).aestronglyMeasurable
  · intro p
    exact hM p.1 p.2

lemma tf_indicator_integrable (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    MeasureTheory.Integrable
      (tfBox.indicator (fun p : ℝ × ℝ => tfA L Ω a b p.1 p.2)) MeasureTheory.volume := by
  rw [MeasureTheory.integrable_indicator_iff tfBox_measurable]
  exact tfA_integrableOn L Ω hΩ a b

lemma tf_setInt_indicator {α : Type} [MeasureTheory.MeasureSpace α] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s : Set α}
    (hs : MeasurableSet s) (f : α → E) :
    ∫ p in s, f p = ∫ p : α, s.indicator f p := by
  have h1 : (∫ p in s, s.indicator f p) = ∫ p : α, s.indicator f p :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => Set.indicator_of_notMem hp f)
  have h2 : (∫ p in s, f p) = ∫ p in s, s.indicator f p :=
    MeasureTheory.setIntegral_congr_fun hs
      (fun p hp => (Set.indicator_of_mem hp f).symm)
  exact h2.trans h1

lemma tfG_box (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    tfG L Ω a b = ∫ p in tfBox, tfA L Ω a b p.1 p.2 := by
  have i1 : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), tfA L Ω a b θ φ)
      = ∫ φ in Set.Ioo 0 (2 * Real.pi), tfA L Ω a b θ φ := by
    intro θ
    rw [intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have a1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), tfA L Ω a b θ φ)
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in Set.Ioo 0 (2 * Real.pi), tfA L Ω a b θ φ) :=
    intervalIntegral.integral_congr (fun θ _ => i1 θ)
  have a2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in Set.Ioo 0 (2 * Real.pi), tfA L Ω a b θ φ)
      = ∫ θ in Set.Ioo 0 Real.pi, ∫ φ in Set.Ioo 0 (2 * Real.pi), tfA L Ω a b θ φ := by
    rw [intervalIntegral.integral_of_le Real.pi_nonneg,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hint : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => tfA L Ω a b p.1 p.2)
      (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume :=
    tfA_integrableOn L Ω hΩ a b
  have hprod : (∫ p in tfBox, tfA L Ω a b p.1 p.2)
      = ∫ θ in Set.Ioo 0 Real.pi, ∫ φ in Set.Ioo 0 (2 * Real.pi), tfA L Ω a b θ φ := by
    change (∫ p in Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        tfA L Ω a b p.1 p.2) = _
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => tfA L Ω a b p.1 p.2) hint
  rw [hprod, ← a2, ← a1]
  rfl

lemma tf_entry_integral (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    tfG L Ω a b
      = ∫ p : ℝ × ℝ, tfBox.indicator (fun q : ℝ × ℝ => tfA L Ω a b q.1 q.2) p :=
  (tfG_box L Ω hΩ a b).trans
    (tf_setInt_indicator tfBox_measurable
      (fun q : ℝ × ℝ => tfA L Ω a b q.1 q.2))

lemma tf_prod (L k : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    (∏ i : Fin k, tfG L Ω (w i) (w (finRotate k i)))
      = ∫ x : Fin k → ℝ × ℝ, ∏ i : Fin k,
          tfBox.indicator
            (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i) := by
  have h1 : (∏ i : Fin k, tfG L Ω (w i) (w (finRotate k i)))
      = ∏ i : Fin k, ∫ p : ℝ × ℝ,
          tfBox.indicator
            (fun q : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) q.1 q.2) p :=
    Finset.prod_congr rfl
      (fun i _ => tf_entry_integral L Ω hΩ (w i) (w (finRotate k i)))
  rw [h1]
  exact (MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (i : Fin k) (p : ℝ × ℝ) =>
      tfBox.indicator
        (fun q : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) q.1 q.2) p)).symm

lemma tf_sum_kernel (L k : ℕ) (x : Fin k → ℝ × ℝ) (hx : ∀ i : Fin k, x i ∈ tfBox) :
    (∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      ∏ i : Fin k, tfY L (w i) (x i).1 (x i).2 *
        star (tfY L (w (finRotate k i)) (x i).1 (x i).2))
      = ((∏ i : Fin k, tfKz L (tfCd (x i) (x (finRotate k i))) : ℝ) : ℂ) := by
  have hre : ∀ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      (∏ i : Fin k, tfY L (w i) (x i).1 (x i).2 *
          star (tfY L (w (finRotate k i)) (x i).1 (x i).2))
        = (∏ i : Fin k, tfY L (w i) (x i).1 (x i).2 *
            star (tfY L (w i) (x ((finRotate k).symm i)).1
              (x ((finRotate k).symm i)).2)) := by
    intro w
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have h2 : (∏ i : Fin k, star (tfY L (w (finRotate k i)) (x i).1 (x i).2))
        = ∏ i : Fin k, star (tfY L (w i) (x ((finRotate k).symm i)).1
            (x ((finRotate k).symm i)).2) := by
      have h3 := Equiv.prod_comp (finRotate k).symm
        (fun j : Fin k => star (tfY L (w (finRotate k j)) (x j).1 (x j).2))
      simp only [Equiv.apply_symm_apply] at h3
      exact h3.symm
    rw [h2]
  have hsum : (∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        ∏ i : Fin k, tfY L (w i) (x i).1 (x i).2 *
          star (tfY L (w i) (x ((finRotate k).symm i)).1
            (x ((finRotate k).symm i)).2))
      = ∏ i : Fin k, ∑ c : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          tfY L c (x i).1 (x i).2 *
            star (tfY L c (x ((finRotate k).symm i)).1
              (x ((finRotate k).symm i)).2) :=
    (Fintype.prod_sum
      (fun (i : Fin k) (c : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) =>
        tfY L c (x i).1 (x i).2 *
          star (tfY L c (x ((finRotate k).symm i)).1
            (x ((finRotate k).symm i)).2))).symm
  have hker : ∀ i : Fin k,
      (∑ c : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          tfY L c (x i).1 (x i).2 *
            star (tfY L c (x ((finRotate k).symm i)).1
              (x ((finRotate k).symm i)).2))
        = ((tfKz L (tfCd (x i) (x ((finRotate k).symm i))) : ℝ) : ℂ) := by
    intro i
    have h1 : x i ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      simpa [tfBox] using hx i
    have h2 : x ((finRotate k).symm i)
        ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      simpa [tfBox] using hx ((finRotate k).symm i)
    have hp1 : (x i).1 ∈ Set.Ioo (0 : ℝ) Real.pi := (Set.mem_prod.mp h1).1
    have hp2 : (x ((finRotate k).symm i)).1 ∈ Set.Ioo (0 : ℝ) Real.pi :=
      (Set.mem_prod.mp h2).1
    exact tf_kernel L (x i).1 (x i).2 (x ((finRotate k).symm i)).1
      (x ((finRotate k).symm i)).2
      (le_of_lt (Set.mem_Ioo.mp hp1).1) (le_of_lt (Set.mem_Ioo.mp hp1).2)
      (le_of_lt (Set.mem_Ioo.mp hp2).1) (le_of_lt (Set.mem_Ioo.mp hp2).2)
  have hrot : (∏ i : Fin k, tfKz L (tfCd (x i) (x ((finRotate k).symm i))))
      = ∏ i : Fin k, tfKz L (tfCd (x i) (x (finRotate k i))) := by
    have h := Equiv.prod_comp (finRotate k)
      (fun j : Fin k => tfKz L (tfCd (x j) (x ((finRotate k).symm j))))
    simp only [Equiv.symm_apply_apply] at h
    rw [← h]
    exact Finset.prod_congr rfl
      (fun i _ => congrArg (tfKz L) (tfCd_symm (x (finRotate k i)) (x i)))
  calc (∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        ∏ i : Fin k, tfY L (w i) (x i).1 (x i).2 *
          star (tfY L (w (finRotate k i)) (x i).1 (x i).2))
      = ∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∏ i : Fin k, tfY L (w i) (x i).1 (x i).2 *
            star (tfY L (w i) (x ((finRotate k).symm i)).1
              (x ((finRotate k).symm i)).2) :=
        Finset.sum_congr rfl (fun w _ => hre w)
    _ = ∏ i : Fin k, ∑ c : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          tfY L c (x i).1 (x i).2 *
            star (tfY L c (x ((finRotate k).symm i)).1
              (x ((finRotate k).symm i)).2) := hsum
    _ = ∏ i : Fin k, ((tfKz L (tfCd (x i) (x ((finRotate k).symm i))) : ℝ) : ℂ) :=
        Finset.prod_congr rfl (fun i _ => hker i)
    _ = ((∏ i : Fin k, tfKz L (tfCd (x i) (x ((finRotate k).symm i))) : ℝ) : ℂ) :=
        (Complex.ofReal_prod _ _).symm
    _ = ((∏ i : Fin k, tfKz L (tfCd (x i) (x (finRotate k i))) : ℝ) : ℂ) := by
        rw [hrot]

lemma tf_key (L k : ℕ) (Ω : Set (ℝ × ℝ)) (x : Fin k → ℝ × ℝ) :
    (∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      ∏ i : Fin k, tfBox.indicator
        (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i))
      = (((tfBoxPi k).indicator
          (fun y : Fin k → ℝ × ℝ => ∏ i : Fin k,
            tfChi Ω (y i).1 (y i).2 * Real.sin (y i).1 *
              tfKz L (tfCd (y i) (y (finRotate k i)))) x : ℝ) : ℂ) := by
  by_cases hx : ∀ i : Fin k, x i ∈ tfBox
  · have hxpi : x ∈ tfBoxPi k := by
      simp only [tfBoxPi, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact hx
    have hdrop : ∀ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        (∏ i : Fin k, tfBox.indicator
            (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i))
          = ∏ i : Fin k, tfA L Ω (w i) (w (finRotate k i)) (x i).1 (x i).2 := by
      intro w
      exact Finset.prod_congr rfl
        (fun i _ => Set.indicator_of_mem (hx i)
          (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2))
    have hsplit : ∀ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        (∏ i : Fin k, tfA L Ω (w i) (w (finRotate k i)) (x i).1 (x i).2)
          = (∏ i : Fin k, ((tfChi Ω (x i).1 (x i).2 * Real.sin (x i).1 : ℝ) : ℂ)) *
              (∏ i : Fin k, tfY L (w i) (x i).1 (x i).2 *
                star (tfY L (w (finRotate k i)) (x i).1 (x i).2)) := by
      intro w
      refine (Finset.prod_congr rfl
        (fun i _ => tfA_split L Ω (w i) (w (finRotate k i)) (x i).1 (x i).2)).trans ?_
      exact Finset.prod_mul_distrib
    have hchain : (∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∏ i : Fin k, tfBox.indicator
            (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i))
        = (∏ i : Fin k, ((tfChi Ω (x i).1 (x i).2 * Real.sin (x i).1 : ℝ) : ℂ)) *
            ((∏ i : Fin k, tfKz L (tfCd (x i) (x (finRotate k i))) : ℝ) : ℂ) := by
      rw [Finset.sum_congr rfl (fun w _ => hdrop w)]
      rw [Finset.sum_congr rfl (fun w _ => hsplit w)]
      rw [← Finset.mul_sum]
      congr 1
      exact tf_sum_kernel L k x hx
    rw [hchain, Set.indicator_of_mem hxpi]
    have hC : (∏ i : Fin k, ((tfChi Ω (x i).1 (x i).2 * Real.sin (x i).1 : ℝ) : ℂ))
        = ((∏ i : Fin k, tfChi Ω (x i).1 (x i).2 * Real.sin (x i).1 : ℝ) : ℂ) :=
      (Complex.ofReal_prod _ _).symm
    rw [hC, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  · obtain ⟨j, hj⟩ := not_forall.mp hx
    have hzero : ∀ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        (∏ i : Fin k, tfBox.indicator
            (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i))
          = 0 := by
      intro w
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Set.indicator_of_notMem hj
          (fun p : ℝ × ℝ => tfA L Ω (w j) (w (finRotate k j)) p.1 p.2))
    have hsum0 : (∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        ∏ i : Fin k, tfBox.indicator
          (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i)) = 0 :=
      Finset.sum_eq_zero (fun w _ => hzero w)
    have hnx : x ∉ tfBoxPi k := by
      simp only [tfBoxPi, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact hx
    rw [hsum0, Set.indicator_of_notMem hnx]
    simp

lemma tf_indicator_prod_integrable (L k : ℕ) (Ω : Set (ℝ × ℝ))
    (hΩ : MeasurableSet Ω) (w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    MeasureTheory.Integrable (fun x : Fin k → ℝ × ℝ => ∏ i : Fin k,
      tfBox.indicator
        (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i))
      MeasureTheory.volume := by
  refine MeasureTheory.Integrable.fintype_prod (𝕜 := ℂ)
    (μ := fun _ : Fin k => (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)))
    (fun i => ?_)
  exact tf_indicator_integrable L Ω hΩ (w i) (w (finRotate k i))

lemma tf_sum_int (L k : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) :
    (∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
      ∏ i : Fin k, tfG L Ω (w i) (w (finRotate k i)))
      = (((∫ x in tfBoxPi k, ∏ i : Fin k,
            tfChi Ω (x i).1 (x i).2 * Real.sin (x i).1 *
              tfKz L (tfCd (x i) (x (finRotate k i))) : ℝ) : ℂ)) := by
  have h1 : (∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        ∏ i : Fin k, tfG L Ω (w i) (w (finRotate k i)))
      = ∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∫ x : Fin k → ℝ × ℝ, ∏ i : Fin k,
            tfBox.indicator
              (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i) :=
    Finset.sum_congr rfl (fun w _ => tf_prod L k Ω hΩ w)
  have h2 : (∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        ∫ x : Fin k → ℝ × ℝ, ∏ i : Fin k,
          tfBox.indicator
            (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i))
      = ∫ x : Fin k → ℝ × ℝ,
          ∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
            ∏ i : Fin k, tfBox.indicator
              (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i) :=
    (MeasureTheory.integral_finsetSum Finset.univ
      (fun w _ => tf_indicator_prod_integrable L k Ω hΩ w)).symm
  have h3 : (∫ x : Fin k → ℝ × ℝ,
        ∑ w : Fin k → Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
          ∏ i : Fin k, tfBox.indicator
            (fun p : ℝ × ℝ => tfA L Ω (w i) (w (finRotate k i)) p.1 p.2) (x i))
      = ∫ x : Fin k → ℝ × ℝ,
          (((tfBoxPi k).indicator
            (fun y : Fin k → ℝ × ℝ => ∏ i : Fin k,
              tfChi Ω (y i).1 (y i).2 * Real.sin (y i).1 *
                tfKz L (tfCd (y i) (y (finRotate k i)))) x : ℝ) : ℂ) := by
    congr 1
    funext x
    exact tf_key L k Ω x
  have h4 : (∫ x : Fin k → ℝ × ℝ,
        (((tfBoxPi k).indicator
          (fun y : Fin k → ℝ × ℝ => ∏ i : Fin k,
            tfChi Ω (y i).1 (y i).2 * Real.sin (y i).1 *
              tfKz L (tfCd (y i) (y (finRotate k i)))) x : ℝ) : ℂ))
      = (((∫ x : Fin k → ℝ × ℝ,
          (tfBoxPi k).indicator
            (fun y : Fin k → ℝ × ℝ => ∏ i : Fin k,
              tfChi Ω (y i).1 (y i).2 * Real.sin (y i).1 *
                tfKz L (tfCd (y i) (y (finRotate k i)))) x : ℝ) : ℂ)) :=
    integral_ofReal
  have h5 : ((∫ x : Fin k → ℝ × ℝ,
        (tfBoxPi k).indicator
          (fun y : Fin k → ℝ × ℝ => ∏ i : Fin k,
            tfChi Ω (y i).1 (y i).2 * Real.sin (y i).1 *
              tfKz L (tfCd (y i) (y (finRotate k i)))) x : ℝ) : ℂ)
      = (((∫ x in tfBoxPi k, ∏ i : Fin k,
            tfChi Ω (x i).1 (x i).2 * Real.sin (x i).1 *
              tfKz L (tfCd (x i) (x (finRotate k i))) : ℝ) : ℂ)) := by
    congr 1
    exact (tf_setInt_indicator (tfBoxPi_measurable k)
      (fun y : Fin k → ℝ × ℝ => ∏ i : Fin k,
        tfChi Ω (y i).1 (y i).2 * Real.sin (y i).1 *
          tfKz L (tfCd (y i) (y (finRotate k i))))).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

theorem main (L k : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) (hk : 1 ≤ k) :
  let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
  let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
    let l : ℕ := a.1
    let m : ℤ := (a.2 : ℤ) - (l : ℤ)
    (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
  let G : Matrix ι ι ℂ := fun a b =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ) * Y a θ φ * star (Y b θ φ) *
        (Real.sin θ : ℂ)
  let cd : ℝ × ℝ → ℝ × ℝ → ℝ := fun p q =>
    Real.sin p.1 * Real.sin q.1 * Real.cos (p.2 - q.2) + Real.cos p.1 * Real.cos q.1
  let Kz : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) / (4 * Real.pi) * (SphereLib.Slepian.legendrePoly l).eval t
  ((G ^ k).trace).re =
    ∫ w in Set.pi Set.univ
        (fun _ : Fin k => Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
      ∏ i : Fin k, Ω.indicator (fun _ => (1 : ℝ)) (w i) * Real.sin (w i).1 *
        Kz (cd (w i) (w (finRotate k i))) := by
  change ((tfG L Ω ^ k).trace).re =
    ∫ w in tfBoxPi k, ∏ i : Fin k,
      tfChi Ω (w i).1 (w i).2 * Real.sin (w i).1 *
        tfKz L (tfCd (w i) (w (finRotate k i)))
  rw [SphereLib.Slepian.Internal.KernelForm.Proof.kform_trace_cyclic (tfG L Ω) k hk,
    tf_sum_int L k Ω hΩ]
  exact Complex.ofReal_re _


end SphereLib.Internal.CapMoments.RegionTraceFormula
