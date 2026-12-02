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
import SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof
import SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay
import SphereLib.Analysis.Internal.CarlemanMoments.SliceFormula
import SphereLib.Analysis.Internal.CarlemanMoments.FourierIdentity.Proof

/-! The proof of `CarlemanMoments.BoundaryRemainder`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder.Proof


noncomputable def p095K (t : ℝ) : ℝ := 1 / (2 * Real.pi * Real.cosh (t / 2))

noncomputable def p095W (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  ∏ i : Fin (k + 1),
    p095K (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z i -
      SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z (finRotate (k + 1) i))

noncomputable def p095Maj (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  2 * (1 / Real.pi) ^ (k + 1) * ∏ i : Fin k, (1 + |z i|) * Real.exp (-|z i| / (k : ℝ))

noncomputable def p095Dec (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  (1 / Real.pi) ^ (k + 1) * Real.exp (-((∑ j : Fin k, |z j| : ℝ)) / (k : ℝ))

lemma p095_exp_abs_integrable (k : ℕ) (hk : 0 < k) :
    MeasureTheory.Integrable (fun t : ℝ => Real.exp (-|t| / (2 * (k : ℝ)))) MeasureTheory.volume := by
  have hIic : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-|t| / (2 * (k : ℝ))))
      (Set.Iic 0) MeasureTheory.volume := by
    have h : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp ((1 / (2 * (k : ℝ))) * t))
        (Set.Iic 0) MeasureTheory.volume :=
      integrableOn_exp_mul_Iic (a := 1 / (2 * (k : ℝ))) (by positivity) 0
    refine MeasureTheory.IntegrableOn.congr_fun h ?_ (by simp)
    intro t ht
    show Real.exp ((1 / (2 * (k : ℝ))) * t) = Real.exp (-|t| / (2 * (k : ℝ)))
    have ht' : t ≤ 0 := by simpa using ht
    rw [abs_of_nonpos ht', neg_neg, one_div, div_eq_mul_inv]
    congr 1
    exact mul_comm _ _
  have hIoi : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-|t| / (2 * (k : ℝ))))
      (Set.Ioi 0) MeasureTheory.volume := by
    have h : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(1 / (2 * (k : ℝ))) * t))
        (Set.Ioi 0) MeasureTheory.volume :=
      integrableOn_exp_mul_Ioi (a := -(1 / (2 * (k : ℝ)))) (by
        have h : (0:ℝ) < 1 / (2 * (k : ℝ)) := by positivity
        linarith) 0
    refine MeasureTheory.IntegrableOn.congr_fun h ?_ (by simp)
    intro t ht
    show Real.exp (-(1 / (2 * (k : ℝ))) * t) = Real.exp (-|t| / (2 * (k : ℝ)))
    have ht' : 0 ≤ t := le_of_lt (by simpa using ht)
    rw [abs_of_nonneg ht', neg_div, neg_mul, one_div, div_eq_mul_inv]
    congr 1
    congr 1
    exact mul_comm _ _
  have hunion : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-|t| / (2 * (k : ℝ))))
      (Set.Iic 0 ∪ Set.Ioi 0) MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.union hIic hIoi
  rw [Set.Iic_union_Ioi] at hunion
  exact MeasureTheory.integrableOn_univ.mp hunion

lemma p095_oneD_integrable (k : ℕ) (hk : 0 < k) :
    MeasureTheory.Integrable (fun t : ℝ => (1 + |t|) * Real.exp (-|t| / (k : ℝ)))
      MeasureTheory.volume := by
  have h2 : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-|t| / (2 * (k : ℝ))))
      MeasureTheory.volume := p095_exp_abs_integrable k hk
  have hg : MeasureTheory.Integrable
      (fun t : ℝ => (1 + 2 * (k : ℝ)) * Real.exp (-|t| / (2 * (k : ℝ)))) MeasureTheory.volume :=
    h2.const_mul _
  refine MeasureTheory.Integrable.mono' hg ?_ ?_
  · fun_prop
  · apply Filter.Eventually.of_forall
    intro t
    have hnonneg : 0 ≤ (1 + |t|) * Real.exp (-|t| / (k : ℝ)) := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hA : (0:ℝ) ≤ |t| / (2 * (k : ℝ)) := by positivity
    have hexp : |t| / (2 * (k : ℝ)) ≤ Real.exp (|t| / (2 * (k : ℝ))) :=
      le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) (Real.add_one_le_exp _)
    have hle1 : |t| ≤ 2 * (k : ℝ) * Real.exp (|t| / (2 * (k : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hexp
        (le_of_lt (by positivity : (0:ℝ) < 2 * (k : ℝ)))
      have hc : 2 * (k : ℝ) * (|t| / (2 * (k : ℝ))) = |t| := by
        field_simp
      rw [hc] at hm
      exact hm
    have hmul : |t| * Real.exp (-|t| / (2 * (k : ℝ))) ≤ 2 * (k : ℝ) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).2 hle1
    have hexp1 : Real.exp (-|t| / (2 * (k : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : -|t| / (2 * (k : ℝ)) = -(|t| / (2 * (k : ℝ))) := by
        rw [neg_div]
      rw [this]
      exact neg_nonpos_of_nonneg hA
    have hfirst : (1 + |t|) * Real.exp (-|t| / (2 * (k : ℝ))) ≤ 1 + 2 * (k : ℝ) := by
      have h1 : (1 + |t|) * Real.exp (-|t| / (2 * (k : ℝ)))
          = Real.exp (-|t| / (2 * (k : ℝ))) + |t| * Real.exp (-|t| / (2 * (k : ℝ))) := by ring
      rw [h1]
      linarith
    have hcomb : (1 + |t|) * Real.exp (-|t| / (k : ℝ))
        = ((1 + |t|) * Real.exp (-|t| / (2 * (k : ℝ)))) * Real.exp (-|t| / (2 * (k : ℝ))) := by
      have hs : -|t| / (2 * (k : ℝ)) + -|t| / (2 * (k : ℝ)) = -|t| / (k : ℝ) := by
        field_simp
        ring
      have hsplit : Real.exp (-|t| / (k : ℝ))
          = Real.exp (-|t| / (2 * (k : ℝ))) * Real.exp (-|t| / (2 * (k : ℝ))) := by
        rw [← Real.exp_add, hs]
      rw [hsplit, mul_assoc]
    rw [hcomb]
    exact mul_le_mul_of_nonneg_right hfirst (le_of_lt (Real.exp_pos _))

lemma p095Maj_nonneg (k : ℕ) (z : Fin k → ℝ) : 0 ≤ p095Maj k z := by
  unfold p095Maj
  positivity

lemma p095Dec_nonneg (k : ℕ) (z : Fin k → ℝ) : 0 ≤ p095Dec k z := by
  unfold p095Dec
  positivity

lemma p095Maj_integrable (k : ℕ) (hk : 0 < k) :
    MeasureTheory.Integrable (p095Maj k) MeasureTheory.volume := by
  have hf : ∀ i : Fin k,
      MeasureTheory.Integrable (fun t : ℝ => (1 + |t|) * Real.exp (-|t| / (k : ℝ)))
        MeasureTheory.volume := fun i => p095_oneD_integrable k hk
  have hprod : MeasureTheory.Integrable
      (fun z : Fin k → ℝ => ∏ i : Fin k, (1 + |z i|) * Real.exp (-|z i| / (k : ℝ)))
      MeasureTheory.volume :=
    MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : Fin k => (MeasureTheory.volume : MeasureTheory.Measure ℝ)) hf
  have hconst : MeasureTheory.Integrable
      (fun z : Fin k → ℝ =>
        (2 * (1 / Real.pi) ^ (k + 1)) * ∏ i : Fin k, (1 + |z i|) * Real.exp (-|z i| / (k : ℝ)))
      MeasureTheory.volume := hprod.const_mul _
  convert hconst using 1
  funext z
  rfl

lemma p095Dec_eq_prod (k : ℕ) (_hk : 0 < k) (z : Fin k → ℝ) :
    p095Dec k z = (1 / Real.pi) ^ (k + 1) * ∏ j : Fin k, Real.exp (-|z j| / (k : ℝ)) := by
  unfold p095Dec
  congr 1
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

lemma p095Maj_eq (k : ℕ) (hk : 0 < k) (z : Fin k → ℝ) :
    p095Maj k z = 2 * (∏ j : Fin k, (1 + |z j|)) * p095Dec k z := by
  unfold p095Maj
  rw [p095Dec_eq_prod k hk z, Finset.prod_mul_distrib]
  ring

lemma p095K_pos (t : ℝ) : 0 < p095K t := by
  unfold p095K
  positivity

lemma p095K_nonneg (t : ℝ) : 0 ≤ p095K t := le_of_lt (p095K_pos t)

lemma p095W_nonneg (k : ℕ) (z : Fin k → ℝ) : 0 ≤ p095W k z := by
  unfold p095W
  exact Finset.prod_nonneg (fun i _ => p095K_nonneg _)

lemma p095V_castSucc (k : ℕ) (z : Fin k → ℝ) (j : Fin k) :
    SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z (Fin.castSucc j) = z j :=
  SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex_castSucc j

lemma p095V_last (k : ℕ) (z : Fin k → ℝ) :
    SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z (Fin.last k) = 0 :=
  SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex_last

lemma p095W_exp_le (k : ℕ) (hk : 2 ≤ k + 1) (z : Fin k → ℝ) (j : Fin k) :
    p095W k z ≤ (1 / Real.pi) ^ (k + 1) * Real.exp (-|z j|) := by
  have h := SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay.main (k + 1) hk
    (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z) (Fin.castSucc j) (Fin.last k)
  have h1 : |SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z (Fin.castSucc j)
      - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z (Fin.last k)| = |z j| := by
    rw [p095V_castSucc, p095V_last, sub_zero]
  change p095W k z ≤ (1 / Real.pi) ^ (k + 1) * Real.exp (-|z j|)
  rw [← h1]
  exact h

lemma p095W_exp_geomean (k : ℕ) (hk : 2 ≤ k + 1) (z : Fin k → ℝ) :
    p095W k z ≤ p095Dec k z := by
  unfold p095Dec
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    positivity
  have hW : 0 ≤ p095W k z := p095W_nonneg k z
  have hle : ∀ j : Fin k, p095W k z ≤ (1 / Real.pi) ^ (k + 1) * Real.exp (-|z j|) :=
    fun j => p095W_exp_le k hk z j
  have hR : 0 ≤ (1 / Real.pi) ^ (k + 1) *
      Real.exp (-((∑ j : Fin k, |z j| : ℝ)) / (k : ℝ)) := by positivity
  have hpow : (p095W k z) ^ k ≤ ((1 / Real.pi) ^ (k + 1) *
      Real.exp (-((∑ j : Fin k, |z j| : ℝ)) / (k : ℝ))) ^ k := by
    have h1 : (p095W k z) ^ k = ∏ _j : Fin k, p095W k z := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (∏ j : Fin k, ((1 / Real.pi) ^ (k + 1) * Real.exp (-|z j|)))
        = ((1 / Real.pi) ^ (k + 1)) ^ k * Real.exp (-((∑ j : Fin k, |z j| : ℝ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h2a : (∏ j : Fin k, Real.exp (-|z j|)) = Real.exp (-((∑ j : Fin k, |z j| : ℝ))) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.sum_neg_distrib]
      rw [h2a]
    have h3 : (p095W k z) ^ k ≤ ∏ j : Fin k, ((1 / Real.pi) ^ (k + 1) * Real.exp (-|z j|)) := by
      rw [h1]
      gcongr
      exact hle _
    have h4 : ((1 / Real.pi) ^ (k + 1) * Real.exp (-((∑ j : Fin k, |z j| : ℝ)) / (k : ℝ))) ^ k
        = ((1 / Real.pi) ^ (k + 1)) ^ k * Real.exp (-((∑ j : Fin k, |z j| : ℝ))) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1
      have : ((k : ℝ)) * (-((∑ j : Fin k, |z j| : ℝ)) / (k : ℝ)) = -((∑ j : Fin k, |z j| : ℝ)) := by
        field_simp
      rw [this]
    rw [h2] at h3
    rw [h4]
    exact h3
  exact (pow_le_pow_iff_left₀ hW hR (by omega : k ≠ 0)).mp hpow

lemma p095_one_le_prod {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (s : Finset (Fin k)) :
    1 ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have h1 : (1:ℝ) ≤ 1 + a j := by linarith [ha j]
    have h2 : (0:ℝ) ≤ ∏ i ∈ s, (1 + a i) :=
      Finset.prod_nonneg (fun i _ => by have := ha i; linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]

lemma p095_sum_le_prod {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin k, a i) ≤ ∏ i : Fin k, (1 + a i) := by
  classical
  have key : ∀ (s : Finset (Fin k)), (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 + a i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      have hp := p095_one_le_prod a ha s
      nlinarith [ha j, mul_nonneg (ha j) (le_trans (by norm_num : (0:ℝ) ≤ 1) hp)]
  exact key Finset.univ

lemma p095_span_nonneg (k : ℕ) (hk : 0 < k) (z : Fin k → ℝ) :
    0 ≤ SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z := by
  have key : ∀ a b : ℝ, 0 ≤ max 0 a - min 0 b := by
    intro a b
    have h1 : (0:ℝ) ≤ max 0 a := le_max_left 0 a
    have h2 : min 0 b ≤ (0:ℝ) := min_le_left 0 b
    linarith
  exact key _ _

lemma p095_span_le (k : ℕ) (hk : 0 < k) (z : Fin k → ℝ) :
    SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z ≤ 2 * (∑ j : Fin k, |z j|) := by
  have hS : (0:ℝ) ≤ ∑ j : Fin k, |z j| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hsup : Finset.univ.sup' (⟨⟨0, hk⟩, Finset.mem_univ _⟩) z ≤ (∑ j : Fin k, |z j|) := by
    apply Finset.sup'_le
    intro b hb
    exact le_trans (le_abs_self (z b))
      (Finset.single_le_sum (fun i _ => abs_nonneg (z i)) (Finset.mem_univ b))
  have hinf : -((∑ j : Fin k, |z j|)) ≤ Finset.univ.inf' (⟨⟨0, hk⟩, Finset.mem_univ _⟩) z := by
    apply Finset.le_inf'
    intro b hb
    have : -((∑ j : Fin k, |z j|)) ≤ -|z b| := by
      have := Finset.single_le_sum (fun i _ => abs_nonneg (z i)) (Finset.mem_univ b)
      linarith
    exact le_trans this (neg_abs_le (z b))
  have key : ∀ a b : ℝ, a ≤ (∑ j : Fin k, |z j|) →
      -((∑ j : Fin k, |z j|)) ≤ b → max 0 a - min 0 b ≤ 2 * (∑ j : Fin k, |z j|) := by
    intro a b ha hb
    have h1 : max 0 a ≤ (∑ j : Fin k, |z j|) := max_le (by linarith) ha
    have h2 : -((∑ j : Fin k, |z j|)) ≤ min 0 b := le_min (by linarith) hb
    linarith
  exact key _ _ hsup hinf

lemma p095Maj_prod_eq (k : ℕ) (hk : 0 < k) (z : Fin k → ℝ) :
    p095Maj k z = 2 * (∏ j : Fin k, (1 + |z j|)) * p095Dec k z :=
  p095Maj_eq k hk z

lemma p095W_le_maj (k : ℕ) (hk : 2 ≤ k + 1) (z : Fin k → ℝ) :
    p095W k z ≤ p095Maj k z := by
  have hk0 : 0 < k := by omega
  have h1 : p095W k z ≤ p095Dec k z := p095W_exp_geomean k hk z
  have hP : 1 ≤ ∏ j : Fin k, (1 + |z j|) :=
    p095_one_le_prod (fun j => |z j|) (fun i => abs_nonneg _) Finset.univ
  have h2 : (1:ℝ) ≤ 2 * ∏ j : Fin k, (1 + |z j|) := by nlinarith
  have h3 : 0 ≤ p095Dec k z := p095Dec_nonneg k z
  rw [p095Maj_prod_eq k hk0 z]
  exact le_trans h1 (by
    have := mul_le_mul_of_nonneg_right h2 h3
    simpa [one_mul] using this)

lemma p095_min_le_maj (k : ℕ) (hk : 2 ≤ k + 1) (z : Fin k → ℝ) (ℓ : ℝ) (_hℓ : 0 ≤ ℓ) :
    min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k (by omega : 0 < k) z) *
      p095W k z ≤ p095Maj k z := by
  have hk0 : 0 < k := by omega
  have hs : 0 ≤ SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk0 z :=
    p095_span_nonneg k hk0 z
  have hmin : min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk0 z)
      ≤ 2 * (∏ j : Fin k, (1 + |z j|)) := by
    have h1 : min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk0 z)
        ≤ SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk0 z := min_le_right _ _
    have h2 : SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk0 z
        ≤ 2 * (∑ j : Fin k, |z j|) := p095_span_le k hk0 z
    have h3 : (2:ℝ) * (∑ j : Fin k, |z j|) ≤ 2 * (∏ j : Fin k, (1 + |z j|)) :=
      mul_le_mul_of_nonneg_left (p095_sum_le_prod (fun j => |z j|) (fun i => abs_nonneg _))
        (by norm_num)
    exact le_trans h1 (le_trans h2 h3)
  have hW : p095W k z ≤ p095Dec k z := p095W_exp_geomean k hk z
  have hW0 : 0 ≤ p095W k z := p095W_nonneg k z
  have hP0 : (0:ℝ) ≤ 2 * (∏ j : Fin k, (1 + |z j|)) := by positivity
  rw [p095Maj_prod_eq k hk0 z]
  exact mul_le_mul hmin hW hW0 hP0

lemma p095V_cont {k : ℕ} (i : Fin (k + 1)) :
    Continuous (fun z : Fin k → ℝ => SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z i) := by
  by_cases h : i.val < k
  · have h1 : (fun z : Fin k → ℝ =>
        SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z i) = fun z => z ⟨i.val, h⟩ :=
      funext (fun z => SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex_lt h)
    rw [h1]
    exact continuous_apply _
  · have h1 : (fun z : Fin k → ℝ =>
        SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex z i) = fun _ => (0:ℝ) :=
      funext (fun z => by
        unfold SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Vertex
        exact dif_neg h)
    rw [h1]
    exact continuous_const

lemma p095K_cont : Continuous p095K := by
  unfold p095K
  refine Continuous.div continuous_const ?_ ?_
  · fun_prop
  · intro x
    have h : 0 < Real.cosh (x / 2) := Real.cosh_pos _
    positivity

lemma p095W_cont (k : ℕ) : Continuous (p095W k) := by
  unfold p095W
  refine continuous_finsetProd Finset.univ (fun i _ => ?_)
  exact p095K_cont.comp ((p095V_cont i).sub (p095V_cont (finRotate (k + 1) i)))

lemma p095Span_cont (k : ℕ) (hk : 0 < k) :
    Continuous (fun z : Fin k → ℝ =>
      SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) := by
  have h1 : Continuous (fun z : Fin k → ℝ =>
      Finset.univ.sup' (⟨⟨0, hk⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k)).Nonempty) z) :=
    Continuous.finset_sup'_apply _ (fun i _ => continuous_apply i)
  have h2 : Continuous (fun z : Fin k → ℝ =>
      Finset.univ.inf' (⟨⟨0, hk⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k)).Nonempty) z) :=
    Continuous.finset_inf'_apply _ (fun i _ => continuous_apply i)
  show Continuous (fun z : Fin k → ℝ =>
    max 0 (Finset.univ.sup' (⟨⟨0, hk⟩, Finset.mem_univ _⟩) z) -
      min 0 (Finset.univ.inf' (⟨⟨0, hk⟩, Finset.mem_univ _⟩) z))
  exact (continuous_const.max h1).sub (continuous_const.min h2)

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, ∀ ℓ : ℝ, 0 ≤ ℓ →
  |(∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, 1 / (2 * Real.pi * Real.cosh ((x i - x (finRotate n i)) / 2)))
    - ℓ * (∫ z : Fin (n - 1) → ℝ,
      ∏ i : Fin n,
        1 / (2 * Real.pi * Real.cosh
          (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0)) / 2)))| ≤ C := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hk : 0 < k := by omega
  refine ⟨∫ z : Fin k → ℝ, p095Maj k z, ?_⟩
  intro ℓ hℓ
  have hP : (∫ x in Set.pi Set.univ (fun _ : Fin (k + 1) => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin (k + 1), 1 / (2 * Real.pi * Real.cosh ((x i - x (finRotate (k + 1) i)) / 2)))
      = ∫ z : Fin k → ℝ,
        max 0 (ℓ - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z :=
    SphereLib.Analysis.Internal.CarlemanMoments.SliceFormula.main (k + 1) hn ℓ hℓ
      (fun t : ℝ => 1 / (2 * Real.pi * Real.cosh (t / 2)))
      SphereLib.Analysis.Internal.CarlemanMoments.FourierIdentity.Proof.p096_kernel_continuous
  have hJ : (∫ z : Fin (k + 1 - 1) → ℝ,
      ∏ i : Fin (k + 1),
        1 / (2 * Real.pi * Real.cosh
          (((if h : i.val < k + 1 - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate (k + 1) i).val < k + 1 - 1 then
              z ⟨(finRotate (k + 1) i).val, h⟩ else 0)) / 2)))
      = ∫ z : Fin k → ℝ, p095W k z := rfl
  have hW_nonneg : ∀ z : Fin k → ℝ, 0 ≤ p095W k z := p095W_nonneg k
  have hW_int : MeasureTheory.Integrable (p095W k) MeasureTheory.volume := by
    refine MeasureTheory.Integrable.mono' (p095Maj_integrable k hk) ?_ ?_
    · exact (p095W_cont k).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (hW_nonneg z)]
        exact p095W_le_maj k hn z)
  have hF_int : MeasureTheory.Integrable
      (fun z : Fin k → ℝ =>
        max 0 (ℓ - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z)
      MeasureTheory.volume := by
    refine MeasureTheory.Integrable.mono' (hW_int.const_mul ℓ) ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      exact (continuous_const.max
          ((continuous_const).sub (p095Span_cont k hk))).mul (p095W_cont k)
    · exact Filter.Eventually.of_forall (fun z => by
        have h1 : 0 ≤ max 0 (ℓ - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z)
            * p095W k z :=
          mul_nonneg (le_max_left _ _) (hW_nonneg z)
        rw [Real.norm_of_nonneg h1]
        have h2 : max 0 (ℓ - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) ≤ ℓ :=
          max_le (by linarith)
            (by linarith [p095_span_nonneg k hk z])
        exact mul_le_mul_of_nonneg_right h2 (hW_nonneg z))
  have hG_int : MeasureTheory.Integrable
      (fun z : Fin k → ℝ =>
        min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z)
      MeasureTheory.volume := by
    refine MeasureTheory.Integrable.mono' (p095Maj_integrable k hk) ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      exact (continuous_const.min (p095Span_cont k hk)).mul (p095W_cont k)
    · exact Filter.Eventually.of_forall (fun z => by
        have h1 : 0 ≤ min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z)
            * p095W k z :=
          mul_nonneg (le_min hℓ (p095_span_nonneg k hk z)) (hW_nonneg z)
        rw [Real.norm_of_nonneg h1]
        exact p095_min_le_maj k hn z ℓ hℓ)
  have hsum : ∀ z : Fin k → ℝ,
      max 0 (ℓ - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z +
        min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z
        = ℓ * p095W k z := by
    intro z
    have hs : 0 ≤ SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z :=
      p095_span_nonneg k hk z
    have h1 : max 0 (ℓ - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z)
        + min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) = ℓ := by
      by_cases h : 0 ≤ ℓ - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z
      · rw [max_eq_right h, min_eq_right (by linarith)]
        linarith
      · rw [max_eq_left (by linarith), min_eq_left (by linarith), zero_add]
    rw [← add_mul, h1]
  have hconj := MeasureTheory.integral_congr_ae
    (MeasureTheory.ae_of_all MeasureTheory.volume hsum)
  have hmul : (∫ z : Fin k → ℝ, ℓ * p095W k z) = ℓ * ∫ z : Fin k → ℝ, p095W k z := by
    have h : (∫ z : Fin k → ℝ, ℓ • p095W k z) = ℓ • ∫ z : Fin k → ℝ, p095W k z :=
      MeasureTheory.integral_smul ℓ (p095W k)
    simpa [smul_eq_mul] using h
  have hI2 : (∫ z : Fin k → ℝ,
        max 0 (ℓ - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z)
      = (ℓ * ∫ z : Fin k → ℝ, p095W k z)
        - (∫ z : Fin k → ℝ,
          min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z) := by
    have hadd := MeasureTheory.integral_add hF_int hG_int
    have h1 : (∫ z : Fin k → ℝ,
          max 0 (ℓ - SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z)
        + (∫ z : Fin k → ℝ,
          min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z)
        = (ℓ * ∫ z : Fin k → ℝ, p095W k z) := by
      rw [← hadd, hconj, hmul]
    exact eq_sub_iff_add_eq.mpr h1
  rw [hP, hJ, hI2]
  have hr : ((ℓ * ∫ z : Fin k → ℝ, p095W k z)
      - (∫ z : Fin k → ℝ,
        min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z))
      - (ℓ * ∫ z : Fin k → ℝ, p095W k z)
      = -(∫ z : Fin k → ℝ,
        min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z) := by ring
  rw [hr, abs_neg]
  have hnn : 0 ≤ ∫ z : Fin k → ℝ,
      min ℓ (SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.p109Span k hk z) * p095W k z :=
    MeasureTheory.integral_nonneg
      (fun z => mul_nonneg (le_min hℓ (p095_span_nonneg k hk z)) (hW_nonneg z))
  rw [abs_of_nonneg hnn]
  exact MeasureTheory.integral_mono_of_nonneg
    (MeasureTheory.ae_of_all MeasureTheory.volume
      (fun z => mul_nonneg (le_min hℓ (p095_span_nonneg k hk z)) (hW_nonneg z)))
    (p095Maj_integrable k hk)
    (MeasureTheory.ae_of_all MeasureTheory.volume
      (fun z => p095_min_le_maj k hn z ℓ hℓ))


end SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder.Proof
