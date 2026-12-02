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

/-! The proof of `CarlemanMoments.CyclicConvolution`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution.Proof

-- cyclicConvolution_whole: cyclic integral = convolution power for bounded continuous L1 kernels.
-- Chunk 1: definitions and pointwise product identities.

noncomputable def cnv (k : ℝ → ℝ) : ℕ → ℝ → ℝ :=
  Nat.rec (motive := fun _ : ℕ => ℝ → ℝ) k (fun _ f x => ∫ y : ℝ, f y * k (x - y))

theorem cnv_succ (k : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    cnv k (q + 1) x = ∫ y : ℝ, cnv k q y * k (x - y) := rfl

noncomputable def ocInt (k : ℝ → ℝ) : (p : ℕ) → ℝ → (Fin p → ℝ) → ℝ
  | 0, t, _ => k t
  | q + 1, t, z => k (t - z 0) * ocInt k q (z 0) (fun j : Fin q => z j.succ)

theorem ocInt_zero (k : ℝ → ℝ) (t : ℝ) (z : Fin 0 → ℝ) : ocInt k 0 t z = k t := rfl

theorem ocInt_succ (k : ℝ → ℝ) (q : ℕ) (t : ℝ) (z : Fin (q + 1) → ℝ) :
    ocInt k (q + 1) t z = k (t - z 0) * ocInt k q (z 0) (fun j : Fin q => z j.succ) := rfl

def vext (p : ℕ) (z : Fin p → ℝ) : Fin (p + 1) → ℝ :=
  fun i => if h : i.val < p then z ⟨i.val, h⟩ else 0

theorem vext_of_lt {p : ℕ} (z : Fin p → ℝ) {i : Fin (p + 1)} (h : i.val < p) :
    vext p z i = z ⟨i.val, h⟩ := by
  simp only [vext]
  split_ifs
  rfl

theorem vext_of_not_lt {p : ℕ} (z : Fin p → ℝ) {i : Fin (p + 1)} (h : ¬ i.val < p) :
    vext p z i = 0 := by
  simp only [vext]
  split_ifs
  rfl

theorem vext_self {p : ℕ} (z : Fin p → ℝ) (i : Fin p) : vext p z i.castSucc = z i := by
  rw [vext_of_lt z i.is_lt]
  rfl

theorem vext_zero_dom (z : Fin 0 → ℝ) (i : Fin 1) : vext 0 z i = 0 :=
  vext_of_not_lt z (by simp)

theorem vext_last {p : ℕ} (z : Fin p → ℝ) : vext p z (Fin.last p) = 0 := by
  rw [vext_of_not_lt z]
  simp

theorem vext_zero {p : ℕ} (z : Fin (p + 1) → ℝ) : vext (p + 1) z 0 = z 0 := by
  have h : (0 : Fin (p + 2)) = (0 : Fin (p + 1)).castSucc := rfl
  rw [h, vext_self]

theorem vext_succ {p : ℕ} (z : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    vext (p + 1) z i.succ = vext p (fun j : Fin p => z j.succ) i := by
  by_cases h : i.val < p
  · rw [vext_of_lt z (by simpa using Nat.succ_lt_succ h),
      vext_of_lt _ h]
    rfl
  · rw [vext_of_not_lt z (by simpa using h), vext_of_not_lt _ h]

/-- The path product from `z 0` through the points of `z` down to 0 equals `ocInt`. -/
theorem path_prod (k : ℝ → ℝ) :
    ∀ (m : ℕ) (z : Fin (m + 1) → ℝ),
      (∏ i : Fin (m + 1), k (vext (m + 1) z i.castSucc - vext (m + 1) z i.succ))
        = ocInt k m (z 0) (fun j : Fin m => z j.succ)
  | 0, z => by
    rw [Fin.prod_univ_one, ocInt_zero, vext_self, vext_succ, vext_zero_dom]
    ring_nf
  | m + 1, z => by
    set u : Fin (m + 1) → ℝ := fun j => z j.succ with hu
    have hsplit := Fin.prod_univ_succ
      (fun i : Fin (m + 2) => k (vext (m + 2) z i.castSucc - vext (m + 2) z i.succ))
    rw [hsplit]
    have hz : vext (m + 2) z (0 : Fin (m + 2)).castSucc = z 0 := vext_self z 0
    have hzs : vext (m + 2) z (0 : Fin (m + 2)).succ = u 0 := by
      rw [vext_succ, vext_zero]
    rw [hz, hzs]
    have hterm : ∀ j : Fin (m + 1),
        k (vext (m + 2) z j.succ.castSucc - vext (m + 2) z j.succ.succ)
          = k (vext (m + 1) u j.castSucc - vext (m + 1) u j.succ) := by
      intro j
      have a1 : vext (m + 2) z j.succ.castSucc = u j := by
        rw [vext_self]
      have a2 : vext (m + 2) z j.succ.succ = vext (m + 1) u j.succ := by
        rw [vext_succ]
      rw [a1, a2, vext_self]
    have hp : (∏ j : Fin (m + 1),
        k (vext (m + 2) z j.succ.castSucc - vext (m + 2) z j.succ.succ))
        = (∏ j : Fin (m + 1), k (vext (m + 1) u j.castSucc - vext (m + 1) u j.succ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hterm j
    rw [hp]
    rw [path_prod k m u]
    rw [ocInt_succ]

/-- The cyclic product over the extended vector equals the closed path through 0. -/
theorem cyclic_prod (k : ℝ → ℝ) (m : ℕ) (z : Fin (m + 1) → ℝ) :
    (∏ i : Fin (m + 2), k (vext (m + 1) z i - vext (m + 1) z (finRotate (m + 2) i)))
      = k (0 - z 0) * ocInt k m (z 0) (fun j : Fin m => z j.succ) := by
  set u : Fin m → ℝ := fun j => z j.succ with hu
  have hsplit := Fin.prod_univ_castSucc
    (fun i : Fin (m + 2) => k (vext (m + 1) z i - vext (m + 1) z (finRotate (m + 2) i)))
  rw [hsplit]
  have hrot : ∀ i : Fin (m + 1), finRotate (m + 2) i.castSucc = i.succ := by
    intro i
    have h1 : i.castSucc = (⟨i.val, i.is_lt.trans (Nat.lt_succ_self _)⟩ : Fin (m + 2)) := rfl
    rw [h1, finRotate_of_lt i.is_lt]
    rfl
  have hterm : ∀ i : Fin (m + 1),
      k (vext (m + 1) z i.castSucc - vext (m + 1) z (finRotate (m + 2) i.castSucc))
        = k (vext (m + 1) z i.castSucc - vext (m + 1) z i.succ) := by
    intro i
    rw [hrot]
  have hp : (∏ i : Fin (m + 1),
      k (vext (m + 1) z i.castSucc - vext (m + 1) z (finRotate (m + 2) i.castSucc)))
      = (∏ i : Fin (m + 1), k (vext (m + 1) z i.castSucc - vext (m + 1) z i.succ)) :=
    Finset.prod_congr rfl (fun i _ => hterm i)
  rw [hp, path_prod]
  have hlast : finRotate (m + 2) (Fin.last (m + 1)) = 0 := finRotate_last
  rw [hlast, vext_last, vext_zero, hu]
  ring_nf

-- ===== measure theory layer =====

noncomputable def AK (k : ℝ → ℝ) : ENNReal :=
  ∫⁻ x : ℝ, ‖k x‖ₑ ∂MeasureTheory.volume

def peelE (q : ℕ) : (Fin (q + 1) → ℝ) ≃ᵐ ℝ × (Fin q → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0

theorem ocInt_cont_pair (k : ℝ → ℝ) (hk : Continuous k) :
    ∀ q : ℕ, Continuous (fun p : ℝ × (Fin q → ℝ) => ocInt k q p.1 p.2)
  | 0 => by
    change Continuous (fun p : ℝ × (Fin 0 → ℝ) => k p.1)
    exact hk.comp continuous_fst
  | q + 1 => by
    change Continuous (fun p : ℝ × (Fin (q + 1) → ℝ) =>
        k (p.1 - p.2 0) * ocInt k q (p.2 0) (fun j : Fin q => p.2 j.succ))
    have ih := ocInt_cont_pair k hk q
    have h2 : Continuous (fun p : ℝ × (Fin (q + 1) → ℝ) => (p.2 0, fun j : Fin q => p.2 j.succ)) :=
      Continuous.prodMk ((continuous_apply 0).comp continuous_snd)
        (continuous_pi (fun j => (continuous_apply j.succ).comp continuous_snd))
    exact (hk.comp (continuous_fst.sub ((continuous_apply 0).comp continuous_snd))).mul
      (ih.comp h2)

theorem ocInt_cont (k : ℝ → ℝ) (hk : Continuous k) (q : ℕ) (t : ℝ) :
    Continuous (fun z : Fin q → ℝ => ocInt k q t z) :=
  (ocInt_cont_pair k hk q).comp (continuous_const.prodMk continuous_id)

theorem ocInt_succ_comp (k : ℝ → ℝ) (q : ℕ) (t : ℝ) (p : ℝ × (Fin q → ℝ)) :
    ocInt k (q + 1) t ((peelE q).symm p)
      = k (t - p.1) * ocInt k q (p.1) (fun j => p.2 j) := by
  have h1 : (peelE q).symm p 0 = p.1 := by
    simp [peelE, Fin.insertNthEquiv, Fin.insertNth_apply_same]
  have h2 : ∀ j : Fin q, (peelE q).symm p j.succ = p.2 j := by
    intro j
    simp [peelE, Fin.insertNthEquiv, Fin.insertNth_apply_succAbove]
  rw [ocInt_succ, h1]
  congr 1

theorem ocInt_lintegral_le (k : ℝ → ℝ) (hk : Continuous k) (M : ℝ) (hM : ∀ x, |k x| ≤ M) :
    ∀ (q : ℕ) (t : ℝ),
      ∫⁻ z : Fin q → ℝ, ‖ocInt k q t z‖ₑ ∂MeasureTheory.volume
        ≤ ENNReal.ofReal M * AK k ^ q := by
  intro q
  induction q with
  | zero =>
    intro t
    have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]
      simp
    rw [MeasureTheory.lintegral_unique]
    simp only [ocInt_zero, hvol, mul_one, pow_zero]
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hM t)
  | succ q ih =>
    intro t
    have htr : ∫⁻ z : Fin (q + 1) → ℝ, ‖ocInt k (q + 1) t z‖ₑ ∂MeasureTheory.volume
        = ∫⁻ p : ℝ × (Fin q → ℝ), ‖ocInt k (q + 1) t ((peelE q).symm p)‖ₑ
            ∂MeasureTheory.volume := by
      symm
      rw [← MeasureTheory.MeasurePreserving.lintegral_comp_emb
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).measurableEmbedding
        (fun p => ‖ocInt k (q + 1) t ((peelE q).symm p)‖ₑ)]
      apply MeasureTheory.lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun a => by
        simp [peelE, MeasurableEquiv.symm_apply_apply])
    rw [htr]
    have hcongr : (fun p : ℝ × (Fin q → ℝ) => ‖ocInt k (q + 1) t ((peelE q).symm p)‖ₑ)
        = (fun p : ℝ × (Fin q → ℝ) => ‖k (t - p.1) * ocInt k q p.1 (fun j => p.2 j)‖ₑ) := by
      funext p
      rw [ocInt_succ_comp]
    rw [hcongr]
    have hmeas : AEMeasurable
        (fun p : ℝ × (Fin q → ℝ) => ‖k (t - p.1) * ocInt k q p.1 (fun j => p.2 j)‖ₑ)
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
      have h1 : Continuous (fun p : ℝ × (Fin q → ℝ) => k (t - p.1)) :=
        hk.comp (continuous_const.sub continuous_fst)
      have h2 : Continuous (fun p : ℝ × (Fin q → ℝ) => ocInt k q p.1 (fun j => p.2 j)) :=
        ocInt_cont_pair k hk q
      exact (continuous_enorm.comp (h1.mul h2)).aemeasurable
    change ∫⁻ p : ℝ × (Fin q → ℝ),
        ‖k (t - p.1) * ocInt k q p.1 (fun j => p.2 j)‖ₑ
          ∂(MeasureTheory.volume.prod MeasureTheory.volume) ≤ _
    rw [MeasureTheory.lintegral_prod _ hmeas]
    have hinner : ∀ s : ℝ, ∫⁻ u : Fin q → ℝ,
          ‖k (t - s) * ocInt k q s (fun j => u j)‖ₑ ∂MeasureTheory.volume
          = ‖k (t - s)‖ₑ * ∫⁻ u : Fin q → ℝ, ‖ocInt k q s (fun j => u j)‖ₑ
            ∂MeasureTheory.volume := by
      intro s
      simp only [enorm_mul]
      exact MeasureTheory.lintegral_const_mul (‖k (t - s)‖ₑ)
        ((continuous_enorm.comp (ocInt_cont k hk q s)).measurable)
    simp only [hinner]
    have hmono : ∀ s : ℝ,
        ‖k (t - s)‖ₑ * ∫⁻ u : Fin q → ℝ, ‖ocInt k q s (fun j => u j)‖ₑ ∂MeasureTheory.volume
          ≤ ‖k (t - s)‖ₑ * (ENNReal.ofReal M * AK k ^ q) := by
      intro s
      gcongr
      exact ih s
    refine le_trans (MeasureTheory.lintegral_mono hmono) ?_
    have hm : Measurable (fun s : ℝ => ‖k (t - s)‖ₑ) :=
      (continuous_enorm.comp (hk.comp (continuous_const.sub continuous_id))).measurable
    have hmul : ∫⁻ s : ℝ, ‖k (t - s)‖ₑ * (ENNReal.ofReal M * AK k ^ q) ∂MeasureTheory.volume
        = (∫⁻ s : ℝ, ‖k (t - s)‖ₑ ∂MeasureTheory.volume) * (ENNReal.ofReal M * AK k ^ q) :=
      MeasureTheory.lintegral_mul_const (ENNReal.ofReal M * AK k ^ q) hm
    rw [hmul]
    have hrefl : ∫⁻ s : ℝ, ‖k (t - s)‖ₑ ∂MeasureTheory.volume = AK k :=
      MeasureTheory.MeasurePreserving.lintegral_comp_emb
        (MeasureTheory.Measure.measurePreserving_sub_left MeasureTheory.volume t)
        (measurableEmbedding_subLeft t) (fun x => ‖k x‖ₑ)
    rw [hrefl]
    simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]

theorem ocInt_pair_lintegral_eq (k : ℝ → ℝ) (q : ℕ) (t : ℝ) :
    ∫⁻ p : ℝ × (Fin q → ℝ), ‖k (t - p.1) * ocInt k q p.1 (fun j => p.2 j)‖ₑ
        ∂(MeasureTheory.volume.prod MeasureTheory.volume)
      = ∫⁻ z : Fin (q + 1) → ℝ, ‖ocInt k (q + 1) t z‖ₑ ∂MeasureTheory.volume := by
  rw [← MeasureTheory.Measure.volume_eq_prod]
  have htr : ∫⁻ z : Fin (q + 1) → ℝ, ‖ocInt k (q + 1) t z‖ₑ ∂MeasureTheory.volume
      = ∫⁻ p : ℝ × (Fin q → ℝ), ‖ocInt k (q + 1) t ((peelE q).symm p)‖ₑ
          ∂MeasureTheory.volume := by
    symm
    rw [← MeasureTheory.MeasurePreserving.lintegral_comp_emb
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).measurableEmbedding
      (fun p => ‖ocInt k (q + 1) t ((peelE q).symm p)‖ₑ)]
    apply MeasureTheory.lintegral_congr_ae
    exact Filter.Eventually.of_forall (fun a => by
      simp [peelE, MeasurableEquiv.symm_apply_apply])
  have hcongr : (fun p : ℝ × (Fin q → ℝ) => ‖ocInt k (q + 1) t ((peelE q).symm p)‖ₑ)
      = (fun p : ℝ × (Fin q → ℝ) => ‖k (t - p.1) * ocInt k q p.1 (fun j => p.2 j)‖ₑ) := by
    funext p
    rw [ocInt_succ_comp]
  calc
    ∫⁻ p : ℝ × (Fin q → ℝ), ‖k (t - p.1) * ocInt k q p.1 (fun j => p.2 j)‖ₑ
        ∂MeasureTheory.volume
      = ∫⁻ p : ℝ × (Fin q → ℝ), ‖ocInt k (q + 1) t ((peelE q).symm p)‖ₑ
          ∂MeasureTheory.volume := by rw [← hcongr]
    _ = ∫⁻ z : Fin (q + 1) → ℝ, ‖ocInt k (q + 1) t z‖ₑ ∂MeasureTheory.volume := htr.symm

theorem ocInt_pair_integrable (k : ℝ → ℝ) (hk : Continuous k) (M : ℝ) (hM : ∀ x, |k x| ≤ M)
    (hint : MeasureTheory.Integrable k MeasureTheory.volume) (q : ℕ) (t : ℝ) :
    MeasureTheory.Integrable
      (fun p : ℝ × (Fin q → ℝ) => k (t - p.1) * ocInt k q p.1 (fun j => p.2 j))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hAK : AK k < ⊤ := by
    change (∫⁻ x : ℝ, ‖k x‖ₑ ∂MeasureTheory.volume) < ⊤
    exact MeasureTheory.hasFiniteIntegral_iff_enorm.mp hint.hasFiniteIntegral
  refine ⟨?_, ?_⟩
  · have h1 : Continuous (fun p : ℝ × (Fin q → ℝ) => k (t - p.1)) :=
      hk.comp (continuous_const.sub continuous_fst)
    have h2 : Continuous (fun p : ℝ × (Fin q → ℝ) => ocInt k q p.1 (fun j => p.2 j)) :=
      ocInt_cont_pair k hk q
    exact (h1.mul h2).aestronglyMeasurable
  · rw [MeasureTheory.hasFiniteIntegral_iff_enorm]
    rw [ocInt_pair_lintegral_eq]
    refine lt_of_le_of_lt (ocInt_lintegral_le k hk M hM (q + 1) t) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hAK)

theorem ocInt_integral (k : ℝ → ℝ) (hk : Continuous k) (M : ℝ) (hM : ∀ x, |k x| ≤ M)
    (hint : MeasureTheory.Integrable k MeasureTheory.volume) :
    ∀ (q : ℕ) (t : ℝ), ∫ z : Fin q → ℝ, ocInt k q t z ∂MeasureTheory.volume = cnv k q t := by
  intro q
  induction q with
  | zero =>
    intro t
    have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [MeasureTheory.volume_pi]
      change ENNReal.toReal (MeasureTheory.Measure.pi
        (fun _ : Fin 0 => (MeasureTheory.volume : MeasureTheory.Measure ℝ)) Set.univ) = 1
      rw [MeasureTheory.Measure.pi_univ]
      simp
    rw [MeasureTheory.integral_unique]
    simp only [ocInt_zero, hvol, one_smul]
    rfl
  | succ q ih =>
    intro t
    have h1 : ∫ z : Fin (q + 1) → ℝ, ocInt k (q + 1) t z ∂MeasureTheory.volume
        = ∫ p : ℝ × (Fin q → ℝ), k (t - p.1) * ocInt k q p.1 (fun j => p.2 j)
            ∂MeasureTheory.volume := by
      symm
      rw [← MeasureTheory.MeasurePreserving.integral_comp'
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0)
        (fun p : ℝ × (Fin q → ℝ) => k (t - p.1) * ocInt k q p.1 (fun j => p.2 j))]
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        have hs := (ocInt_succ_comp k q t (peelE q z)).symm
        simpa [peelE] using hs)
    rw [h1, MeasureTheory.Measure.volume_eq_prod]
    rw [MeasureTheory.integral_prod _
      (ocInt_pair_integrable k hk M hM hint q t)]
    have h2 : (∫ s : ℝ, (∫ u : Fin q → ℝ, k (t - s) * ocInt k q s (fun j => u j)
          ∂MeasureTheory.volume) ∂MeasureTheory.volume)
        = ∫ s : ℝ, k (t - s) * cnv k q s ∂MeasureTheory.volume := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => by
        change (∫ u : Fin q → ℝ, k (t - s) * ocInt k q s (fun j => u j)
          ∂MeasureTheory.volume) = k (t - s) * cnv k q s
        rw [MeasureTheory.integral_const_mul, ih s])
    rw [h2]
    have h3 : ∫ s : ℝ, k (t - s) * cnv k q s ∂MeasureTheory.volume
        = ∫ s : ℝ, cnv k q s * k (t - s) ∂MeasureTheory.volume := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => mul_comm _ _)
    rw [h3]
    exact (cnv_succ k q t).symm

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (k : ℝ → ℝ), Continuous k →
    (∃ M : ℝ, ∀ x : ℝ, |k x| ≤ M) → MeasureTheory.Integrable k MeasureTheory.volume →
      (let conv : ℕ → ℝ → ℝ :=
        Nat.rec (motive := fun _ : ℕ => ℝ → ℝ) k
          (fun _ f x => ∫ y : ℝ, f y * k (x - y))
       let vertex : (Fin (n - 1) → ℝ) → Fin n → ℝ :=
          fun z i => if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0
       (∫ z : Fin (n - 1) → ℝ, ∏ i : Fin n,
          k (vertex z i - vertex z (finRotate n i))) = conv (n - 1) 0) := by
  intro n hn k hk hbound hint
  obtain ⟨M, hM⟩ := hbound
  rcases n with _ | _ | m
  · exact absurd hn (by omega)
  · have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [MeasureTheory.volume_pi]
      change ENNReal.toReal (MeasureTheory.Measure.pi
        (fun _ : Fin 0 => (MeasureTheory.volume : MeasureTheory.Measure ℝ)) Set.univ) = 1
      rw [MeasureTheory.Measure.pi_univ]
      simp
    simp [MeasureTheory.integral_unique, hvol]
  · show (∫ z : Fin (m + 1) → ℝ, ∏ i : Fin (m + 2),
        k (vext (m + 1) z i - vext (m + 1) z (finRotate (m + 2) i)))
        = cnv k (m + 1) 0
    have h := ocInt_integral k hk M hM hint (m + 1) 0
    rw [← h]
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by
      change (∏ i : Fin (m + 2),
        k (vext (m + 1) z i - vext (m + 1) z (finRotate (m + 2) i))) = _
      rw [cyclic_prod k m z, ← ocInt_succ])


end SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution.Proof
