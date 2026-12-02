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

/-! The proof of `CyclicTelescoping`. -/

namespace SphereLib.Analysis.Internal.CyclicTelescoping.Proof

theorem piRestrict_box (n : ℕ) (s : Set ℝ) :
    MeasureTheory.Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict s)
      = MeasureTheory.volume.restrict (Set.pi Set.univ fun _ : Fin n => s) := by
  refine MeasureTheory.Measure.pi_eq (fun t ht => ?_)
  rw [MeasureTheory.Measure.restrict_apply (MeasurableSet.pi Set.countable_univ (fun i _ => ht i))]
  rw [← Set.pi_inter_distrib]
  rw [MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [MeasureTheory.Measure.restrict_apply (ht i)]

theorem memLp_pair (s t : Set ℝ) (f u : ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s))
    (hu : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict t)) :
    MeasureTheory.MemLp (fun p : ℝ × ℝ => f p.1 * u p.2) 2
      (MeasureTheory.volume.restrict (s ×ˢ t)) := by
  have hprod : MeasureTheory.volume.restrict (s ×ˢ t)
      = (MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t) :=
    (MeasureTheory.Measure.prod_restrict s t).symm
  rw [hprod]
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun p : ℝ × ℝ => f p.1 * u p.2)
      ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) := by
    have h1 : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1)
        ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) :=
      (MeasureTheory.MemLp.aestronglyMeasurable hf).comp_fst
    have h2 : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => u p.2)
        ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) :=
      (MeasureTheory.MemLp.aestronglyMeasurable hu).comp_snd
    exact MeasureTheory.AEStronglyMeasurable.mul h1 h2
  refine MeasureTheory.memLp_iff.mpr ?_
  have hp0 : (2 : ENNReal) ≠ 0 := by norm_num
  have hp1 : (2 : ENNReal) ≠ ⊤ := by norm_num
  rw [MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp1 hmeas]
  have hAEM : AEMeasurable
      (fun p : ℝ × ℝ => ‖f p.1 * u p.2‖ₑ ^ ((2 : ENNReal).toReal))
      ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) := by
    have hbase : AEMeasurable (fun p : ℝ × ℝ => ‖f p.1 * u p.2‖ₑ)
        ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) :=
      hmeas.enorm
    have hc : AEMeasurable (fun p : ℝ × ℝ => (2 : ENNReal).toReal)
        ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t)) :=
      (measurable_const).aemeasurable
    simpa using AEMeasurable.pow hbase hc
  rw [MeasureTheory.lintegral_prod _ hAEM]
  have hsplit : ∀ x : ℝ, ∀ y : ℝ,
      (‖f x * u y‖ₑ ^ ((2 : ENNReal).toReal))
        = (‖f x‖ₑ ^ ((2 : ENNReal).toReal)) * (‖u y‖ₑ ^ ((2 : ENNReal).toReal)) := by
    intro x y
    rw [enorm_mul]
    exact ENNReal.mul_rpow_of_nonneg (‖f x‖ₑ) (‖u y‖ₑ) (by norm_num)
  simp only [hsplit]
  have hfm : AEMeasurable (fun x : ℝ => ‖f x‖ₑ ^ ((2 : ENNReal).toReal))
      (MeasureTheory.volume.restrict s) := by
    have hbase : AEMeasurable (fun x : ℝ => ‖f x‖ₑ)
        (MeasureTheory.volume.restrict s) :=
      (MeasureTheory.MemLp.aestronglyMeasurable hf).enorm
    have hc : AEMeasurable (fun x : ℝ => (2 : ENNReal).toReal)
        (MeasureTheory.volume.restrict s) := (measurable_const).aemeasurable
    simpa using AEMeasurable.pow hbase hc
  have hum : AEMeasurable (fun y : ℝ => ‖u y‖ₑ ^ ((2 : ENNReal).toReal))
      (MeasureTheory.volume.restrict t) := by
    have hbase : AEMeasurable (fun y : ℝ => ‖u y‖ₑ)
        (MeasureTheory.volume.restrict t) :=
      (MeasureTheory.MemLp.aestronglyMeasurable hu).enorm
    have hc : AEMeasurable (fun y : ℝ => (2 : ENNReal).toReal)
        (MeasureTheory.volume.restrict t) := (measurable_const).aemeasurable
    simpa using AEMeasurable.pow hbase hc
  rw [MeasureTheory.lintegral_lintegral_mul hfm hum]
  have hf2 : (∫⁻ x : ℝ, ‖f x‖ₑ ^ ((2 : ENNReal).toReal) ∂(MeasureTheory.volume.restrict s)) < ⊤ :=
    MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp1
      (MeasureTheory.MemLp.eLpNorm_lt_top hf)
  have hu2 : (∫⁻ y : ℝ, ‖u y‖ₑ ^ ((2 : ENNReal).toReal) ∂(MeasureTheory.volume.restrict t)) < ⊤ :=
    MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp1
      (MeasureTheory.MemLp.eLpNorm_lt_top hu)
  exact ENNReal.mul_lt_top hf2 hu2

theorem integrable3 (s t : Set ℝ) (f u : ℝ → ℝ) (A : ℝ → ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s))
    (hu : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict t))
    (hA : MeasureTheory.MemLp (fun p : ℝ × ℝ => A p.1 p.2) 2
      (MeasureTheory.volume.restrict (s ×ˢ t))) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.1 * (u p.2 * A p.1 p.2))
      (MeasureTheory.volume.restrict (s ×ˢ t)) := by
  have h1 := memLp_pair s t f u hf hu
  have h := MeasureTheory.MemLp.mul (r := 1) h1 hA
  have h' : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => (f p.1 * u p.2) * A p.1 p.2)
      (MeasureTheory.volume.restrict (s ×ˢ t)) :=
    MeasureTheory.memLp_one_iff_integrable.mp h
  simpa [mul_assoc] using h'

noncomputable def cyL2 {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (f : α → ℝ) : ℝ :=
  Real.sqrt (∫ x, f x ^ 2 ∂μ)

theorem cy_sq {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {f : α → ℝ}
    (hf : MeasureTheory.MemLp f 2 μ) : MeasureTheory.Integrable (fun x => f x ^ 2) μ :=
  (MeasureTheory.memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf

theorem cy_cs_measure {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (f g : α → ℝ) (hf : MeasureTheory.MemLp f 2 μ) (hg : MeasureTheory.MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ cyL2 μ f * cyL2 μ g := by
  have habs : |∫ x, f x * g x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    have h := MeasureTheory.norm_integral_le_integral_norm
      (μ := μ) (fun x => f x * g x)
    rw [Real.norm_eq_abs] at h
    refine le_trans h ?_
    have heq : (fun x : α => ‖f x * g x‖) = (fun x : α => ‖f x‖ * ‖g x‖) := by
      funext x
      simp [norm_mul]
    rw [heq]
  have hhold : |∫ x, f x * g x ∂μ| ≤
      (∫ x, ‖f x‖ ^ (2:ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫ x, ‖g x‖ ^ (2:ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    refine le_trans habs ?_
    have h2 : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (μ := μ)
      (p := 2) (q := 2) h2 (f := f) (g := g) ?_ ?_
    · exact h
    · have : ENNReal.ofReal 2 = 2 := by simp
      rw [this]
      exact hf
    · have : ENNReal.ofReal 2 = 2 := by simp
      rw [this]
      exact hg
  have hrw : ∀ k : α → ℝ, (fun x : α => k x ^ (2:ℝ)) = (fun x : α => k x ^ (2:ℕ)) := by
    intro k
    funext x
    simp
  have hsqf : (∫ x, ‖f x‖ ^ (2:ℝ) ∂μ) ^ (1 / 2 : ℝ)
      = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    rw [hrw]
    have hnorm : (fun x : α => ‖f x‖ ^ (2:ℕ)) = (fun x : α => f x ^ 2) := by
      funext x
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, ← Real.sqrt_eq_rpow]
  have hsqg : (∫ x, ‖g x‖ ^ (2:ℝ) ∂μ) ^ (1 / 2 : ℝ)
      = Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
    rw [hrw]
    have hnorm : (fun x : α => ‖g x‖ ^ (2:ℕ)) = (fun x : α => g x ^ 2) := by
      funext x
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, ← Real.sqrt_eq_rpow]
  rw [hsqf, hsqg] at hhold
  exact hhold

theorem cy_slices {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
    {F : α × β → ℝ} (hF : MeasureTheory.MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MeasureTheory.MemLp (fun y => F (x,y)) 2 ν := by
  filter_upwards [hF.aestronglyMeasurable.prodMk_left, (cy_sq hF).prod_right_ae] with x hm hi
  exact (MeasureTheory.memLp_two_iff_integrable_sq hm).mpr hi

noncomputable def cyApply {α β : Type*} [MeasurableSpace β]
    (ν : MeasureTheory.Measure β) (K : α × β → ℝ) (g : β → ℝ) (x : α) : ℝ :=
  ∫ y, K (x,y) * g y ∂ν

theorem cy_apply_mem {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
    {K : α × β → ℝ} {g : β → ℝ} (hK : MeasureTheory.MemLp K 2 (μ.prod ν))
    (hg : MeasureTheory.MemLp g 2 ν) : MeasureTheory.MemLp (cyApply ν K g) 2 μ := by
  have hm : MeasureTheory.AEStronglyMeasurable (cyApply ν K g) μ :=
    (hK.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd).integral_prod_right'
  refine (MeasureTheory.memLp_two_iff_integrable_sq hm).mpr ?_
  refine ((cy_sq hK).integral_prod_left.const_mul (cyL2 ν g ^ 2)).mono' (hm.pow 2) ?_
  filter_upwards [cy_slices hK] with x hx
  have hb := cy_cs_measure ν (fun y => K (x,y)) g hx hg
  change |cyApply ν K g x| ≤ _ at hb
  have h0 : 0 ≤ ∫ y, K (x,y) ^ 2 ∂ν := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, mul_pow, cyL2, Real.sq_sqrt h0] at h1
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (cyApply ν K g x)), mul_comm] using h1

noncomputable abbrev cyRestr (s : Set ℝ) : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict s

theorem cy_apply_contract (s t : Set ℝ) (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hK : SphereLib.Analysis.IsHS s t K) (hb : SphereLib.Analysis.FormBound s t K 1)
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict t)) :
    let F := cyApply (cyRestr t) (Function.uncurry K) g
    MeasureTheory.MemLp F 2 (cyRestr s) ∧ cyL2 (cyRestr s) F ≤ cyL2 (cyRestr t) g := by
  dsimp only
  let F := cyApply (cyRestr t) (Function.uncurry K) g
  have hp : (cyRestr s).prod (cyRestr t) = MeasureTheory.volume.restrict (s ×ˢ t) :=
    MeasureTheory.Measure.prod_restrict s t
  have hK' : MeasureTheory.MemLp (Function.uncurry K) 2 ((cyRestr s).prod (cyRestr t)) := hp ▸ hK
  have hF : MeasureTheory.MemLp F 2 (cyRestr s) := cy_apply_mem hK' hg
  refine ⟨hF, ?_⟩
  have hi := integrable3 s t F g K hF hg hK
  have hn : MeasureTheory.Integrable (fun p : ℝ × ℝ => F p.1 * K p.1 p.2 * g p.2)
      ((cyRestr s).prod (cyRestr t)) := by
    rw [hp]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hi
  have he := MeasureTheory.integral_prod _ hn
  rw [hp] at he
  have heq : (∫ p in s ×ˢ t, F p.1 * K p.1 p.2 * g p.2) = ∫ x, F x ^ 2 ∂(cyRestr s) := by
    rw [he]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with x
    simp only [mul_assoc, MeasureTheory.integral_const_mul]
    change F x * F x = F x ^ 2
    rw [pow_two]
  have h := hb F g hF hg
  rw [heq] at h
  change |∫ x, F x ^ 2 ∂(cyRestr s)| ≤ 1 * cyL2 (cyRestr s) F * cyL2 (cyRestr t) g at h
  have h0 : 0 ≤ ∫ x, F x ^ 2 ∂(cyRestr s) := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  rw [abs_of_nonneg h0, one_mul, ← Real.sq_sqrt h0] at h
  change cyL2 (cyRestr s) F ^ 2 ≤ _ at h
  by_contra! hh
  have hpos : 0 < cyL2 (cyRestr s) F := lt_of_le_of_lt (Real.sqrt_nonneg _) hh
  exact (not_lt_of_ge h) (by simpa [pow_two] using mul_lt_mul_of_pos_left hh hpos)

noncomputable abbrev cyPi (n : ℕ) (s : Set ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n => cyRestr s)

noncomputable abbrev cyBox (n : ℕ) (s t : Set ℝ) := (cyPi n s).prod (cyPi n t)

theorem cyBox_eq (n : ℕ) (s t : Set ℝ) : cyBox n s t = MeasureTheory.volume.restrict
    ((Set.pi Set.univ (fun _ : Fin n => s)) ×ˢ (Set.pi Set.univ (fun _ : Fin n => t))) := by
  change (MeasureTheory.Measure.pi (fun _ : Fin n => cyRestr s)).prod
    (MeasureTheory.Measure.pi (fun _ : Fin n => cyRestr t)) = _
  rw [piRestrict_box, piRestrict_box, MeasureTheory.Measure.prod_restrict]
  rfl

theorem cy_hs_prod (s t : Set ℝ) (K : ℝ → ℝ → ℝ) :
    SphereLib.Analysis.IsHS s t K ↔
      MeasureTheory.MemLp (Function.uncurry K) 2 ((cyRestr s).prod (cyRestr t)) := by
  rw [MeasureTheory.Measure.prod_restrict]
  rfl

theorem cy_reindex (s : Set ℝ) {n : ℕ} (e : Equiv.Perm (Fin n)) :
    MeasureTheory.MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm)
      (cyPi n s) (cyPi n s) :=
  MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => cyRestr s) e.symm

theorem cy_match_mem {n : ℕ} (s t : Set ℝ) (e : Equiv.Perm (Fin n))
    (A : Fin n → ℝ → ℝ → ℝ) (hA : ∀ i, SphereLib.Analysis.IsHS s t (A i)) :
    MeasureTheory.MemLp (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i : Fin n, A i (w.1 i) (w.2 (e i))) 2 (cyBox n s t) := by
  let m := (cyRestr s).prod (cyRestr t)
  let P (w : Fin n → ℝ × ℝ) := ∏ i : Fin n, A i (w i).1 (w i).2
  have hP : MeasureTheory.MemLp P 2 (MeasureTheory.Measure.pi fun _ => m) := by
    have hsq : MeasureTheory.Integrable (fun w : Fin n → ℝ × ℝ =>
        ∏ i : Fin n, A i (w i).1 (w i).2 ^ 2) (MeasureTheory.Measure.pi fun _ => m) :=
      MeasureTheory.Integrable.fintype_prod (fun i => cy_sq ((cy_hs_prod s t _).mp (hA i)))
    have hm : MeasureTheory.AEStronglyMeasurable P (MeasureTheory.Measure.pi fun _ => m) := by
      apply AEMeasurable.aestronglyMeasurable
      apply Finset.aemeasurable_fun_prod
      intro i _
      exact ((cy_hs_prod s t _).mp (hA i)).aemeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ : Fin n => m) i)
    exact (MeasureTheory.memLp_two_iff_integrable_sq hm).mpr (by simpa [P, Finset.prod_pow] using hsq)
  have har := (MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => cyRestr s) (fun _ => cyRestr t)).symm
  let W := (MeasurableEquiv.refl (Fin n → ℝ)).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm)
  have hW : MeasureTheory.MeasurePreserving W (cyBox n s t) (cyBox n s t) :=
    (MeasureTheory.MeasurePreserving.id (cyPi n s)).prod (cy_reindex t e)
  have hh := hP.comp_measurePreserving (har.comp hW)
  change MeasureTheory.MemLp _ 2 (cyBox n s t) at hh
  convert hh using 1
  funext w
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp [W, Function.comp_def, MeasurableEquiv.arrowProdEquivProdArrow,
    Equiv.arrowProdEquivProdArrow, MeasurableEquiv.prodCongr,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

noncomputable def cyMixedFun {n : ℕ} (A B : Fin n → ℝ → ℝ → ℝ)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∏ i : Fin n, A i (w.1 i) (w.2 i) * B i (w.1 i) (w.2 (finRotate n i))

noncomputable def cyMixed {n : ℕ} (s t : Set ℝ) (A B : Fin n → ℝ → ℝ → ℝ) : ℝ :=
  ∫ w, cyMixedFun A B w ∂(cyBox n s t)

theorem cyMixed_const (n : ℕ) (s t : Set ℝ) (A : ℝ → ℝ → ℝ) :
    cyMixed s t (fun _ : Fin n => A) (fun _ => A) = SphereLib.Analysis.cycMoment n s t A := by
  rw [cyMixed, cyBox_eq]
  rfl

theorem cyMixed_integrable {n : ℕ} (s t : Set ℝ) (A B : Fin n → ℝ → ℝ → ℝ)
    (hA : ∀ i, SphereLib.Analysis.IsHS s t (A i)) (hB : ∀ i, SphereLib.Analysis.IsHS s t (B i)) :
    MeasureTheory.Integrable (cyMixedFun A B) (cyBox n s t) := by
  have hm := (cy_match_mem s t (Equiv.refl (Fin n)) A hA).mul (r := 1)
    (cy_match_mem s t (finRotate n) B hB)
  apply MeasureTheory.memLp_one_iff_integrable.mp
  convert hm using 1
  funext w
  simp [cyMixedFun, Finset.prod_mul_distrib, Pi.mul_apply]

theorem cy_update_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (i : ι)
    (z w : ℝ) :
    (∏ j, Function.update f i z j * g j) - (∏ j, Function.update f i w j * g j) =
      ∏ j, Function.update f i (z - w) j * g j := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_update_of_mem (Finset.mem_univ i)]
  ring

theorem cy_update_A {n : ℕ} (s t : Set ℝ) (A B : Fin n → ℝ → ℝ → ℝ) (i : Fin n)
    (X Y : ℝ → ℝ → ℝ) (hA : ∀ j, SphereLib.Analysis.IsHS s t (A j))
    (hB : ∀ j, SphereLib.Analysis.IsHS s t (B j))
    (hX : SphereLib.Analysis.IsHS s t X) (hY : SphereLib.Analysis.IsHS s t Y) :
    cyMixed s t (Function.update A i X) B - cyMixed s t (Function.update A i Y) B =
      cyMixed s t (Function.update A i (fun x y => X x y - Y x y)) B := by
  have he (K : ℝ → ℝ → ℝ) (hK : SphereLib.Analysis.IsHS s t K) (j : Fin n) :
      SphereLib.Analysis.IsHS s t (Function.update A i K j) := by
    by_cases hj : j = i
    · simpa [hj] using hK
    · simpa [Function.update_of_ne hj] using hA j
  rw [cyMixed, cyMixed, cyMixed, ← MeasureTheory.integral_sub
    (cyMixed_integrable s t _ _ (he X hX) hB) (cyMixed_integrable s t _ _ (he Y hY) hB)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with w
  have hu (K : ℝ → ℝ → ℝ) (j : Fin n) : Function.update A i K j (w.1 j) (w.2 j) =
      Function.update (fun k => A k (w.1 k) (w.2 k)) i (K (w.1 i) (w.2 i)) j := by
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  simp only [cyMixedFun, hu]
  exact cy_update_prod _ _ _ _ _

theorem cy_update_B {n : ℕ} (s t : Set ℝ) (A B : Fin n → ℝ → ℝ → ℝ) (i : Fin n)
    (X Y : ℝ → ℝ → ℝ) (hA : ∀ j, SphereLib.Analysis.IsHS s t (A j))
    (hB : ∀ j, SphereLib.Analysis.IsHS s t (B j))
    (hX : SphereLib.Analysis.IsHS s t X) (hY : SphereLib.Analysis.IsHS s t Y) :
    cyMixed s t A (Function.update B i X) - cyMixed s t A (Function.update B i Y) =
      cyMixed s t A (Function.update B i (fun x y => X x y - Y x y)) := by
  have he (K : ℝ → ℝ → ℝ) (hK : SphereLib.Analysis.IsHS s t K) (j : Fin n) :
      SphereLib.Analysis.IsHS s t (Function.update B i K j) := by
    by_cases hj : j = i
    · simpa [hj] using hK
    · simpa [Function.update_of_ne hj] using hB j
  rw [cyMixed, cyMixed, cyMixed, ← MeasureTheory.integral_sub
    (cyMixed_integrable s t _ _ hA (he X hX)) (cyMixed_integrable s t _ _ hA (he Y hY))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with w
  have hu (K : ℝ → ℝ → ℝ) (j : Fin n) :
      Function.update B i K j (w.1 j) (w.2 (finRotate n j)) =
      Function.update (fun k => B k (w.1 k) (w.2 (finRotate n k))) i
        (K (w.1 i) (w.2 (finRotate n i))) j := by
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  simp only [cyMixedFun, hu, mul_comm (A _ _ _)]
  exact cy_update_prod _ _ _ _ _

noncomputable def cyHS (s t : Set ℝ) (A : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (SphereLib.Analysis.hsNormSq s t A)

theorem cy_reduce {n : ℕ} (s t : Set ℝ) (X Y : ℝ → ℝ → ℝ)
    (hX : SphereLib.Analysis.IsHS s t X) (hY : SphereLib.Analysis.IsHS s t Y)
    (hFX : SphereLib.Analysis.FormBound s t X 1) (hFY : SphereLib.Analysis.FormBound s t Y 1)
    (hmix : ∀ (i : Fin n) (A B : Fin n → ℝ → ℝ → ℝ),
      (∀ j, SphereLib.Analysis.IsHS s t (A j)) → (∀ j, SphereLib.Analysis.IsHS s t (B j)) →
      (∀ j ≠ i, SphereLib.Analysis.FormBound s t (A j) 1) →
      (∀ j ≠ i, SphereLib.Analysis.FormBound s t (B j) 1) →
      |cyMixed s t A B| ≤ cyHS s t (A i) * cyHS s t (B i)) :
    |SphereLib.Analysis.cycMoment n s t X - SphereLib.Analysis.cycMoment n s t Y| ≤
      2 * n * cyHS s t (fun x y => X x y - Y x y) * max (cyHS s t X) (cyHS s t Y) := by
  let D : ℝ → ℝ → ℝ := fun x y => X x y - Y x y
  have hD : SphereLib.Analysis.IsHS s t D := MeasureTheory.MemLp.sub hX hY
  let C (k : ℕ) (j : Fin n) := if (j : ℕ) < k then Y else X
  let F (k : ℕ) := cyMixed s t (C k) (C k)
  let M := max (cyHS s t X) (cyHS s t Y)
  have hc (k : ℕ) (j : Fin n) : SphereLib.Analysis.IsHS s t (C k j) := by
    unfold C
    split <;> assumption
  have hfc (k : ℕ) (j : Fin n) : SphereLib.Analysis.FormBound s t (C k j) 1 := by
    unfold C
    split <;> assumption
  have hn (k : ℕ) (hk : k < n) : |F k - F (k + 1)| ≤ 2 * (cyHS s t D * M) := by
    let i : Fin n := ⟨k,hk⟩
    have huX : Function.update (C k) i X = C k := by
      funext j
      by_cases hj : j = i
      · subst j; simp [C, i]
      · simp [Function.update_of_ne hj]
    have huY : Function.update (C k) i Y = C (k + 1) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [C, i]
      · have hv : j.val ≠ k := fun h => hj (Fin.ext h)
        have he : (j.val < k + 1) = (j.val < k) := propext (by omega)
        simp [Function.update_of_ne hj, C, he]
    let E := Function.update (C k) i D
    have he (j : Fin n) : SphereLib.Analysis.IsHS s t (E j) := by
      by_cases hj : j = i
      · simpa [E, hj] using hD
      · simpa [E, Function.update_of_ne hj] using hc k j
    have hfe (j : Fin n) (hj : j ≠ i) : SphereLib.Analysis.FormBound s t (E j) 1 := by
      simpa [E, Function.update_of_ne hj] using hfc k j
    have ha := cy_update_A s t (C k) (C k) i X Y (hc k) (hc k) hX hY
    have hb := cy_update_B s t (C (k + 1)) (C k) i X Y (hc (k + 1)) (hc k) hX hY
    rw [huX, huY] at ha hb
    have hh : F k - F (k + 1) = cyMixed s t E (C k) + cyMixed s t (C (k + 1)) E := by
      change _ = _ at ha hb
      dsimp only [F]
      linarith only [ha, hb]
    have h1 := hmix i E (C k) he (hc k) hfe (fun j _ => hfc k j)
    have h2 := hmix i (C (k + 1)) E (hc (k + 1)) he (fun j _ => hfc (k+1) j) hfe
    have h1' : |cyMixed s t E (C k)| ≤ cyHS s t D * M := by
      simpa [E, C, i] using h1.trans (mul_le_mul_of_nonneg_left
        (show cyHS s t (C k i) ≤ M by simpa [C, i, M] using
          (le_max_left (cyHS s t X) (cyHS s t Y))) (Real.sqrt_nonneg _))
    have h2' : |cyMixed s t (C (k + 1)) E| ≤ cyHS s t D * M := by
      rw [mul_comm]
      simpa [E, C, i] using h2.trans (mul_le_mul_of_nonneg_right
        (show cyHS s t (C (k+1) i) ≤ M by simpa [C, i, M] using
          (le_max_right (cyHS s t X) (cyHS s t Y))) (Real.sqrt_nonneg _))
    rw [hh]
    exact (abs_add_le _ _).trans (by linarith only [h1', h2'])
  have htel (k : ℕ) (hk : k ≤ n) : |F 0 - F k| ≤ k * (2 * (cyHS s t D * M)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : F 0 - F (k+1) = (F 0 - F k) + (F k - F (k+1)) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ((add_le_add (ih (by omega)) (hn k (by omega))).trans_eq ?_)
      push_cast
      ring
  have hzero : C 0 = fun _ => X := by funext j; simp [C]
  have hlast : C n = fun _ => Y := by funext j; simp [C, j.isLt]
  have h := htel n le_rfl
  dsimp only [F] at h
  rw [hzero, hlast, cyMixed_const, cyMixed_const] at h
  change _ ≤ 2 * n * cyHS s t D * M
  convert h using 1 <;> ring

theorem cy_hs_transpose (s t : Set ℝ) (K : ℝ → ℝ → ℝ)
    (h : SphereLib.Analysis.IsHS s t K) : SphereLib.Analysis.IsHS t s (fun y x => K x y) := by
  apply (cy_hs_prod t s _).mpr
  exact ((cy_hs_prod s t K).mp h).comp_measurePreserving
    (MeasureTheory.Measure.measurePreserving_swap (μ := cyRestr t) (ν := cyRestr s))

theorem cy_form_transpose (s t : Set ℝ) (K : ℝ → ℝ → ℝ)
    (h : SphereLib.Analysis.FormBound s t K 1) :
    SphereLib.Analysis.FormBound t s (fun y x => K x y) 1 := by
  intro f g hf hg
  have he := MeasureTheory.integral_prod_swap (μ := cyRestr s) (ν := cyRestr t)
    (fun p : ℝ × ℝ => g p.1 * K p.1 p.2 * f p.2)
  rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict] at he
  have hh := h g f hg hf
  change |∫ p : ℝ × ℝ, g p.1 * K p.1 p.2 * f p.2 ∂((MeasureTheory.volume.prod MeasureTheory.volume).restrict (s ×ˢ t))| ≤ _ at hh
  rw [← he] at hh
  change |∫ p : ℝ × ℝ, f p.1 * K p.2 p.1 * g p.2 ∂((MeasureTheory.volume.prod MeasureTheory.volume).restrict (t ×ˢ s))| ≤ _
  simpa [mul_comm, mul_left_comm, mul_assoc] using hh

noncomputable def cyComp (u : Set ℝ) (K L : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ z, L y z * K x z ∂(cyRestr u)

theorem cySwapTail {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (a : MeasureTheory.Measure α) (b : MeasureTheory.Measure β) (c : MeasureTheory.Measure γ)
    [MeasureTheory.SFinite a] [MeasureTheory.SFinite b] [MeasureTheory.SFinite c] :
    MeasureTheory.MeasurePreserving (fun p : (α × β) × γ => ((p.1.1, p.2), p.1.2))
      ((a.prod b).prod c) ((a.prod c).prod b) := by
  exact (MeasureTheory.measurePreserving_prodAssoc a c b).symm.comp
    ((MeasureTheory.MeasurePreserving.id a).prod
      (MeasureTheory.Measure.measurePreserving_swap (μ := b) (ν := c))) |>.comp
    (MeasureTheory.measurePreserving_prodAssoc a b c)

theorem cyComp_contract (s t u : Set ℝ) (K L : ℝ → ℝ → ℝ)
    (hK : SphereLib.Analysis.IsHS s u K) (hL : SphereLib.Analysis.IsHS t u L)
    (hb : SphereLib.Analysis.FormBound t u L 1) :
    SphereLib.Analysis.IsHS s t (cyComp u K L) ∧ cyHS s t (cyComp u K L) ≤ cyHS s u K := by
  have hK' := (cy_hs_prod s u K).mp hK
  have hL' := (cy_hs_prod t u L).mp hL
  have hkm : MeasureTheory.AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.2)
      (((cyRestr s).prod (cyRestr t)).prod (cyRestr u)) :=
    hK'.aestronglyMeasurable.comp_quasiMeasurePreserving
      (cySwapTail (cyRestr s) (cyRestr t) (cyRestr u)).quasiMeasurePreserving.fst
  have hlm : MeasureTheory.AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => L p.1.2 p.2)
      (((cyRestr s).prod (cyRestr t)).prod (cyRestr u)) :=
    hL'.aestronglyMeasurable.comp_quasiMeasurePreserving
      (MeasureTheory.measurePreserving_prodAssoc (cyRestr s) (cyRestr t) (cyRestr u)).quasiMeasurePreserving.snd
  have hm : MeasureTheory.AEStronglyMeasurable (Function.uncurry (cyComp u K L))
      ((cyRestr s).prod (cyRestr t)) := (hlm.mul hkm).integral_prod_right'
  have hrow : ∀ᵐ x ∂(cyRestr s), MeasureTheory.MemLp (cyComp u K L x) 2 (cyRestr t) ∧
      cyL2 (cyRestr t) (cyComp u K L x) ≤ cyL2 (cyRestr u) (K x) := by
    filter_upwards [cy_slices hK'] with x hx
    exact cy_apply_contract t u L (K x) hL hb hx
  have hsq : ∀ᵐ x ∂(cyRestr s), (∫ y, cyComp u K L x y ^ 2 ∂(cyRestr t)) ≤
      ∫ z, K x z ^ 2 ∂(cyRestr u) := by
    filter_upwards [hrow] with x hx
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.2 2
    simpa only [cyL2, Real.sq_sqrt (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))] using hh
  have hirow : MeasureTheory.Integrable (fun x => ∫ y, cyComp u K L x y ^ 2 ∂(cyRestr t))
      (cyRestr s) := by
    refine (cy_sq hK').integral_prod_left.mono' (hm.pow 2).integral_prod_right' ?_
    filter_upwards [hsq] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg (f := fun y => cyComp u K L x y ^ 2) (fun _ => sq_nonneg _))]
    exact hx
  have hi : MeasureTheory.Integrable (fun p : ℝ × ℝ => cyComp u K L p.1 p.2 ^ 2)
      ((cyRestr s).prod (cyRestr t)) := by
    refine (MeasureTheory.integrable_prod_iff (hm.pow 2)).mpr ⟨?_, ?_⟩
    · filter_upwards [hrow] with x hx using cy_sq hx.1
    · convert hirow using 1
      funext x
      congr 1
      funext y
      exact Real.norm_of_nonneg (sq_nonneg _)
  refine ⟨(cy_hs_prod s t _).mpr ((MeasureTheory.memLp_two_iff_integrable_sq hm).mpr hi), ?_⟩
  apply Real.sqrt_le_sqrt
  unfold SphereLib.Analysis.hsNormSq
  change (∫ p : ℝ × ℝ, cyComp u K L p.1 p.2 ^ 2 ∂((MeasureTheory.volume.prod MeasureTheory.volume).restrict (s ×ˢ t))) ≤ (∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂((MeasureTheory.volume.prod MeasureTheory.volume).restrict (s ×ˢ u)))
  rw [← MeasureTheory.Measure.prod_restrict s t, ← MeasureTheory.Measure.prod_restrict s u]
  have hKi : MeasureTheory.Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) ((cyRestr s).prod (cyRestr u)) := cy_sq hK'
  rw [MeasureTheory.integral_prod _ hi, MeasureTheory.integral_prod _ hKi]
  exact MeasureTheory.integral_mono_ae hirow (cy_sq hK').integral_prod_left hsq

noncomputable def cyCollapse (s t : Set ℝ) (K A B : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  cyComp s (cyComp t K A) (fun y x => B x y)

theorem cyCollapse_contract (s t : Set ℝ) (K A B : ℝ → ℝ → ℝ)
    (hK : SphereLib.Analysis.IsHS s t K) (hA : SphereLib.Analysis.IsHS s t A)
    (hB : SphereLib.Analysis.IsHS s t B) (hFA : SphereLib.Analysis.FormBound s t A 1)
    (hFB : SphereLib.Analysis.FormBound s t B 1) :
    SphereLib.Analysis.IsHS s t (cyCollapse s t K A B) ∧
      cyHS s t (cyCollapse s t K A B) ≤ cyHS s t K := by
  have hh := cyComp_contract s s t K A hK hA hFA
  obtain ⟨hm, hn⟩ := cyComp_contract s t s (cyComp t K A) _ hh.1
    (cy_hs_transpose s t B hB) (cy_form_transpose s t B hFB)
  exact ⟨hm, hn.trans hh.2⟩

noncomputable abbrev cyPair (s t : Set ℝ) := (cyRestr s).prod (cyRestr t)

noncomputable abbrev cyPairs (n : ℕ) (s t : Set ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n => cyPair s t)

noncomputable def cyWord {n : ℕ} (A B : Fin n → ℝ → ℝ → ℝ) (w : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, A i (w i).1 (w i).2 * B i (w i).1 (w (finRotate n i)).2

theorem cyGrouped {n : ℕ} (s t : Set ℝ) (A B : Fin n → ℝ → ℝ → ℝ) :
    cyMixed s t A B = ∫ w, cyWord A B w ∂(cyPairs n s t) := by
  exact (MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => cyRestr s) (fun _ => cyRestr t)).integral_comp' (g := cyMixedFun A B) |>.symm

theorem cyWord_integrable {n : ℕ} (s t : Set ℝ) (A B : Fin n → ℝ → ℝ → ℝ)
    (hA : ∀ i, SphereLib.Analysis.IsHS s t (A i)) (hB : ∀ i, SphereLib.Analysis.IsHS s t (B i)) :
    MeasureTheory.Integrable (cyWord A B) (cyPairs n s t) := by
  exact ((MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => cyRestr s) (fun _ => cyRestr t)).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).mpr (cyMixed_integrable s t A B hA hB)

theorem cyRotate_val {n : ℕ} (i : Fin (n + 1)) :
    (finRotate (n + 1) i).val = if i.val < n then i.val + 1 else 0 := by
  by_cases h : i.val < n
  · rw [ite_eq_left h]
    exact congrArg Fin.val (finRotate_of_lt h)
  · rw [ite_eq_right h]
    have hi : i = Fin.last n := Fin.ext (by simp; omega)
    rw [hi, finRotate_last]
    rfl

theorem cySkip_val {n : ℕ} (i : Fin (n + 1)) :
    ((1 : Fin (n + 2)).succAbove i).val = if i.val = 0 then 0 else i.val + 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.one_succAbove_zero]; rfl
  · simp [Fin.one_succAbove_succ]

theorem cySkip_rot {n : ℕ} (i : Fin (n + 1)) (hi : i ≠ 0) :
    (1 : Fin (n + 2)).succAbove (finRotate (n + 1) i) =
      finRotate (n + 2) ((1 : Fin (n + 2)).succAbove i) := by
  have hh : i.val ≠ 0 := fun h => hi (Fin.ext h)
  apply Fin.ext
  rw [cySkip_val, cyRotate_val, cyRotate_val, cySkip_val, ite_eq_right hh]
  split <;> split <;> split <;> omega

theorem cySkip_first {n : ℕ} :
    (1 : Fin (n + 2)).succAbove (finRotate (n + 1) 0) = finRotate (n + 2) 1 := by
  apply Fin.ext
  rw [cySkip_val, cyRotate_val, cyRotate_val]
  have h : (1 : Fin (n + 2)).val = 1 := by simp
  rw [h, Fin.val_zero]
  split <;> split <;> split <;> omega

theorem cyWord_collapse {n : ℕ} (s t : Set ℝ) (A B : Fin (n + 2) → ℝ → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ × ℝ) :
    (∫ u : ℝ, ∫ v : ℝ, cyWord A B (Fin.insertNth (1 : Fin (n + 2)) (u,v) w)
      ∂(cyRestr t) ∂(cyRestr s)) =
    cyWord (A ∘ (1 : Fin (n + 2)).succAbove)
      (Function.update (B ∘ (1 : Fin (n + 2)).succAbove) 0 (cyCollapse s t (B 0) (A 1) (B 1))) w := by
  let e := (1 : Fin (n + 2)).succAbove
  let P : ℝ := ∏ j : Fin n, A (e j.succ) (w j.succ).1 (w j.succ).2 *
    B (e j.succ) (w j.succ).1 (w (finRotate (n + 1) j.succ)).2
  have he (u v : ℝ) : cyWord A B (Fin.insertNth (1 : Fin (n + 2)) (u,v) w) =
    (A 0 (w 0).1 (w 0).2 * P) *
      (B 1 u (w (finRotate (n + 1) 0)).2 * (A 1 u v * B 0 (w 0).1 v)) := by
    unfold cyWord
    rw [Fin.prod_univ_succAbove _ (1 : Fin (n + 2)), Fin.prod_univ_succ]
    have hz : finRotate (n + 2) 0 = 1 := finRotate_apply_zero
    have h0 : Fin.insertNth (α := fun _ => ℝ × ℝ) (1 : Fin (n + 2)) (u,v) w 0 = w 0 := by
      simpa only [Fin.one_succAbove_zero] using
        (Fin.insertNth_apply_succAbove (α := fun _ => ℝ × ℝ) (1 : Fin (n + 2)) (u,v) w 0)
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Fin.one_succAbove_zero, hz, h0]
    rw [← cySkip_first]
    simp only [Fin.insertNth_apply_succAbove]
    have ht (j : Fin n) : finRotate (n + 2) ((1 : Fin (n + 2)).succAbove j.succ) =
        (1 : Fin (n + 2)).succAbove (finRotate (n + 1) j.succ) :=
      (cySkip_rot j.succ (Fin.succ_ne_zero j)).symm
    simp only [ht, Fin.insertNth_apply_succAbove]
    change _ * (_ * P) = _
    ring
  simp_rw [he, MeasureTheory.integral_const_mul]
  unfold cyWord
  rw [Fin.prod_univ_succ]
  simp only [Function.update_self, Function.comp_apply, Fin.one_succAbove_zero,
    Function.update_of_ne (Fin.succ_ne_zero _)]
  change (A 0 (w 0).1 (w 0).2 * P) * (∫ u, B 1 u (w (finRotate (n + 1) 0)).2 *
    (∫ v, A 1 u v * B 0 (w 0).1 v ∂(cyRestr t)) ∂(cyRestr s)) = _
  unfold cyCollapse cyComp
  change _ = (A 0 (w 0).1 (w 0).2 * _) * P
  ring

theorem cyMixed_collapse {n : ℕ} (s t : Set ℝ) (A B : Fin (n + 2) → ℝ → ℝ → ℝ)
    (hA : ∀ i, SphereLib.Analysis.IsHS s t (A i)) (hB : ∀ i, SphereLib.Analysis.IsHS s t (B i)) :
    cyMixed s t A B = cyMixed s t (A ∘ (1 : Fin (n + 2)).succAbove)
      (Function.update (B ∘ (1 : Fin (n + 2)).succAbove) 0 (cyCollapse s t (B 0) (A 1) (B 1))) := by
  let e := (1 : Fin (n + 2))
  let G : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) → ℝ := fun p => cyWord A B (Fin.insertNth e p.1 p.2)
  have mp := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 2) => cyPair s t) e).symm
  have hi : MeasureTheory.Integrable G ((cyPair s t).prod (cyPairs (n + 1) s t)) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      (cyWord_integrable s t A B hA hB)
  have he : (∫ w, cyWord A B w ∂(cyPairs (n + 2) s t)) =
      ∫ p, G p ∂((cyPair s t).prod (cyPairs (n + 1) s t)) := (mp.integral_comp' (g := cyWord A B)).symm
  rw [cyGrouped, cyGrouped, he, MeasureTheory.integral_prod_symm _ hi]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hi.prod_left_ae] with w hw
  rw [MeasureTheory.integral_prod _ hw]
  exact cyWord_collapse s t A B w

theorem cyMixed_bound_zero (n : ℕ) (s t : Set ℝ) (A B : Fin (n + 1) → ℝ → ℝ → ℝ)
    (hA : ∀ i, SphereLib.Analysis.IsHS s t (A i)) (hB : ∀ i, SphereLib.Analysis.IsHS s t (B i))
    (hFA : ∀ i ≠ 0, SphereLib.Analysis.FormBound s t (A i) 1)
    (hFB : ∀ i ≠ 0, SphereLib.Analysis.FormBound s t (B i) 1) :
    |cyMixed s t A B| ≤ cyHS s t (A 0) * cyHS s t (B 0) := by
  induction n with
  | zero =>
    rw [cyGrouped]
    have he := (MeasureTheory.measurePreserving_piUnique
      (fun _ : Fin 1 => cyPair s t)).symm.integral_comp' (g := cyWord A B)
    rw [← he]
    have h := cy_cs_measure (cyPair s t) (Function.uncurry (A 0)) (Function.uncurry (B 0))
      ((cy_hs_prod s t _).mp (hA 0)) ((cy_hs_prod s t _).mp (hB 0))
    have heq (K : ℝ → ℝ → ℝ) : cyL2 (cyPair s t) (Function.uncurry K) = cyHS s t K := by
      unfold cyL2 cyHS SphereLib.Analysis.hsNormSq
      change Real.sqrt (∫ p : ℝ × ℝ, K p.1 p.2 ^ 2 ∂((cyRestr s).prod (cyRestr t))) = _
      rw [MeasureTheory.Measure.prod_restrict]
      rfl
    rw [heq, heq] at h
    have hword (x : ℝ × ℝ) : cyWord A B ((MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ × ℝ)).symm x) =
        A 0 x.1 x.2 * B 0 x.1 x.2 := by
      change (∏ i : Fin 1, A i x.1 x.2 * B i x.1 x.2) = _
      rw [Fin.prod_univ_one]
    simp only [hword]
    exact h
  | succ n ih =>
    let e := (1 : Fin (n + 2)).succAbove
    let C := cyCollapse s t (B 0) (A 1) (B 1)
    let A' := A ∘ e
    let B' := Function.update (B ∘ e) 0 C
    have hz : (1 : Fin (n + 2)) ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      norm_num at hval
    have hC := cyCollapse_contract s t (B 0) (A 1) (B 1) (hB 0) (hA 1) (hB 1)
      (hFA 1 hz) (hFB 1 hz)
    have hE (i : Fin (n + 1)) (hi : i ≠ 0) : e i ≠ 0 := Fin.succAbove_ne_zero hz hi
    have hA' (i : Fin (n + 1)) : SphereLib.Analysis.IsHS s t (A' i) := hA (e i)
    have hB' (i : Fin (n + 1)) : SphereLib.Analysis.IsHS s t (B' i) := by
      by_cases hi : i = 0
      · simpa [B', hi] using hC.1
      · simpa [B', Function.update_of_ne hi] using hB (e i)
    rw [cyMixed_collapse s t A B hA hB]
    refine (ih A' B' hA' hB' (fun i hi => hFA _ (hE i hi)) (fun i hi => ?_)).trans ?_
    · simpa [B', Function.update_of_ne hi] using hFB _ (hE i hi)
    · have hn0 : 0 ≤ cyHS s t (A 0) := Real.sqrt_nonneg _
      simpa [A', B', e, Fin.one_succAbove_zero, C] using mul_le_mul_of_nonneg_left hC.2 hn0

theorem cyMixed_bound {n : ℕ} (s t : Set ℝ) (i : Fin (n + 1))
    (A B : Fin (n + 1) → ℝ → ℝ → ℝ)
    (hA : ∀ j, SphereLib.Analysis.IsHS s t (A j)) (hB : ∀ j, SphereLib.Analysis.IsHS s t (B j))
    (hFA : ∀ j ≠ i, SphereLib.Analysis.FormBound s t (A j) 1)
    (hFB : ∀ j ≠ i, SphereLib.Analysis.FormBound s t (B j) 1) :
    |cyMixed s t A B| ≤ cyHS s t (A i) * cyHS s t (B i) := by
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.addRight i
  have e0 : e 0 = i := zero_add i
  have hr (j : Fin (n + 1)) : finRotate (n + 1) (e j) = e (finRotate (n + 1) j) := by
    simp only [finRotate_apply]
    exact add_right_comm j i 1
  have heq : cyMixed s t A B = cyMixed s t (A ∘ e) (B ∘ e) := by
    rw [cyGrouped, cyGrouped]
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (n + 1) => cyPair s t) e
    rw [← hmp.integral_comp' (g := cyWord A B)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with w
    symm
    unfold cyWord
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hrot : finRotate (n + 1) (e.symm j) = e.symm (finRotate (n + 1) j) := by
      apply e.injective
      rw [← hr, e.apply_symm_apply, e.apply_symm_apply]
    simp only [Function.comp_apply, Equiv.apply_symm_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, cast_eq, hrot]
  rw [heq]
  simpa only [Function.comp_apply, e0] using cyMixed_bound_zero n s t (A ∘ e) (B ∘ e)
    (fun j => hA (e j)) (fun j => hB (e j))
    (fun j hj => hFA (e j) (fun h => hj (e.injective (h.trans e0.symm))))
    (fun j hj => hFB (e j) (fun h => hj (e.injective (h.trans e0.symm))))

theorem main (n : ℕ) (s t : Set ℝ) (X Y : ℝ → ℝ → ℝ) (hn : 1 ≤ n)
    (_hs : MeasurableSet s) (_ht : MeasurableSet t)
    (hX : SphereLib.Analysis.IsHS s t X) (hY : SphereLib.Analysis.IsHS s t Y)
    (hFX : SphereLib.Analysis.FormBound s t X 1) (hFY : SphereLib.Analysis.FormBound s t Y 1) :
    |SphereLib.Analysis.cycMoment n s t X - SphereLib.Analysis.cycMoment n s t Y| ≤
      2 * n * Real.sqrt (SphereLib.Analysis.hsNormSq s t (fun x y => X x y - Y x y)) *
        max (Real.sqrt (SphereLib.Analysis.hsNormSq s t X))
          (Real.sqrt (SphereLib.Analysis.hsNormSq s t Y)) := by
  cases n with
  | zero => omega
  | succ n => exact cy_reduce s t X Y hX hY hFX hFY (fun i => cyMixed_bound s t i)


end SphereLib.Analysis.Internal.CyclicTelescoping.Proof
