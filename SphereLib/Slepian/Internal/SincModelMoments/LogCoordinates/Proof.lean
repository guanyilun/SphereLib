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
import SphereLib.Analysis.Internal.KernelTransport.Proof
import SphereLib.Analysis.Internal.CarlemanMoments.Proof

/-! The proof of `SincModelMoments.LogCoordinates`. -/

namespace SphereLib.Slepian.Internal.SincModelMoments.LogCoordinates.Proof

theorem rect_log_close {R A r : ℝ} (hA : 1 ≤ A) (hR : 0 < R) (hr : 0 < r)
    (hlo : R / A ≤ r) (hhi : r ≤ A * R) :
    |Real.log r - Real.log R| ≤ Real.log A := by
  have hApos : 0 < A := by linarith
  have hlo' := Real.log_le_log (div_pos hR hApos) hlo
  rw [Real.log_div hR.ne' hApos.ne'] at hlo'
  have hhi' := Real.log_le_log hr hhi
  rw [Real.log_mul hApos.ne' hR.ne'] at hhi'
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  rw [abs_le]
  constructor <;> linarith

theorem rect_kernel_transform (x y : ℝ) :
    Real.exp (x / 2) * Real.exp (y / 2) /
      (Real.pi * (Real.exp x + Real.exp y)) =
    1 / (2 * Real.pi * Real.cosh ((x - y) / 2)) := by
  let s : ℝ := (x + y) / 2
  let t : ℝ := (x - y) / 2
  have hx : x = s + t := by dsimp [s, t]; ring
  have hy : y = s - t := by dsimp [s, t]; ring
  have hnum : Real.exp (x / 2) * Real.exp (y / 2) = Real.exp s := by
    rw [← Real.exp_add]
    congr 1
    dsimp [s]
    ring
  have hden : Real.exp x + Real.exp y = 2 * Real.exp s * Real.cosh t := by
    rw [hx, hy, Real.exp_add, show s - t = s + -t by ring, Real.exp_add, Real.cosh_eq]
    ring
  rw [hnum, hden]
  dsimp [t]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have hc : Real.cosh ((x - y) / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  field_simp

theorem sqrt_exp_half (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

noncomputable def crK (t : ℝ) : ℝ := 1 / (2 * Real.pi * Real.cosh (t / 2))

noncomputable def crProd (N : ℕ) (z : Fin N → ℝ) : ℝ := ∏ i : Fin N, crK (z i - z (finRotate N i))

theorem crK_pos (t : ℝ) : 0 < crK t := by
  show 0 < 1 / (2 * Real.pi * Real.cosh (t / 2))
  positivity

theorem crK_even (t : ℝ) : crK (-t) = crK t := by
  show 1 / (2 * Real.pi * Real.cosh (-t / 2)) = 1 / (2 * Real.pi * Real.cosh (t / 2))
  rw [show (-t : ℝ) / 2 = -(t / 2) by ring, Real.cosh_neg]

theorem crProd_nonneg (N : ℕ) (z : Fin N → ℝ) : 0 ≤ crProd N z := by
  unfold crProd
  refine Finset.prod_nonneg (fun i _ => (crK_pos _).le)

theorem cr_weight_eq (x y : ℝ) :
    Real.sqrt (Real.exp x) * Real.sqrt (Real.exp y)
        * (1 / (Real.pi * (Real.exp x + Real.exp y))) = crK (x - y) := by
  rw [sqrt_exp_half, sqrt_exp_half]
  show Real.exp (x / 2) * Real.exp (y / 2) * (1 / (Real.pi * (Real.exp x + Real.exp y)))
      = crK (x - y)
  rw [mul_one_div, rect_kernel_transform]
  show 1 / (2 * Real.pi * Real.cosh ((x - y) / 2)) = crK (x - y)
  rfl

def crInterAux (n : ℕ) : Fin n ⊕ Fin n → Fin (2 * n)
  | Sum.inl i => (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n))
  | Sum.inr i => (⟨2 * i.val, by omega⟩ : Fin (2 * n))

theorem crInterAux_inl (n : ℕ) (i : Fin n) :
    crInterAux n (Sum.inl i) = (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) := rfl

theorem crInterAux_inr (n : ℕ) (i : Fin n) :
    crInterAux n (Sum.inr i) = (⟨2 * i.val, by omega⟩ : Fin (2 * n)) := rfl

theorem crInterAux_bijective (n : ℕ) : Function.Bijective (crInterAux n) := by
  constructor
  · intro p q h
    cases p with
    | inl a =>
      cases q with
      | inl b =>
        have hab : (2 * a.val + 1 : ℕ) = 2 * b.val + 1 := by
          have h1 := congrArg Fin.val h
          simp only [crInterAux_inl] at h1
          exact h1
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr b =>
        have h1 := congrArg Fin.val h
        simp only [crInterAux_inl, crInterAux_inr] at h1
        omega
    | inr a =>
      cases q with
      | inl b =>
        have h1 := congrArg Fin.val h
        simp only [crInterAux_inl, crInterAux_inr] at h1
        omega
      | inr b =>
        have h1 := congrArg Fin.val h
        simp only [crInterAux_inr] at h1
        exact congrArg Sum.inr (Fin.ext (by omega))
  · intro j
    by_cases hj : j.val % 2 = 0
    · refine ⟨Sum.inr ⟨j.val / 2, by omega⟩, ?_⟩
      exact Fin.ext (by simp only [crInterAux_inr]; omega)
    · refine ⟨Sum.inl ⟨j.val / 2, by omega⟩, ?_⟩
      exact Fin.ext (by simp only [crInterAux_inl]; omega)

noncomputable def crInter (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  Equiv.ofBijective (crInterAux n) (crInterAux_bijective n)

theorem crInter_inl (n : ℕ) (i : Fin n) :
    crInter n (Sum.inl i) = (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) := by
  simp only [crInter, Equiv.ofBijective_apply, crInterAux_inl]

theorem crInter_inr (n : ℕ) (i : Fin n) :
    crInter n (Sum.inr i) = (⟨2 * i.val, by omega⟩ : Fin (2 * n)) := by
  simp only [crInter, Equiv.ofBijective_apply, crInterAux_inr]

noncomputable def crMerge (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (2 * n) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * n) => ℝ) (crInter n))

theorem crMerge_inl (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    crMerge n p (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = p.1 i := by
  have h1 : crInter n (Sum.inl i) = (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) :=
    crInter_inl n i
  rw [← h1]
  simp only [crMerge, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]

theorem crMerge_inr (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    crMerge n p (⟨2 * i.val, by omega⟩ : Fin (2 * n)) = p.2 i := by
  have h1 : crInter n (Sum.inr i) = (⟨2 * i.val, by omega⟩ : Fin (2 * n)) :=
    crInter_inr n i
  rw [← h1]
  simp only [crMerge, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]

theorem crMerge_preserving (n : ℕ) : MeasureTheory.MeasurePreserving (crMerge n) :=
  (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (2 * n) => ℝ) (crInter n)).comp
    (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin n ⊕ Fin n => ℝ))

theorem crMerge_emb (n : ℕ) : MeasurableEmbedding (crMerge n) :=
  (crMerge n).measurableEmbedding

theorem crMerge_preimage_cube (n : ℕ) (S : Set ℝ) :
    (crMerge n) ⁻¹' Set.pi Set.univ (fun _ : Fin (2 * n) => S)
      = (Set.pi Set.univ (fun _ : Fin n => S)) ×ˢ (Set.pi Set.univ (fun _ : Fin n => S)) := by
  have hcomp : (crMerge n : (Fin n → ℝ) × (Fin n → ℝ) → (Fin (2 * n) → ℝ))
      = (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * n) => ℝ) (crInter n))
          ∘ (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm := rfl
  rw [hcomp, Set.preimage_comp, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_preimage_univ_pi]
  simp only [MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rw [Equiv.sumPiEquivProdPi_symm_preimage_univ_pi]

theorem cr_fin_succ_val (n : ℕ) (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  haveI := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one']
  conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt i.is_lt]

theorem cr_rot_even (n : ℕ) (i : Fin n) (hn : 0 < n) :
    finRotate (2 * n) (⟨2 * i.val, by omega⟩ : Fin (2 * n))
      = (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  apply Fin.ext
  rw [cr_fin_succ_val]
  show (2 * i.val + 1) % (2 * n) = 2 * i.val + 1
  exact Nat.mod_eq_of_lt (by omega)

theorem cr_rot_odd (n : ℕ) (i : Fin n) (hn : 0 < n) :
    (finRotate (2 * n) (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n))).val
      = 2 * (finRotate n i).val := by
  rw [cr_fin_succ_val, cr_fin_succ_val]
  show (2 * i.val + 2) % (2 * n) = 2 * ((i.val + 1) % n)
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt (by omega : 2 * i.val + 2 < 2 * n), Nat.mod_eq_of_lt h]
    omega
  · have heq : i.val + 1 = n := by omega
    rw [(by omega : 2 * i.val + 2 = 2 * n), Nat.mod_self, heq, Nat.mod_self]

theorem cr_pointwise (n : ℕ) (w : (Fin n → ℝ) × (Fin n → ℝ)) (hn : 0 < n) :
    crProd (2 * n) (crMerge n w)
      = ∏ i : Fin n, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i)) := by
  unfold crProd
  have hre : (∏ k : Fin (2 * n), crK (crMerge n w k - crMerge n w (finRotate (2 * n) k)))
      = ∏ p : Fin n ⊕ Fin n,
          crK (crMerge n w (crInter n p) - crMerge n w (finRotate (2 * n) (crInter n p))) :=
    ((crInter n).prod_comp _).symm
  rw [hre, Fintype.prod_sum_type]
  have hinl : (∏ i : Fin n,
        crK (crMerge n w (crInter n (Sum.inl i))
          - crMerge n w (finRotate (2 * n) (crInter n (Sum.inl i)))))
      = ∏ i : Fin n, crK (w.1 i - w.2 (finRotate n i)) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [crInter_inl, crMerge_inl]
    have hrot := cr_rot_odd n i hn
    have hz : crMerge n w (finRotate (2 * n) (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)))
        = crMerge n w (⟨2 * ((finRotate n i).val), by omega⟩ : Fin (2 * n)) :=
      congrArg (crMerge n w) (Fin.ext (cr_rot_odd n i hn))
    rw [hz, crMerge_inr]
  have hinr : (∏ i : Fin n,
        crK (crMerge n w (crInter n (Sum.inr i))
          - crMerge n w (finRotate (2 * n) (crInter n (Sum.inr i)))))
      = ∏ i : Fin n, crK (w.1 i - w.2 i) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [crInter_inr, crMerge_inr]
    have hrot := cr_rot_even n i hn
    have hz : crMerge n w (finRotate (2 * n) (⟨2 * i.val, by omega⟩ : Fin (2 * n)))
        = crMerge n w (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) :=
      congrArg (crMerge n w) (cr_rot_even n i hn)
    rw [hz, crMerge_inl]
    rw [show w.2 i - w.1 i = -(w.1 i - w.2 i) by ring, crK_even]
  rw [hinl, hinr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => mul_comm _ _)

theorem crK_cont : Continuous crK := by
  show Continuous (fun t => 1 / (2 * Real.pi * Real.cosh (t / 2)))
  have h1 : Continuous (fun t : ℝ => 2 * Real.pi * Real.cosh (t / 2)) := by fun_prop
  have h2 : ∀ t : ℝ, 2 * Real.pi * Real.cosh (t / 2) ≠ 0 := by
    intro t
    positivity
  exact continuous_const.div h1 h2

theorem cr_sq (n : ℕ) (ℓ : ℝ) (hn : 0 < n) :
    SphereLib.Analysis.cycMoment n (Set.Ioo 0 ℓ) (Set.Ioo 0 ℓ) (fun x y => crK (x - y))
      = ∫ z in Set.pi Set.univ (fun _ : Fin (2 * n) => Set.Ioo 0 ℓ), crProd (2 * n) z := by
  have h := MeasureTheory.MeasurePreserving.setIntegral_preimage_emb
    (crMerge_preserving n) (crMerge_emb n) (crProd (2 * n))
    (Set.pi Set.univ (fun _ : Fin (2 * n) => Set.Ioo 0 ℓ))
  rw [crMerge_preimage_cube] at h
  have hp : (fun w : (Fin n → ℝ) × (Fin n → ℝ) => crProd (2 * n) (crMerge n w))
      = fun w => ∏ i : Fin n, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i)) := by
    funext w
    exact cr_pointwise n w hn
  rw [hp] at h
  show (∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 ℓ))
        ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 ℓ)),
      ∏ i : Fin n, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i)))
    = ∫ z in Set.pi Set.univ (fun _ : Fin (2 * n) => Set.Ioo 0 ℓ), crProd (2 * n) z
  exact h

theorem cr_transport (n : ℕ) (R₁ R₂ : ℝ) (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
        (fun u v => 1 / (Real.pi * (u + v)))
      = SphereLib.Analysis.cycMoment n (Set.Ioo 0 (Real.log R₁)) (Set.Ioo 0 (Real.log R₂))
          (fun x y => crK (x - y)) := by
  have h := SphereLib.Analysis.Internal.KernelTransport.Proof.tr_cyc n
    (Set.Ioo 0 (Real.log R₁)) (Set.Ioo 0 (Real.log R₂)) Real.exp Real.exp Real.exp Real.exp
    (fun u v => 1 / (Real.pi * (u + v)))
    (by simp) (by simp)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt)
    (fun x _ y _ hh => Real.exp_injective hh) (fun x _ y _ hh => Real.exp_injective hh)
  rw [Real.image_exp_Ioo, Real.image_exp_Ioo, Real.exp_zero, Real.exp_log h₁,
    Real.exp_log h₂] at h
  refine h.trans ?_
  congr 1
  funext x y
  show Real.sqrt |Real.exp x| * Real.sqrt |Real.exp y|
      * (1 / (Real.pi * (Real.exp x + Real.exp y))) = crK (x - y)
  rw [abs_of_pos (Real.exp_pos x), abs_of_pos (Real.exp_pos y)]
  exact cr_weight_eq x y


theorem cr_cont_prod (n : ℕ) :
    Continuous (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i : Fin n, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i))) := by
  have h : ∀ i : Fin n, Continuous (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i))) := by
    intro i
    refine Continuous.mul ?_ ?_
    · exact crK_cont.comp (((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_snd))
    · exact crK_cont.comp (((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply (finRotate n i)).comp continuous_snd))
  have hgen : ∀ s : Finset (Fin n), Continuous (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i ∈ s, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i))) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp
      exact continuous_const
    | insert j s _ ih =>
      simp only [Finset.prod_insert ‹_›]
      exact (h j).mul ih
  exact hgen Finset.univ

theorem cr_integrable_box (n : ℕ) (b d : ℝ) :
    MeasureTheory.IntegrableOn
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∏ i : Fin n, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i)))
      ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 b))
        ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 d)))
      MeasureTheory.volume := by
  have hsub : ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 b))
        ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 d)))
      ⊆ ((Set.pi Set.univ (fun _ : Fin n => Set.Icc 0 b))
        ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Icc 0 d))) := by
    intro p hp
    simp only [Set.mem_prod, Set.mem_pi, Set.mem_Ioo, Set.mem_Icc, Set.mem_univ,
      true_and, true_imp_iff] at hp ⊢
    exact ⟨fun i => ⟨(hp.1 i).1.le, (hp.1 i).2.le⟩, fun i => ⟨(hp.2 i).1.le, (hp.2 i).2.le⟩⟩
  have hcomp : IsCompact ((Set.pi Set.univ (fun _ : Fin n => Set.Icc 0 b))
      ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Icc 0 d))) :=
    IsCompact.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
      (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hcont : ContinuousOn (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i : Fin n, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i)))
      ((Set.pi Set.univ (fun _ : Fin n => Set.Icc 0 b))
        ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Icc 0 d))) :=
    (cr_cont_prod n).continuousOn
  exact (hcont.integrableOn_compact hcomp).mono_set hsub

theorem cr_mono (n : ℕ) (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    SphereLib.Analysis.cycMoment n (Set.Ioo 0 a) (Set.Ioo 0 c) (fun x y => crK (x - y))
      ≤ SphereLib.Analysis.cycMoment n (Set.Ioo 0 b) (Set.Ioo 0 d) (fun x y => crK (x - y)) := by
  show (∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 a))
        ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 c)),
      ∏ i : Fin n, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i)))
      ≤ ∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 b))
        ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 d)),
      ∏ i : Fin n, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i))
  have hsub : ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 a))
        ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 c)))
      ⊆ ((Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 b))
        ×ˢ (Set.pi Set.univ (fun _ : Fin n => Set.Ioo 0 d))) := by
    intro p hp
    simp only [Set.mem_prod, Set.mem_pi, Set.mem_Ioo, Set.mem_univ, true_and,
      true_imp_iff] at hp ⊢
    exact ⟨fun i => ⟨(hp.1 i).1, lt_of_lt_of_le (hp.1 i).2 hab⟩,
      fun i => ⟨(hp.2 i).1, lt_of_lt_of_le (hp.2 i).2 hcd⟩⟩
  have hnn : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
      0 ≤ ∏ i : Fin n, crK (w.1 i - w.2 i) * crK (w.1 i - w.2 (finRotate n i)) := by
    intro w
    exact Finset.prod_nonneg
      (fun i _ => mul_nonneg (crK_pos _).le (crK_pos _).le)
  exact MeasureTheory.integral_mono_measure
    (MeasureTheory.Measure.restrict_mono hsub (le_refl _))
    (Filter.Eventually.of_forall hnn) (cr_integrable_box n b d)

theorem cr_ae_pi (N : ℕ) (ℓ : ℝ) (f : (Fin N → ℝ) → ℝ) :
    (∫ z in Set.pi Set.univ (fun _ : Fin N => Set.Ioo 0 ℓ), f z)
      = ∫ z in Set.pi Set.univ (fun _ : Fin N => Set.Icc 0 ℓ), f z := by
  have hsub : (Set.pi Set.univ (fun _ : Fin N => Set.Ioo 0 ℓ))
      ⊆ (Set.pi Set.univ (fun _ : Fin N => Set.Icc 0 ℓ)) := by
    intro z hz
    simp only [Set.mem_pi, Set.mem_Ioo, Set.mem_Icc, Set.mem_univ, true_and,
      true_imp_iff] at hz ⊢
    exact fun i => ⟨(hz i).1.le, (hz i).2.le⟩
  have hm1 : MeasurableSet (Set.pi Set.univ (fun _ : Fin N => Set.Ioo 0 ℓ)) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => by simp)
  have hm2 : MeasurableSet (Set.pi Set.univ (fun _ : Fin N => Set.Icc 0 ℓ)) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => by simp)
  have hvol : MeasureTheory.volume (Set.pi Set.univ (fun _ : Fin N => Set.Ioo 0 ℓ))
      = MeasureTheory.volume (Set.pi Set.univ (fun _ : Fin N => Set.Icc 0 ℓ)) := by
    rw [MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi]
    congr 1
    ext i
    rw [Real.volume_Ioo, Real.volume_Icc]
  have hfin : MeasureTheory.volume (Set.pi Set.univ (fun _ : Fin N => Set.Ioo 0 ℓ)) ≠ ⊤ := by
    rw [hvol, MeasureTheory.volume_pi_pi]
    have h1 : MeasureTheory.volume (Set.Icc (0 : ℝ) ℓ) = ENNReal.ofReal ℓ := by
      simp [Real.volume_Icc]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hae : (Set.pi Set.univ (fun _ : Fin N => Set.Ioo 0 ℓ))
      =ᵐ[MeasureTheory.volume] Set.pi Set.univ (fun _ : Fin N => Set.Icc 0 ℓ) := by
    have hleft : MeasureTheory.volume
        ((Set.pi Set.univ (fun _ : Fin N => Set.Ioo 0 ℓ))
          \ (Set.pi Set.univ (fun _ : Fin N => Set.Icc 0 ℓ))) = 0 := by
      rw [Set.sdiff_eq_empty.mpr hsub]
      exact MeasureTheory.measure_empty
    have hright : MeasureTheory.volume
        ((Set.pi Set.univ (fun _ : Fin N => Set.Icc 0 ℓ))
          \ (Set.pi Set.univ (fun _ : Fin N => Set.Ioo 0 ℓ))) = 0 := by
      rw [MeasureTheory.measure_sdiff hsub hm1.nullMeasurableSet hfin, hvol]
      exact tsub_self _
    exact MeasureTheory.ae_eq_set.mpr ⟨hleft, hright⟩
  exact MeasureTheory.setIntegral_congr_set hae


theorem main : ∀ n : ℕ, 1 ≤ n → ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, ∀ R R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
  R / A ≤ R₁ → R₁ ≤ A * R → R / A ≤ R₂ → R₂ ≤ A * R →
  |SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
      (fun u v => 1 / (Real.pi * (u + v))) -
      Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))| ≤ C := by
  intro n hn A hA
  obtain ⟨C0, hC0⟩ := SphereLib.Analysis.Internal.CarlemanMoments.Proof.main (2 * n) (by omega)
  refine ⟨C0 + (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))
      * Real.log A, ?_⟩
  intro R R₁ R₂ hR₁ hR₂ hR₁lo hR₁hi hR₂lo hR₂hi
  set c : ℝ := 1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n) with hcdef
  have hc : 0 ≤ c := by
    rw [hcdef]
    apply mul_nonneg
    · positivity
    · exact MeasureTheory.integral_nonneg (fun ξ : ℝ => by positivity)
  have hApos : 0 < A := by linarith
  have hRpos : 0 < R := by
    have h : 1 ≤ A * R := le_trans hR₁ hR₁hi
    nlinarith
  have hR₁pos : 0 < R₁ := by linarith
  have hR₂pos : 0 < R₂ := by linarith
  have hlog1 : |Real.log R₁ - Real.log R| ≤ Real.log A :=
    rect_log_close hA hRpos (lt_of_lt_of_le (by norm_num) hR₁) hR₁lo hR₁hi
  have hlog2 : |Real.log R₂ - Real.log R| ≤ Real.log A :=
    rect_log_close hA hRpos (lt_of_lt_of_le (by norm_num) hR₂) hR₂lo hR₂hi
  have hmR : |min (Real.log R₁) (Real.log R₂) - Real.log R| ≤ Real.log A := by
    have e1 := abs_le.mp hlog1
    have e2 := abs_le.mp hlog2
    rw [abs_le]
    by_cases h : Real.log R₁ ≤ Real.log R₂
    · rw [min_eq_left h]
      exact ⟨e1.1, e1.2⟩
    · rw [min_eq_right ((not_le.mp h).le)]
      exact ⟨e2.1, e2.2⟩
  have hMR : |max (Real.log R₁) (Real.log R₂) - Real.log R| ≤ Real.log A := by
    have e1 := abs_le.mp hlog1
    have e2 := abs_le.mp hlog2
    rw [abs_le]
    by_cases h : Real.log R₁ ≤ Real.log R₂
    · rw [max_eq_right h]
      exact ⟨e2.1, e2.2⟩
    · rw [max_eq_left ((not_le.mp h).le)]
      exact ⟨e1.1, e1.2⟩
  have hlogR₁ : 0 ≤ Real.log R₁ := Real.log_nonneg hR₁
  have hlogR₂ : 0 ≤ Real.log R₂ := Real.log_nonneg hR₂
  have hm0 : 0 ≤ min (Real.log R₁) (Real.log R₂) := le_min hlogR₁ hlogR₂
  have hM0 : 0 ≤ max (Real.log R₁) (Real.log R₂) := le_max_of_le_left hlogR₁
  have htr := cr_transport n R₁ R₂ hR₁pos hR₂pos
  have hlo := cr_mono n (min (Real.log R₁) (Real.log R₂)) (Real.log R₁)
    (min (Real.log R₁) (Real.log R₂)) (Real.log R₂)
    (min_le_left _ _) (min_le_right _ _)
  have hhi := cr_mono n (Real.log R₁) (max (Real.log R₁) (Real.log R₂))
    (Real.log R₂) (max (Real.log R₁) (Real.log R₂))
    (le_max_left _ _) (le_max_right _ _)
  have hsq1 : SphereLib.Analysis.cycMoment n
        (Set.Ioo 0 (min (Real.log R₁) (Real.log R₂)))
        (Set.Ioo 0 (min (Real.log R₁) (Real.log R₂))) (fun x y => crK (x - y))
      = ∫ z in Set.pi Set.univ
          (fun _ : Fin (2 * n) => Set.Icc 0 (min (Real.log R₁) (Real.log R₂))),
        crProd (2 * n) z := by
    rw [cr_sq n (min (Real.log R₁) (Real.log R₂)) (by omega : 0 < n),
      cr_ae_pi (2 * n) (min (Real.log R₁) (Real.log R₂)) (crProd (2 * n))]
  have hsq2 : SphereLib.Analysis.cycMoment n
        (Set.Ioo 0 (max (Real.log R₁) (Real.log R₂)))
        (Set.Ioo 0 (max (Real.log R₁) (Real.log R₂))) (fun x y => crK (x - y))
      = ∫ z in Set.pi Set.univ
          (fun _ : Fin (2 * n) => Set.Icc 0 (max (Real.log R₁) (Real.log R₂))),
        crProd (2 * n) z := by
    rw [cr_sq n (max (Real.log R₁) (Real.log R₂)) (by omega : 0 < n),
      cr_ae_pi (2 * n) (max (Real.log R₁) (Real.log R₂)) (crProd (2 * n))]
  have hcarl_m : |(∫ z in Set.pi Set.univ
        (fun _ : Fin (2 * n) => Set.Icc 0 (min (Real.log R₁) (Real.log R₂))),
        crProd (2 * n) z) - min (Real.log R₁) (Real.log R₂) * c| ≤ C0 := by
    rw [hcdef]
    exact hC0 (min (Real.log R₁) (Real.log R₂)) (le_min hlogR₁ hlogR₂)
  have hcarl_M : |(∫ z in Set.pi Set.univ
        (fun _ : Fin (2 * n) => Set.Icc 0 (max (Real.log R₁) (Real.log R₂))),
        crProd (2 * n) z) - max (Real.log R₁) (Real.log R₂) * c| ≤ C0 := by
    rw [hcdef]
    exact hC0 (max (Real.log R₁) (Real.log R₂)) (le_max_of_le_left hlogR₁)
  have hm1 : min (Real.log R₁) (Real.log R₂) * c - C0
      ≤ SphereLib.Analysis.cycMoment n (Set.Ioo 0 (Real.log R₁)) (Set.Ioo 0 (Real.log R₂))
          (fun x y => crK (x - y)) := by
    have h1 : min (Real.log R₁) (Real.log R₂) * c - C0
        ≤ ∫ z in Set.pi Set.univ
            (fun _ : Fin (2 * n) => Set.Icc 0 (min (Real.log R₁) (Real.log R₂))),
          crProd (2 * n) z := by
      have := abs_le.mp hcarl_m
      linarith
    rw [← hsq1] at h1
    exact le_trans h1 hlo
  have hm2 : SphereLib.Analysis.cycMoment n (Set.Ioo 0 (Real.log R₁)) (Set.Ioo 0 (Real.log R₂))
        (fun x y => crK (x - y))
      ≤ max (Real.log R₁) (Real.log R₂) * c + C0 := by
    have h1 : (∫ z in Set.pi Set.univ
          (fun _ : Fin (2 * n) => Set.Icc 0 (max (Real.log R₁) (Real.log R₂))),
          crProd (2 * n) z) ≤ max (Real.log R₁) (Real.log R₂) * c + C0 := by
      have := abs_le.mp hcarl_M
      linarith
    rw [← hsq2] at h1
    exact le_trans hhi h1
  rw [htr]
  have hgoal : |SphereLib.Analysis.cycMoment n
        (Set.Ioo 0 (Real.log R₁)) (Set.Ioo 0 (Real.log R₂)) (fun x y => crK (x - y))
        - Real.log R * c| ≤ C0 + c * Real.log A := by
    have e1 := abs_le.mp hmR
    have e2 := abs_le.mp hMR
    rw [abs_le]
    constructor
    · have h := hm1
      nlinarith [mul_nonneg hc (Real.log_nonneg hA)]
    · have h := hm2
      nlinarith [mul_nonneg hc (Real.log_nonneg hA)]
  rw [hcdef]
  exact hgoal


end SphereLib.Slepian.Internal.SincModelMoments.LogCoordinates.Proof
