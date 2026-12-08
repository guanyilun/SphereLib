import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp

noncomputable def lV (V : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap V.mulVecLin

theorem lV_apply (V : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : lV V x = V *ᵥ x := rfl

theorem so3_orth (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : V.transpose * V = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (A := V)).mp
    (Matrix.mem_specialOrthogonalGroup_iff (A := V).mp hV).1

theorem so3_orthR (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : V * V.transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff (A := V)).mp
    (Matrix.mem_specialOrthogonalGroup_iff (A := V).mp hV).1

theorem vecMul_eq (V : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) :
    a ᵥ* V = V.transpose *ᵥ a := by
  have h2 := Matrix.vecMul_transpose (V.transpose) a
  rw [Matrix.transpose_transpose] at h2
  exact h2

theorem dot_T (V : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    (V.transpose *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (V *ᵥ b) := by
  rw [← vecMul_eq V a]
  exact (Matrix.dotProduct_mulVec a V b).symm

theorem dot_pres (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V.transpose * V = 1)
    (x y : Fin 3 → ℝ) : (V *ᵥ x) ⬝ᵥ (V *ᵥ y) = x ⬝ᵥ y := by
  have h1 : (V *ᵥ x) ⬝ᵥ (V *ᵥ y) = x ⬝ᵥ (V.transpose *ᵥ (V *ᵥ y)) := by
    have h := dot_T V.transpose x (V *ᵥ y)
    rw [Matrix.transpose_transpose] at h
    exact h
  have h2 : V.transpose *ᵥ (V *ᵥ y) = (V.transpose * V) *ᵥ y := Matrix.mulVec_mulVec y V.transpose V
  rw [h1, h2, hV, Matrix.one_mulVec]

theorem dot_presT (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V * V.transpose = 1)
    (x y : Fin 3 → ℝ) : (V.transpose *ᵥ x) ⬝ᵥ (V.transpose *ᵥ y) = x ⬝ᵥ y := by
  have h1 := dot_T V x (V.transpose *ᵥ y)
  have h2 : V *ᵥ (V.transpose *ᵥ y) = (V * V.transpose) *ᵥ y := Matrix.mulVec_mulVec y V V.transpose
  rw [h1, h2, hV, Matrix.one_mulVec]

theorem mul_T (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V * V.transpose = 1)
    (x : Fin 3 → ℝ) : V *ᵥ (V.transpose *ᵥ x) = x := by
  have h : V *ᵥ (V.transpose *ᵥ x) = (V * V.transpose) *ᵥ x := Matrix.mulVec_mulVec x V V.transpose
  rw [h, hV, Matrix.one_mulVec]

theorem T_mul (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V.transpose * V = 1)
    (x : Fin 3 → ℝ) : V.transpose *ᵥ (V *ᵥ x) = x := by
  have h : V.transpose *ᵥ (V *ᵥ x) = (V.transpose * V) *ᵥ x := Matrix.mulVec_mulVec x V.transpose V
  rw [h, hV, Matrix.one_mulVec]

theorem gd_T (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    c2gd (V.transpose *ᵥ a) (V.transpose *ᵥ b) = c2gd a b := by
  show Real.arccos ((V.transpose *ᵥ a) ⬝ᵥ (V.transpose *ᵥ b)) = Real.arccos (a ⬝ᵥ b)
  rw [dot_presT V (so3_orthR V hV) a b]

theorem smooth_comp (V : Matrix (Fin 3) (Fin 3) ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (fun x => f (V *ᵥ x)) := by
  have h : (fun x : Fin 3 → ℝ => f (V *ᵥ x)) = f ∘ lV V := rfl
  rw [h]
  exact ContDiff.comp hf (ContinuousLinearMap.contDiff (lV V))

theorem fderiv_comp_mul (V : Matrix (Fin 3) (Fin 3) ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ) :
    fderiv ℝ (fun y => f (V *ᵥ y)) x = (fderiv ℝ f (V *ᵥ x)).comp (lV V) := by
  have hg : HasFDerivAt (fun y : Fin 3 → ℝ => V *ᵥ y) (lV V) x := by
    have : (fun y : Fin 3 → ℝ => V *ᵥ y) = lV V := rfl
    rw [this]
    exact ContinuousLinearMap.hasFDerivAt (lV V)
  have hd : DifferentiableAt ℝ f (V *ᵥ x) :=
    (ContDiff.differentiable hf (by norm_num)).differentiableAt
  exact (hd.hasFDerivAt.comp x hg).fderiv

theorem fderiv_mul_apply (V : Matrix (Fin 3) (Fin 3) ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (x v : Fin 3 → ℝ) :
    fderiv ℝ (fun y => f (V *ᵥ y)) x v = fderiv ℝ f (V *ᵥ x) (V *ᵥ v) := by
  rw [fderiv_comp_mul V f hf x]
  simp only [ContinuousLinearMap.comp_apply, lV_apply]

theorem ifd_mul (V : Matrix (Fin 3) (Fin 3) ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (x v w : Fin 3 → ℝ) :
    iteratedFDeriv ℝ 2 (fun y => f (V *ᵥ y)) x ![v, w]
      = iteratedFDeriv ℝ 2 f (V *ᵥ x) ![V *ᵥ v, V *ᵥ w] := by
  have h := ContinuousLinearMap.iteratedFDeriv_comp_right (lV V) (f := f) hf x (i := 2)
    (by norm_num)
  have h2 : iteratedFDeriv ℝ 2 (fun y => f (V *ᵥ y)) x = iteratedFDeriv ℝ 2 (f ∘ lV V) x := rfl
  rw [h2, h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem unit_pres (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) :
    (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = 1 := by
  rw [dot_pres V (so3_orth V hV) x x, hx]

theorem hyp_comp (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ)
    (h : prHyp f A B l) : prHyp (fun x => f (V *ᵥ x)) A B l := by
  obtain ⟨hf, hl, hbd, htr⟩ := h
  have hV1 : V.transpose * V = 1 := so3_orth V hV
  have hV2 : V * V.transpose = 1 := so3_orthR V hV
  have hunit : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = 1 :=
    fun x hx => unit_pres V hV x hx
  refine ⟨smooth_comp V f hf, hl, ?_, ?_⟩
  · intro x hx v w hv hw
    rw [fderiv_mul_apply V f hf x v, ifd_mul V f hf x v w]
    exact hbd (V *ᵥ x) (hunit x hx) (V *ᵥ v) (V *ᵥ w) (hunit v hv) (hunit w hw)
  · intro x hx hfx
    obtain ⟨v, hv1, hv0, hvl⟩ := htr (V *ᵥ x) (hunit x hx) hfx
    refine ⟨V.transpose *ᵥ v, ?_, ?_, ?_⟩
    · rw [dot_presT V hV2 v v, hv1]
    · rw [dot_T V v x, hv0]
    · rw [fderiv_mul_apply V f hf x (V.transpose *ᵥ v), mul_T V hV2 v]
      exact hvl

theorem arc_comp (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (f : (Fin 3 → ℝ) → ℝ) (P κ r : ℝ)
    (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (hA : c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} P κ r n γ len) :
    c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f (V *ᵥ x) = 0} P κ r n
      (fun j t => V.transpose *ᵥ γ j t) len := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hA
  have hV1 : V.transpose * V = 1 := so3_orth V hV
  have hV2 : V * V.transpose = 1 := so3_orthR V hV
  have hd : ∀ a b : Fin 3 → ℝ, c2gd (V.transpose *ᵥ a) (V.transpose *ᵥ b) = c2gd a b :=
    gd_T V hV
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    show V.transpose *ᵥ γ j (len j) = V.transpose *ᵥ γ j 0
    rw [h3 j]
  · intro j t ht0 ht1
    have hz := h4 j t ht0 ht1
    show (V.transpose *ᵥ γ j t) ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f (V *ᵥ x) = 0}
    simp only [Set.mem_ofPred_eq] at hz ⊢
    obtain ⟨hzn, hzf⟩ := hz
    exact ⟨by rw [dot_presT V hV2 (γ j t) (γ j t), hzn],
      by rw [mul_T V hV2 (γ j t), hzf]⟩
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    obtain ⟨hzn, hzf⟩ := hz
    have hz0 : (V *ᵥ z) ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} := by
      simp only [Set.mem_ofPred_eq]
      exact ⟨by rw [dot_pres V hV1 z z, hzn], hzf⟩
    obtain ⟨j, t, ht0, ht1, hg⟩ := h5 (V *ᵥ z) hz0
    refine ⟨j, t, ht0, ht1, ?_⟩
    show V.transpose *ᵥ γ j t = z
    rw [hg, T_mul V hV1 z]
  · intro j s t hs0 hs1 ht0 ht1
    have hh := h6 j s t hs0 hs1 ht0 ht1
    show c2gd (V.transpose *ᵥ γ j s) (V.transpose *ᵥ γ j t) ≤ c2cd (len j) s t ∧
      (c2cd (len j) s t ≤ r →
        c2cd (len j) s t ≤ c2gd (V.transpose *ᵥ γ j s) (V.transpose *ᵥ γ j t)
          + κ * c2cd (len j) s t ^ 2)
    rw [hd (γ j s) (γ j t)]
    exact hh
  · intro j k s t hs0 hs1 ht0 ht1 hlt
    have hlt' : c2gd (γ j s) (γ k t) < r := by
      rw [← hd (γ j s) (γ k t)]
      exact hlt
    have hh := h7 j k s t hs0 hs1 ht0 ht1 hlt'
    refine ⟨hh.1, ?_⟩
    show c2cd (len j) s t ≤ 2 * c2gd (V.transpose *ᵥ γ j s) (V.transpose *ᵥ γ k t)
    rw [hd (γ j s) (γ k t)]
    exact hh.2

theorem main :
    ∀ (V : Matrix (Fin 3) (Fin 3) ℝ), V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), prHyp f A B l →
    ∀ (P κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} P κ r n γ len →
    prHyp (fun x => f (V *ᵥ x)) A B l ∧ c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f (V *ᵥ x) = 0} P κ r n (fun j t => Vᵀ *ᵥ γ j t) len := by
  intro V hV f A B l hH P κ r n γ len hA
  exact ⟨hyp_comp V hV f A B l hH, arc_comp V hV f P κ r n γ len hA⟩


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp
