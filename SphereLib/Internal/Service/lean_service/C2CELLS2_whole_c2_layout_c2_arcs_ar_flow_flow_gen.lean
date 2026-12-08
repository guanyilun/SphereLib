import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_flow -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen

theorem basis_expand (v : Fin 3 → ℝ) : v = ∑ i : Fin 3, v i • Pi.single i (1:ℝ) := by
  funext j
  have hsum : (∑ i : Fin 3, v i • Pi.single i (1:ℝ)) j
      = ∑ i : Fin 3, (v i • Pi.single i (1:ℝ)) j := Finset.sum_apply j Finset.univ _
  rw [hsum]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp

theorem fderiv_dot_grad (f : (Fin 3 → ℝ) → ℝ) (x v : Fin 3 → ℝ) :
    fderiv ℝ f x v = c2Grad f x ⬝ᵥ v := by
  have hv := basis_expand v
  calc fderiv ℝ f x v
      = fderiv ℝ f x (∑ i : Fin 3, v i • Pi.single i (1:ℝ)) := by rw [← hv]
    _ = ∑ i : Fin 3, fderiv ℝ f x (v i • Pi.single i (1:ℝ)) :=
        map_sum (fderiv ℝ f x) (fun i => v i • Pi.single i (1:ℝ)) Finset.univ
    _ = ∑ i : Fin 3, v i * fderiv ℝ f x (Pi.single i (1:ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [map_smul, smul_eq_mul]
    _ = c2Grad f x ⬝ᵥ v := by
        simp only [c2Grad, dotProduct]
        exact Finset.sum_congr rfl (fun i _hi => by ring)
theorem c2Nrm_eq (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    c2Nrm f x = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • c2T f x := by
  show (Real.sqrt ((c2Grad f x - (c2Grad f x ⬝ᵥ x) • x) ⬝ᵥ (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x)))⁻¹ •
      (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x) = _
  rfl
theorem cross_first (s : ℝ) (u v : Fin 3 → ℝ) : crossProduct (s • u) v = s • crossProduct u v := by
  rw [map_smul]
  rfl

theorem cross_sub (u w v : Fin 3 → ℝ) :
    crossProduct (u - w) v = crossProduct u v - crossProduct w v := by
  rw [map_sub]
  rfl

theorem c2X_eq (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    c2X f x = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • (c2Grad f x ⨯₃ x) := by
  have hA : c2Nrm f x = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • c2T f x := c2Nrm_eq f x
  calc c2X f x = crossProduct (c2Nrm f x) x := rfl
    _ = crossProduct ((Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • c2T f x) x := by rw [hA]
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • crossProduct (c2T f x) x := cross_first _ _ _
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ •
        crossProduct (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x) x := rfl
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ •
        (crossProduct (c2Grad f x) x - crossProduct ((c2Grad f x ⬝ᵥ x) • x) x) := by rw [cross_sub]
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ •
        (crossProduct (c2Grad f x) x - (c2Grad f x ⬝ᵥ x) • crossProduct x x) := by rw [cross_first]
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ •
        (crossProduct (c2Grad f x) x - (c2Grad f x ⬝ᵥ x) • 0) := by rw [cross_self]
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • crossProduct (c2Grad f x) x := by
        rw [smul_zero, sub_zero]

theorem X_dot_x (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : x ⬝ᵥ c2X f x = 0 := by
  show x ⬝ᵥ crossProduct (c2Nrm f x) x = 0
  exact dot_cross_self (c2Nrm f x) x

theorem grad_dot_X (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : c2Grad f x ⬝ᵥ c2X f x = 0 := by
  rw [c2X_eq, dotProduct_smul, smul_eq_mul, dot_self_cross, mul_zero]
theorem fderiv_X_zero (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    fderiv ℝ f x (c2X f x) = 0 := by
  rw [fderiv_dot_grad, grad_dot_X]
theorem dot_sq_sub (u v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    (u - (u ⬝ᵥ v) • v) ⬝ᵥ (u - (u ⬝ᵥ v) • v) = u ⬝ᵥ u - (u ⬝ᵥ v) ^ 2 := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v u, hv]
  ring

theorem cs_dot_le_sqrt (u v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) := by
  have hnn : 0 ≤ (u - (u ⬝ᵥ v) • v) ⬝ᵥ (u - (u ⬝ᵥ v) • v) :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_self_nonneg _
  rw [dot_sq_sub u v hv] at hnn
  have hs : 0 ≤ u ⬝ᵥ u :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_self_nonneg u
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ (Real.sqrt (u ⬝ᵥ u)) ^ 2 := by rw [Real.sq_sqrt hs]; linarith
  exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

theorem tang_grad_bound (f : (Fin 3 → ℝ) → ℝ) (x v : Fin 3 → ℝ) (l : ℝ)
    (hv : v ⬝ᵥ v = 1) (hvx : v ⬝ᵥ x = 0) (hdv : l ≤ fderiv ℝ f x v) :
    l ≤ Real.sqrt (c2T f x ⬝ᵥ c2T f x) := by
  have key : fderiv ℝ f x v = c2Grad f x ⬝ᵥ v := fderiv_dot_grad f x v
  have htv : c2T f x ⬝ᵥ v = c2Grad f x ⬝ᵥ v := by
    simp only [c2T, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm x v, hvx, mul_zero, sub_zero]
  have h2 : |c2T f x ⬝ᵥ v| ≤ Real.sqrt (c2T f x ⬝ᵥ c2T f x) := cs_dot_le_sqrt (c2T f x) v hv
  have h1 : l ≤ c2T f x ⬝ᵥ v := by rw [htv, ← key]; exact hdv
  have h3 : c2T f x ⬝ᵥ v ≤ |c2T f x ⬝ᵥ v| := le_abs_self _
  exact le_trans (le_trans h1 h3) h2
theorem z_compact (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    IsCompact {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact.main f hf
theorem c2_fderiv_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : Fin 3 → ℝ => fderiv ℝ f x) := by
  have h2 : ContDiff ℝ 2 (Function.uncurry (fun (_ y : Fin 3 → ℝ) => f y)) := by
    show ContDiff ℝ 2 (f ∘ Prod.snd)
    exact hf.comp contDiff_snd
  have h1 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => (x : Fin 3 → ℝ)) := contDiff_id
  exact ContDiff.fderiv (m := 2) (n := 1) h2 h1 (by norm_num)

theorem c2_grad_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (c2Grad f) := by
  have h1 := c2_fderiv_contDiff f hf
  rw [contDiff_pi]
  intro i
  exact ContDiff.clm_apply h1 contDiff_const

theorem c2_gradcoord_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (fun x : Fin 3 → ℝ => c2Grad f x i) := by
  have h1 := c2_fderiv_contDiff f hf
  exact ContDiff.clm_apply h1 contDiff_const

theorem c2_fderiv_self_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : Fin 3 → ℝ => fderiv ℝ f x x) := by
  exact ContDiff.clm_apply (c2_fderiv_contDiff f hf) contDiff_id

theorem c2T_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : Fin 3 → ℝ => c2T f x) := by
  have key : (fun x : Fin 3 → ℝ => c2T f x)
      = fun x => c2Grad f x - (fderiv ℝ f x x) • x := by
    funext x
    show c2Grad f x - (c2Grad f x ⬝ᵥ x) • x = c2Grad f x - (fderiv ℝ f x x) • x
    rw [fderiv_dot_grad f x x]
  rw [key]
  exact ContDiff.sub (c2_grad_contDiff f hf)
    (ContDiff.smul (c2_fderiv_self_contDiff f hf) contDiff_id)

theorem c2Nrm_contDiffAt (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) : ContDiffAt ℝ 1 (c2Nrm f) x := by
  have hg := c2T_contDiff f hf
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Fin 3 → ℝ => c2T f x i) :=
    fun i => contDiff_pi.mp hg i
  have hdot : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => c2T f x ⬝ᵥ c2T f x) :=
    ContDiff.sum (fun i _ => ContDiff.mul (hcoord i) (hcoord i))
  have hsq : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => Real.sqrt (c2T f y ⬝ᵥ c2T f y)) x :=
    ContDiffAt.sqrt hdot.contDiffAt (ne_of_gt ht)
  have hne : Real.sqrt (c2T f x ⬝ᵥ c2T f x) ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have hinv : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => (Real.sqrt (c2T f y ⬝ᵥ c2T f y))⁻¹) x :=
    ContDiffAt.inv hsq hne
  have hsm : ContDiffAt ℝ 1
      (fun y : Fin 3 → ℝ => (Real.sqrt (c2T f y ⬝ᵥ c2T f y))⁻¹ • c2T f y) x :=
    ContDiffAt.smul hinv hg.contDiffAt
  have hcn : c2Nrm f
      = fun x => (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • c2T f x :=
    funext (fun x => c2Nrm_eq f x)
  rw [hcn]
  exact hsm

theorem c2Nrm_coord_contDiffAt (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y i) x :=
  contDiffAt_pi.mp (c2Nrm_contDiffAt f hf x ht) i


theorem c2X_coord_contDiffAt (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2X f y i) x := by
  have hn : ∀ j : Fin 3, ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y j) x :=
    c2Nrm_coord_contDiffAt f hf x ht
  have hid : ContDiffAt ℝ 1 (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) x := ContDiff.contDiffAt contDiff_id
  have hco : ∀ j : Fin 3, ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => y j) x :=
    fun j => contDiffAt_pi.mp hid j
  fin_cases i
  · show ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y 1 * y 2 - c2Nrm f y 2 * y 1) x
    exact ContDiffAt.sub (ContDiffAt.mul (hn 1) (hco 2)) (ContDiffAt.mul (hn 2) (hco 1))
  · show ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y 2 * y 0 - c2Nrm f y 0 * y 2) x
    exact ContDiffAt.sub (ContDiffAt.mul (hn 2) (hco 0)) (ContDiffAt.mul (hn 0) (hco 2))
  · show ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y 0 * y 1 - c2Nrm f y 1 * y 0) x
    exact ContDiffAt.sub (ContDiffAt.mul (hn 0) (hco 1)) (ContDiffAt.mul (hn 1) (hco 0))

theorem c2X_contDiffAt (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) : ContDiffAt ℝ 1 (c2X f) x :=
  contDiffAt_pi.mpr (c2X_coord_contDiffAt f hf x ht)

theorem c2X_contDiffAt_on_Z (f : (Fin 3 → ℝ) → ℝ) (l : ℝ)
    (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hfx : f x = 0) : ContDiffAt ℝ 1 (c2X f) x := by
  obtain ⟨v, hv, hvx, hle⟩ := htr x hx hfx
  have hsq : l ≤ Real.sqrt (c2T f x ⬝ᵥ c2T f x) := tang_grad_bound f x v l hv hvx hle
  have hpos : 0 < Real.sqrt (c2T f x ⬝ᵥ c2T f x) := lt_of_lt_of_le hl hsq
  exact c2X_contDiffAt f hf x (Real.sqrt_pos.mp hpos)

/-- A trajectory on a time set, with values in the invariant set. -/
def FGCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (Z : Set E) (γ : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt γ (V (γ t)) t ∧ γ t ∈ Z

theorem fg_dot_deriv {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) :
    HasDerivAt (fun u => γ u ⬝ᵥ γ u) (v ⬝ᵥ γ t + γ t ⬝ᵥ v) t := by
  have hc : ∀ i, HasDerivAt (fun u => γ u i) (v i) t := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t h)
  simpa only [dotProduct, ← Finset.sum_add_distrib, Pi.mul_apply] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hc i).mul (hc i)))

theorem fg_const_on_Ioo {g : ℝ → ℝ} {a b s t : ℝ} (hs : s ∈ Set.Ioo a b)
    (ht : t ∈ Set.Ioo a b) (h : ∀ u ∈ Set.Ioo a b, HasDerivAt g 0 u) : g t = g s :=
  isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun u hu => (h u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (h u hu).deriv) ht hs

theorem fg_invariant {f : (Fin 3 → ℝ) → ℝ} (hf : Differentiable ℝ f)
    {γ : ℝ → Fin 3 → ℝ} {a b s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hz : γ s ⬝ᵥ γ s = 1 ∧ f (γ s) = 0)
    (h : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (c2X f (γ t)) t) :
    FGCurve (c2X f) {x | x ⬝ᵥ x = 1 ∧ f x = 0} γ (Set.Ioo a b) := by
  have hsq : ∀ u ∈ Set.Ioo a b, HasDerivAt (fun t => γ t ⬝ᵥ γ t) 0 u := by
    intro u hu
    simpa only [dotProduct_comm (c2X f (γ u)) (γ u), X_dot_x, add_zero] using
      fg_dot_deriv (h u hu)
  have hval : ∀ u ∈ Set.Ioo a b, HasDerivAt (fun t => f (γ t)) 0 u := by
    intro u hu
    change HasDerivAt (f ∘ γ) 0 u
    simpa only [fderiv_X_zero, Function.comp_apply] using (hf (γ u)).hasFDerivAt.comp_hasDerivAt u (h u hu)
  intro t ht
  exact ⟨h t ht, (fg_const_on_Ioo hs ht hsq).trans hz.1, (fg_const_on_Ioo hs ht hval).trans hz.2⟩

theorem fg_compact_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {V : E → E} (hZ : IsCompact Z) (hV : ∀ x ∈ Z, ContDiffAt ℝ 1 V x) :
    ∃ K, LipschitzOnWith K V Z := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hZ
  intro x hx
  obtain ⟨K, U, hU, hLip⟩ := (hV x hx).exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hLip⟩

theorem fg_uniform_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Z : Set E} {V : E → E} (hZ : IsCompact Z)
    (hV : ∀ x ∈ Z, ContDiffAt ℝ 1 V x) :
    ∃ δ > (0 : ℝ), ∀ z ∈ Z, ∃ γ : ℝ → E, γ 0 = z ∧
      ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt γ (V (γ t)) t := by
  classical
  have hlocal (x : Z) := (hV x x.property).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  choose R hR D hD H using hlocal
  let U (x : Z) := Metric.ball (x : E) (R x)
  obtain ⟨S, hS⟩ := hZ.elim_nhds_subcover' (fun x hx => U ⟨x, hx⟩)
    (fun x hx => Metric.ball_mem_nhds _ (hR ⟨x, hx⟩))
  rcases S.eq_empty_or_nonempty with hEmpty | hNe
  · refine ⟨1, zero_lt_one, fun z hz => ?_⟩
    have hz' := hS hz
    simp [hEmpty] at hz'
  · obtain ⟨i, hi, hmin⟩ := S.exists_min_image D hNe
    refine ⟨D i, hD i, fun z hz => ?_⟩
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp (hS hz)
    obtain ⟨γ, hγ, hODE⟩ := H j z (Metric.ball_subset_closedBall hzj)
    refine ⟨γ, hγ, fun t ht => hODE t ?_⟩
    have hd := hmin j hj
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem fg_paste {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {V : E → E} {a c b : ℝ} {u v : ℝ → E} (hac : a ≤ c) (hcb : c ≤ b)
    (hu : FGCurve V Z u (Set.Icc a c)) (hv : FGCurve V Z v (Set.Icc c b))
    (heq : u c = v c) :
    ∃ w : ℝ → E, FGCurve V Z w (Set.Icc a b) ∧
      Set.EqOn w u (Set.Icc a c) ∧ Set.EqOn w v (Set.Icc c b) := by
  let w (t : ℝ) := if t < c then u t else v t
  have hleft : Set.EqOn w u (Set.Iic c) := by
    intro t ht
    rcases lt_or_eq_of_le (Set.mem_Iic.mp ht) with h | rfl
    · simp [w, h]
    · simp [w, heq]
  have hright : Set.EqOn w v (Set.Ici c) := by
    intro t ht
    exact ite_eq_right (not_lt.mpr ht)
  refine ⟨w, ?_, fun t ht => hleft ht.2, fun t ht => hright ht.1⟩
  intro t ht
  rcases lt_trichotomy t c with h | heqtc | h
  · have he : Filter.EventuallyEq (nhds t) w u := by
      filter_upwards [Iio_mem_nhds h] with s hs using hleft (Set.mem_Iic.mpr (le_of_lt (Set.mem_Iio.mp hs)))
    have hwu := hleft (Set.mem_Iic.mpr (le_of_lt h))
    rw [hwu]
    have H := hu t ⟨ht.1, le_of_lt h⟩
    exact ⟨H.1.congr_of_eventuallyEq he, H.2⟩
  · subst t
    have hwu : w c = u c := hleft (Set.mem_Iic.mpr le_rfl)
    have hwv : w c = v c := hright (Set.mem_Ici.mpr le_rfl)
    have h₁ : HasDerivWithinAt w (V (w c)) (Set.Iic c) c := by
      rw [hwu]
      exact (hu c ⟨hac, le_rfl⟩).1.hasDerivWithinAt.congr hleft hwu
    have h₂ : HasDerivWithinAt w (V (w c)) (Set.Ici c) c := by
      rw [hwv]
      exact (hv c ⟨le_rfl, hcb⟩).1.hasDerivWithinAt.congr hright hwv
    have hd := h₁.union h₂
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hd
    exact ⟨hd, hwv.symm ▸ (hv c ⟨le_rfl, hcb⟩).2⟩
  · have he : Filter.EventuallyEq (nhds t) w v := by
      filter_upwards [Ioi_mem_nhds h] with s hs using hright (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hs)))
    have hwv := hright (Set.mem_Ici.mpr (le_of_lt h))
    rw [hwv]
    have H := hv t ⟨le_of_lt h, ht.2⟩
    exact ⟨H.1.congr_of_eventuallyEq he, H.2⟩

theorem fg_shift_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {V : E → E} {u : ℝ → E} {I J : Set ℝ} {s : ℝ}
    (hu : FGCurve V Z u I) (hJ : ∀ t ∈ J, t - s ∈ I) :
    FGCurve V Z (fun t => u (t - s)) J := by
  intro t ht
  have H := hu (t - s) (hJ t ht)
  exact ⟨HasDerivAt.comp_sub_const t s H.1, H.2⟩

theorem fg_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {V : E → E} {d a b : ℝ} (hd : 0 < d) (hab : a ≤ b)
    (hlocal : ∀ z ∈ Z, ∃ u : ℝ → E, u 0 = z ∧ FGCurve V Z u (Set.Ioo (-(2 * d)) (2 * d)))
    {γ : ℝ → E} (hγ : FGCurve V Z γ (Set.Icc a b)) :
    ∃ w : ℝ → E, FGCurve V Z w (Set.Icc (a - d) (b + d)) ∧ Set.EqOn w γ (Set.Icc a b) := by
  obtain ⟨u, hu0, hu⟩ := hlocal (γ a) (hγ a ⟨le_rfl, hab⟩).2
  obtain ⟨v, hv0, hv⟩ := hlocal (γ b) (hγ b ⟨hab, le_rfl⟩).2
  have hLeft : FGCurve V Z (fun t => u (t - a)) (Set.Icc (a - d) a) :=
    fg_shift_sub hu (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hRight : FGCurve V Z (fun t => v (t - b)) (Set.Icc b (b + d)) :=
    fg_shift_sub hv (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨w₁, hw₁, _, he₁⟩ := fg_paste (by linarith) hab hLeft hγ (by simpa using hu0)
  have hb₁ : w₁ b = v (b - b) := by rw [he₁ (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩), sub_self, hv0]
  obtain ⟨w₂, hw₂, he₂, _⟩ := fg_paste (by linarith) (by linarith) hw₁ hRight hb₁
  refine ⟨w₂, hw₂, fun t ht => (he₂ ?_).trans (he₁ ht)⟩
  exact ⟨by linarith [ht.1], ht.2⟩

theorem fg_bounded_curves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {V : E → E} {d : ℝ} (hd : 0 < d)
    (hlocal : ∀ z ∈ Z, ∃ u : ℝ → E, u 0 = z ∧ FGCurve V Z u (Set.Ioo (-(2 * d)) (2 * d)))
    {z : E} (hz : z ∈ Z) (n : ℕ) :
    ∃ u : ℝ → E, u 0 = z ∧ FGCurve V Z u (Set.Icc (-(n * d)) (n * d)) := by
  induction n with
  | zero =>
    obtain ⟨u, hu0, hu⟩ := hlocal z hz
    refine ⟨u, hu0, fun t ht => hu t ?_⟩
    have ht0 : t = 0 := by simpa using ht
    subst t
    exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    obtain ⟨u, hu0, hu⟩ := ih
    have hn : 0 ≤ (n : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd.le
    obtain ⟨w, hw, he⟩ := fg_extend hd (by linarith) hlocal hu
    refine ⟨w, (he (show 0 ∈ Set.Icc (-(n * d)) (n * d) from ⟨by linarith, hn⟩)).trans hu0,
      fun t ht => hw t ?_⟩
    push_cast at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem fg_agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {V : E → E} {K : NNReal} (hLip : LipschitzOnWith K V Z)
    {u v : ℝ → E} {a b s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hu : FGCurve V Z u (Set.Ioo a b)) (hv : FGCurve V Z v (Set.Ioo a b))
    (he : u s = v s) : Set.EqOn u v (Set.Ioo a b) :=
  ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => Z)
    (fun _ _ => hLip) hs hu hv he

theorem fg_nat_cover {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∃ n : ℕ, t ∈ Set.Ioo (-(n * d)) (n * d) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / d)
  exact ⟨n, abs_lt.mp ((div_lt_iff₀ hd).mp hn)⟩

theorem fg_entire_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {V : E → E} {K : NNReal} (hLip : LipschitzOnWith K V Z)
    {d : ℝ} (hd : 0 < d)
    (hlocal : ∀ z ∈ Z, ∃ u : ℝ → E, u 0 = z ∧ FGCurve V Z u (Set.Ioo (-(2 * d)) (2 * d)))
    {z : E} (hz : z ∈ Z) :
    ∃ u : ℝ → E, u 0 = z ∧ FGCurve V Z u Set.univ := by
  classical
  choose g hg0 hg using fg_bounded_curves hd hlocal hz
  choose N hN using fg_nat_cover hd
  let u (t : ℝ) := g (N t) t
  have hagree (n : ℕ) : Set.EqOn u (g n) (Set.Ioo (-(n * d)) (n * d)) := by
    intro t ht
    let r : ℝ := min ((N t : ℝ) * d) (n * d)
    have htr : t ∈ Set.Ioo (-r) r := by
      have h₁ := abs_lt.mpr (hN t)
      have h₂ := abs_lt.mpr ht
      exact abs_lt.mp (lt_min h₁ h₂)
    have hr : 0 < r := lt_of_le_of_lt (abs_nonneg t) (abs_lt.mpr htr)
    have hsub (m : ℕ) (hm : r ≤ m * d) : Set.Ioo (-r) r ⊆ Set.Icc (-(m * d)) (m * d) := by
      intro q hq
      exact ⟨by linarith [hq.1], le_trans hq.2.le hm⟩
    have H := fg_agree hLip (s := 0) (show 0 ∈ Set.Ioo (-r) r from ⟨by linarith, hr⟩)
      (fun q hq => hg (N t) q (hsub _ (min_le_left _ _) hq))
      (fun q hq => hg n q (hsub _ (min_le_right _ _) hq))
      ((hg0 (N t)).trans (hg0 n).symm)
    exact H htr
  refine ⟨u, hg0 (N 0), fun t _ => ?_⟩
  let n := N t
  have ht : t ∈ Set.Ioo (-(n * d)) (n * d) := hN t
  have he : Filter.EventuallyEq (nhds t) u (g n) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq using hagree n hq
  have H := hg n t (Set.Ioo_subset_Icc_self ht)
  rw [hagree n ht]
  exact ⟨H.1.congr_of_eventuallyEq he, H.2⟩

theorem fg_complete_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {V : E → E} {K : NNReal} (hLip : LipschitzOnWith K V Z)
    (hex : ∀ z ∈ Z, ∃ u : ℝ → E, u 0 = z ∧ FGCurve V Z u Set.univ) :
    ∃ Φ : E → ℝ → E,
      (∀ z ∈ Z, FGCurve V Z (Φ z) Set.univ) ∧
      (∀ z ∈ Z, Φ z 0 = z) ∧
      (∀ z ∈ Z, ∀ s t, Φ (Φ z s) t = Φ z (s + t)) := by
  classical
  let Φ (z : E) : ℝ → E := if hz : z ∈ Z then (hex z hz).choose else fun _ => z
  have H (z : E) (hz : z ∈ Z) : Φ z 0 = z ∧ FGCurve V Z (Φ z) Set.univ := by
    simpa only [Φ, dif_pos hz] using (hex z hz).choose_spec
  refine ⟨Φ, fun z hz => (H z hz).2, fun z hz => (H z hz).1, ?_⟩
  intro z hz s t
  have hs : Φ z s ∈ Z := ((H z hz).2 s (Set.mem_univ s)).2
  have hg (q : ℝ) : HasDerivAt (fun t => Φ z (s + t)) (V (Φ z (s + q))) q ∧
      Φ z (s + q) ∈ Z := by
    have h := (H z hz).2 (s + q) (Set.mem_univ _)
    exact ⟨HasDerivAt.comp_const_add s q h.1, h.2⟩
  have he : Φ (Φ z s) 0 = Φ z (s + 0) := by simpa only [add_zero] using (H _ hs).1
  exact congrFun (ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => Z)
    (fun _ => hLip) (fun q => (H _ hs).2 q (Set.mem_univ q)) hg he) t

theorem main (f : (Fin 3 → ℝ) → ℝ) (l : ℝ) (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) :
    ∃ (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (r : ℝ), 0 < r ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ t,
        Φ z t ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}) ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, Φ z 0 = z) ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ s t, Φ (Φ z s) t = Φ z (s + t)) ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ s,
        HasDerivAt (fun t => Φ z t) (c2X f (Φ z s)) s) := by
  let Z : Set (Fin 3 → ℝ) := {x | x ⬝ᵥ x = 1 ∧ f x = 0}
  have hZ : IsCompact Z := z_compact f hf.continuous
  have hV (x : Fin 3 → ℝ) (hx : x ∈ Z) : ContDiffAt ℝ 1 (c2X f) x :=
    c2X_contDiffAt_on_Z f l hf hl htr x hx.1 hx.2
  obtain ⟨K, hLip⟩ := fg_compact_lip hZ hV
  obtain ⟨δ, hδ, H⟩ := fg_uniform_local hZ hV
  have hlocal : ∀ z ∈ Z, ∃ u : ℝ → Fin 3 → ℝ, u 0 = z ∧
      FGCurve (c2X f) Z u (Set.Ioo (-(2 * (δ / 2))) (2 * (δ / 2))) := by
    rw [show 2 * (δ / 2) = δ by ring]
    intro z hz
    obtain ⟨u, hu0, hu⟩ := H z hz
    have h0 : 0 ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
    refine ⟨u, hu0, fg_invariant (hf.differentiable (by decide)) h0 ?_ hu⟩
    rw [hu0]
    exact hz
  obtain ⟨Φ, hΦ, hzero, hadd⟩ := fg_complete_flow hLip
    (fun _ hz => fg_entire_curve hLip (half_pos hδ) hlocal hz)
  exact ⟨Φ, 1, zero_lt_one, fun z hz t => (hΦ z hz t (Set.mem_univ t)).2,
    hzero, hadd, fun z hz t => (hΦ z hz t (Set.mem_univ t)).1⟩


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen
