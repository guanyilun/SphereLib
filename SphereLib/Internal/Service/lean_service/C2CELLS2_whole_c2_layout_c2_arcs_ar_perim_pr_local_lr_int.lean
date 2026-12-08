import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp
import SphereLib.Internal.Service.lean_service.SPHROT_whole
import SphereLib.Internal.Service.lean_service.C2CROSS2
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_int of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_int

theorem c2lr_sum_linear_form_rotate
    (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (L : (Fin 3 → ℝ) →L[ℝ] ℝ) :
    ∑ i : Fin 3, (L (V *ᵥ Pi.single i 1)) ^ 2 =
      ∑ i : Fin 3, (L (Pi.single i 1)) ^ 2 := by
  let a : Fin 3 → ℝ := fun i => L (Pi.single i 1)
  have hcoord : ∀ i : Fin 3, L (V *ᵥ Pi.single i 1) = (Vᵀ *ᵥ a) i := by
    intro i
    have hvec : V *ᵥ Pi.single i 1 = ∑ k : Fin 3, (V k i) • Pi.single k 1 := by
      ext k
      simp [Matrix.mulVec, Pi.single_apply]
    calc
      L (V *ᵥ Pi.single i 1) = L (∑ k : Fin 3, (V k i) • Pi.single k 1) := by rw [hvec]
      _ = ∑ k : Fin 3, V k i * a k := by simp [a, map_sum, map_smul]
      _ = (Vᵀ *ᵥ a) i := by
        change (∑ k : Fin 3, V k i * a k) = ∑ k : Fin 3, V k i * a k
        rfl
  have hdot (v : Fin 3 → ℝ) : (∑ i : Fin 3, v i ^ 2) = v ⬝ᵥ v := by
    change (∑ i : Fin 3, v i ^ 2) = ∑ i : Fin 3, v i * v i
    exact Finset.sum_congr rfl (fun i _ => sq (v i))
  calc
    ∑ i : Fin 3, (L (V *ᵥ Pi.single i 1)) ^ 2 = ∑ i : Fin 3, ((Vᵀ *ᵥ a) i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcoord i]
    _ = (Vᵀ *ᵥ a) ⬝ᵥ (Vᵀ *ᵥ a) := hdot _
    _ = a ⬝ᵥ a :=
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.dot_presT
        V (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.so3_orthR V hV) a a
    _ = ∑ i : Fin 3, (L (Pi.single i 1)) ^ 2 := by
      simpa [a] using (hdot a).symm

theorem c2lr_prSg_comp
    (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg
        (fun y => f (V *ᵥ y)) x =
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg
        f (V *ᵥ x) := by
  let g : (Fin 3 → ℝ) → ℝ := fun y => f (V *ᵥ y)
  have hsum :
      (∑ i : Fin 3, (fderiv ℝ g x (Pi.single i 1)) ^ 2) =
        ∑ i : Fin 3, (fderiv ℝ f (V *ᵥ x) (Pi.single i 1)) ^ 2 := by
    calc
      ∑ i : Fin 3, (fderiv ℝ g x (Pi.single i 1)) ^ 2 =
          ∑ i : Fin 3, (fderiv ℝ f (V *ᵥ x) (V *ᵥ Pi.single i 1)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.fderiv_mul_apply V f hf x (Pi.single i 1)]
      _ = ∑ i : Fin 3, (fderiv ℝ f (V *ᵥ x) (Pi.single i 1)) ^ 2 :=
        c2lr_sum_linear_form_rotate V hV (fderiv ℝ f (V *ᵥ x))
  have hrad :
      (∑ i : Fin 3, (fderiv ℝ g x (Pi.single i 1)) ^ 2) -
          (fderiv ℝ g x x) ^ 2 =
        (∑ i : Fin 3, (fderiv ℝ f (V *ᵥ x) (Pi.single i 1)) ^ 2) -
          (fderiv ℝ f (V *ᵥ x) (V *ᵥ x)) ^ 2 := by
    rw [hsum,
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.fderiv_mul_apply V f hf x x]
  unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg
  rw [hrad]

theorem c2lr_unit_sphere_compact :
    IsCompact {x : Fin 3 → ℝ | x ⬝ᵥ x = 1} := by
  let box : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)
  have hbox : IsCompact box := by
    simpa [box] using (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc))
  have hclosed : IsClosed {x : Fin 3 → ℝ | x ⬝ᵥ x = 1} := by
    apply isClosed_eq
    · fun_prop
    · exact continuous_const
  apply hbox.of_isClosed_subset hclosed
  intro x hx
  change ∀ i ∈ (Set.univ : Set (Fin 3)), x i ∈ Set.Icc (-1 : ℝ) 1
  intro i hi
  have hsum : ∑ k : Fin 3, x k ^ 2 = 1 := by
    change (∑ k : Fin 3, x k * x k) = 1 at hx
    convert hx using 1 <;> simp [sq]
  have hterm : x i ^ 2 ≤ 1 := by
    calc
      x i ^ 2 ≤ ∑ k : Fin 3, x k ^ 2 :=
        Finset.single_le_sum (fun k hk => sq_nonneg (x k)) (Finset.mem_univ i)
      _ = 1 := hsum
  have habs : |x i| ≤ 1 := by nlinarith [sq_abs (x i)]
  exact abs_le.mp habs


theorem c2lr_prSg_continuous (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f) := by
  have hfd : Continuous (fun x => fderiv ℝ f x) := hf.continuous_fderiv (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hcoord : ∀ i : Fin 3, Continuous (fun x => fderiv ℝ f x (Pi.single i 1)) := by
    intro i
    exact hfd.clm_apply continuous_const
  have hdiag : Continuous (fun x => fderiv ℝ f x x) := hfd.clm_apply continuous_id
  have hsum : Continuous (fun x : Fin 3 → ℝ => ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) := by
    have hsum' : Continuous
        ((fun x : Fin 3 → ℝ => fderiv ℝ f x (Pi.single 0 1)) ^ 2 +
          (fun x => fderiv ℝ f x (Pi.single 1 1)) ^ 2 +
          (fun x => fderiv ℝ f x (Pi.single 2 1)) ^ 2) :=
      (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)
    convert hsum' using 1
    funext x
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.pow_apply]
  have hrad : Continuous (fun x : Fin 3 → ℝ =>
      (∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) - (fderiv ℝ f x x) ^ 2) :=
    hsum.sub (hdiag.pow 2)
  unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg
  exact Real.continuous_sqrt.comp hrad

theorem c2lr_raw_continuous
    (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (χ : (Fin 3 → ℝ) → ℝ) (hχ : Continuous χ) (ε : ℝ) :
    Continuous (fun x : Fin 3 → ℝ =>
      deriv Real.smoothTransition (f x / ε + 1 / 2) / ε *
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f x * χ x) := by
  have hder : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).continuous_deriv (by norm_num)
  have harg : Continuous (fun x : Fin 3 → ℝ => f x / ε + (1 / 2 : ℝ)) :=
    (hf.continuous.div_const ε).add continuous_const
  exact (((hder.comp harg).div_const ε).mul (c2lr_prSg_continuous f hf)).mul hχ

theorem c2lr_prI_rotate
    (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (χ : (Fin 3 → ℝ) → ℝ) (hχ : Continuous χ) (ε : ℝ) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI
        (fun x => f (V *ᵥ x)) (fun x => χ (V *ᵥ x)) ε =
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε := by
  let S : Set (Fin 3 → ℝ) := {x | x ⬝ᵥ x = 1}
  let H : (Fin 3 → ℝ) → ℝ := fun x =>
    deriv Real.smoothTransition (f x / ε + 1 / 2) / ε *
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f x * χ x
  let G : (Fin 3 → ℝ) → ℝ := fun x => if x ∈ S then H x else 0
  have hH : Continuous H := by
    exact c2lr_raw_continuous f hf χ hχ ε
  have hclosed : IsClosed S := by
    change IsClosed {x : Fin 3 → ℝ | x ⬝ᵥ x = 1}
    apply isClosed_eq
    · fun_prop
    · exact continuous_const
  have hcompact : IsCompact S := by
    exact c2lr_unit_sphere_compact
  have hGmeas : Measurable G :=
    Measurable.ite hclosed.measurableSet hH.measurable measurable_const
  obtain ⟨M₀, hM₀⟩ := hcompact.bddAbove_image (continuous_abs.comp hH).continuousOn
  let M : ℝ := max M₀ 0
  have hGbound : ∀ x : Fin 3 → ℝ, |G x| ≤ M := by
    intro x
    by_cases hx : x ∈ S
    · have hbound : |H x| ≤ M₀ := hM₀ ⟨x, hx, rfl⟩
      simp only [G, if_pos hx]
      change |H x| ≤ max M₀ 0
      exact hbound.trans (le_max_left M₀ 0)
    · simp only [G, if_neg hx]
      change |(0 : ℝ)| ≤ max M₀ 0
      simpa using (le_max_right M₀ 0)
  have hrot := SphereLib.Internal.Service.lean_service.SPHROT_whole.main V G hV hGmeas ⟨M, hGbound⟩
  have hleft :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI
          (fun x => f (V *ᵥ x)) (fun x => χ (V *ᵥ x)) ε =
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ := by
    unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI
    apply intervalIntegral.integral_congr
    intro θ hθ
    apply intervalIntegral.integral_congr
    intro φ hφ
    change deriv Real.smoothTransition
        (f (V *ᵥ SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg
            (fun y => f (V *ᵥ y)) (SphereLib.Slepian.toSphere θ φ) *
          χ (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ =
        G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ
    have hx : SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 :=
      SphereLib.Internal.Service.lean_service.C2CROSS2.toSphere_norm θ φ
    have hxV :
        (V *ᵥ SphereLib.Slepian.toSphere θ φ) ⬝ᵥ
          (V *ᵥ SphereLib.Slepian.toSphere θ φ) = 1 :=
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.unit_pres
        V hV (SphereLib.Slepian.toSphere θ φ) hx
    rw [c2lr_prSg_comp V hV f hf (SphereLib.Slepian.toSphere θ φ) hx]
    simp [G, H, S, hxV]
  have hright :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε =
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ := by
    unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI
    apply intervalIntegral.integral_congr
    intro θ hθ
    apply intervalIntegral.integral_congr
    intro φ hφ
    have hx : SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 :=
      SphereLib.Internal.Service.lean_service.C2CROSS2.toSphere_norm θ φ
    simp [G, H, S, hx]
  calc
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI
        (fun x => f (V *ᵥ x)) (fun x => χ (V *ᵥ x)) ε =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ := hleft
    _ = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ := hrot
    _ = SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε := hright.symm

theorem main :
    ∀ (V : Matrix (Fin 3) (Fin 3) ℝ), V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ (f : (Fin 3 → ℝ) → ℝ), ContDiff ℝ 2 f →
    ∀ (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ) (z : Fin 3 → ℝ),
      V *ᵥ ![-1, 0, 0] = z →
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs.prLocalAt
        (fun x => f (V *ᵥ x)) n (fun j t => Vᵀ *ᵥ γ j t) len ![-1, 0, 0] →
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs.prLocalAt f n γ len z := by
  intro V hV f hf n γ len z hz hlocal
  obtain ⟨η, hη, hlocal⟩ := hlocal
  refine ⟨η, hη, ?_⟩
  intro χ hχ hsupport
  let χ' : (Fin 3 → ℝ) → ℝ := fun x => χ (V *ᵥ x)
  have hχ' : Continuous χ' := by
    exact hχ.comp (by fun_prop)
  have hV1 :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.so3_orth V hV
  have hV2 :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.so3_orthR V hV
  have hsupport' : ∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) → χ' x = 0 := by
    intro x hx
    apply hsupport (V *ᵥ x)
    have hd :
        (V *ᵥ x - z) ⬝ᵥ (V *ᵥ x - z) =
          (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) := by
      rw [← hz, ← Matrix.mulVec_sub]
      exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.dot_pres V hV1 _ _
    rw [hd]
    exact hx
  have hprL :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n
          (fun j t => Vᵀ *ᵥ γ j t) len χ' =
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n γ len χ := by
    unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL
    apply Finset.sum_congr rfl
    intro j hj
    apply intervalIntegral.integral_congr
    intro t ht
    change χ (V *ᵥ (Vᵀ *ᵥ γ j t)) = χ (γ j t)
    rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.mul_T V hV2]
  have hlim := hlocal χ' hχ' hsupport'
  have hlim' : Filter.Tendsto
      (fun ε : ℝ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prL n
        (fun j t => Vᵀ *ᵥ γ j t) len χ')) := by
    apply Filter.Tendsto.congr (fun ε => (c2lr_prI_rotate V hV f hf χ hχ ε))
    exact hlim
  rw [hprL] at hlim'
  exact hlim'


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_int
