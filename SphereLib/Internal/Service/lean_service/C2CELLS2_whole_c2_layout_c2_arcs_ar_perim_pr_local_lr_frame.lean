import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_frame of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_frame

theorem dot_le_sqrt (a b : Fin 3 → ℝ) :
    a ⬝ᵥ b ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3)) a b
  simpa [dotProduct, pow_two] using h

theorem deriv_repr (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    fderiv ℝ f z x = (fun i : Fin 3 => fderiv ℝ f z (Pi.single i 1)) ⬝ᵥ x := by
  let D := fderiv ℝ f z
  have hx : x = ∑ i : Fin 3, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc
    fderiv ℝ f z x = D (∑ i : Fin 3, x i • Pi.single i (1 : ℝ)) := by
      rw [← hx]
    _ = ∑ i : Fin 3, x i * D (Pi.single i (1 : ℝ)) := by
      simp [D, map_sum, map_smul]
    _ = (fun i : Fin 3 => D (Pi.single i 1)) ⬝ᵥ x := by
      simp [dotProduct, D, mul_comm]

theorem columns_so3 (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hd : ∀ i : Fin 3, W i ⬝ᵥ W i = 1)
    (ho : ∀ i j : Fin 3, i = j ∨ W i ⬝ᵥ W j = 0)
    (hdet : Matrix.det W = 1) :
    Matrix.transpose W ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hgram : ∀ i j : Fin 3,
      W i ⬝ᵥ W j = if i = j then (1 : ℝ) else 0 := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij, hij]
      exact hd j
    · rw [if_neg hij]
      rcases ho i j with h | h
      · exact (hij h).elim
      · exact h
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hs : (∑ k : Fin 3, W i k * W j k) = W i ⬝ᵥ W j := rfl
    rw [hs]
    exact hgram i j
  · rw [Matrix.det_transpose, hdet]

theorem cross_frame_facts (a b : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    crossProduct a b ⬝ᵥ a = 0 ∧ crossProduct a b ⬝ᵥ b = 0 ∧
      crossProduct a b ⬝ᵥ crossProduct a b = 1 ∧
      crossProduct b (crossProduct a b) = a := by
  have hac : a ⬝ᵥ crossProduct a b = 0 := dot_self_cross a b
  have hbc : b ⬝ᵥ crossProduct a b = 0 := dot_cross_self a b
  have hcc : crossProduct a b ⬝ᵥ crossProduct a b = 1 := by
    rw [cross_dot_cross, ha, hb, hab, dotProduct_comm b a]
    norm_num
  have hbcross : crossProduct b (crossProduct a b) = a := by
    rw [cross_cross_eq_smul_sub_smul', hb, hab]
    simp
  exact ⟨by rw [dotProduct_comm]; exact hac,
    by rw [dotProduct_comm]; exact hbc, hcc, hbcross⟩

theorem cross_frame_so3 (a b : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    Matrix.transpose (![a, b, crossProduct a b] : Matrix (Fin 3) (Fin 3) ℝ)
        ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let c := crossProduct a b
  let W : Matrix (Fin 3) (Fin 3) ℝ := ![a, b, c]
  have hfacts := cross_frame_facts a b ha hb hab
  have hdet : Matrix.det W = 1 := by
    calc
      Matrix.det W = a ⬝ᵥ crossProduct b c := by
        dsimp [W]
        exact (triple_product_eq_det a b c).symm
      _ = a ⬝ᵥ a := by rw [hfacts.2.2.2]
      _ = 1 := ha
  have hd : ∀ i : Fin 3, W i ⬝ᵥ W i = 1 := by
    intro i
    fin_cases i <;> simp [W, c, ha, hb, hfacts.2.2.1]
  have ho : ∀ i j : Fin 3, i = j ∨ W i ⬝ᵥ W j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [W, c, dotProduct_comm, ha, hb, hab, hfacts.1, hfacts.2.1]
  have hSO : Matrix.transpose W ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    columns_so3 W hd ho hdet
  simpa [W, c] using hSO

theorem frame_construct (z T : Fin 3 → ℝ) (r : ℝ)
    (hz : z ⬝ᵥ z = 1) (htz : T ⬝ᵥ z = 0)
    (hrpos : 0 < r) (hrr : r * r = T ⬝ᵥ T) :
    ∃ V : Matrix (Fin 3) (Fin 3) ℝ,
      V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      V *ᵥ ![-1, 0, 0] = z ∧
      V *ᵥ ![0, -1, 0] = r⁻¹ • T ∧
      V *ᵥ ![0, 0, 1] = crossProduct (-z) (-(r⁻¹ • T)) ∧
      crossProduct (-z) (-(r⁻¹ • T)) ⬝ᵥ z = 0 ∧
      T ⬝ᵥ crossProduct (-z) (-(r⁻¹ • T)) = 0 := by
  let a := -z
  let b := -(r⁻¹ • T)
  let c := crossProduct a b
  let W : Matrix (Fin 3) (Fin 3) ℝ := ![a, b, c]
  let V := Matrix.transpose W
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have ha : a ⬝ᵥ a = 1 := by simp [a, hz]
  have hb : b ⬝ᵥ b = 1 := by
    dsimp [b]
    rw [neg_dotProduct_neg, smul_dotProduct, dotProduct_smul, ← hrr]
    simp only [smul_eq_mul]
    field_simp [hrne]
  have hab : a ⬝ᵥ b = 0 := by
    dsimp [a, b]
    rw [neg_dotProduct_neg, dotProduct_smul, dotProduct_comm z T, htz]
    simp
  have hframe := cross_frame_facts a b ha hb hab
  have hSO : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    have h := cross_frame_so3 a b ha hb hab
    simpa [V, W, c] using h
  have hcol0 : V.col 0 = a := by ext i; rfl
  have hcol1 : V.col 1 = b := by ext i; rfl
  have hcol2 : V.col 2 = c := by ext i; rfl
  have hx0 : ![-1, 0, 0] = -(Pi.single (0 : Fin 3) (1 : ℝ)) := by
    ext i; fin_cases i <;> simp
  have hx1 : ![0, -1, 0] = -(Pi.single (1 : Fin 3) (1 : ℝ)) := by
    ext i; fin_cases i <;> simp
  have hx2 : ![0, 0, 1] = Pi.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hV0 : V *ᵥ ![-1, 0, 0] = z := by
    rw [hx0]
    simp only [Matrix.mulVec_neg, Matrix.mulVec_single_one, hcol0]
    simp [a]
  have hV1 : V *ᵥ ![0, -1, 0] = r⁻¹ • T := by
    rw [hx1]
    simp only [Matrix.mulVec_neg, Matrix.mulVec_single_one, hcol1]
    simp [b]
  have hV2 : V *ᵥ ![0, 0, 1] = c := by
    rw [hx2]
    simp only [Matrix.mulVec_single_one, hcol2]
  have hcz : c ⬝ᵥ z = 0 := by
    have hca : c ⬝ᵥ a = 0 := hframe.1
    rw [show z = -a by simp [a], dotProduct_neg, hca]
    simp
  have hTb : T = -r • b := by
    dsimp [b]
    simp [smul_smul, mul_inv_cancel₀ hrne]
  have hTc : T ⬝ᵥ c = 0 := by
    rw [hTb, smul_dotProduct]
    have hbc : b ⬝ᵥ c = 0 := by
      rw [dotProduct_comm]
      exact hframe.2.1
    rw [hbc]
    simp
  refine ⟨V, hSO, hV0, hV1, ?_, ?_, ?_⟩
  · change V *ᵥ ![0, 0, 1] = c
    exact hV2
  · change c ⬝ᵥ z = 0
    exact hcz
  · change T ⬝ᵥ c = 0
    exact hTc

theorem main : ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ),
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs.prHyp f A B l →
    ∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → f z = 0 →
    ∃ V : Matrix (Fin 3) (Fin 3) ℝ, V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      V *ᵥ ![-1, 0, 0] = z ∧
      fderiv ℝ (fun x => f (V *ᵥ x)) ![-1, 0, 0] ![0, 0, 1] = 0 ∧
      l ≤ fderiv ℝ (fun x => f (V *ᵥ x)) ![-1, 0, 0] ![0, -1, 0] := by
  intro f A B l hpr z hz hfz
  obtain ⟨hf, hl, hbd, htr⟩ := hpr
  obtain ⟨u, hu, huz, hul⟩ := htr z hz hfz
  let G : Fin 3 → ℝ := fun i => fderiv ℝ f z (Pi.single i 1)
  let T : Fin 3 → ℝ := G - (G ⬝ᵥ z) • z
  let r : ℝ := Real.sqrt (T ⬝ᵥ T)
  have hrepr : ∀ x : Fin 3 → ℝ, fderiv ℝ f z x = G ⬝ᵥ x := by
    intro x
    exact deriv_repr f z x
  have huz' : z ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huz
  have htz : T ⬝ᵥ z = 0 := by
    dsimp [T]
    rw [sub_dotProduct, smul_dotProduct, hz]
    simp
  have htu : T ⬝ᵥ u = G ⬝ᵥ u := by
    dsimp [T]
    rw [sub_dotProduct, smul_dotProduct, huz']
    simp
  have hdir : l ≤ G ⬝ᵥ u := by rw [← hrepr u]; exact hul
  have hboundr : l ≤ r := by
    calc
      l ≤ G ⬝ᵥ u := hdir
      _ = T ⬝ᵥ u := htu.symm
      _ ≤ Real.sqrt (T ⬝ᵥ T) * Real.sqrt (u ⬝ᵥ u) := dot_le_sqrt T u
      _ = r := by simp [r, hu]
  have hrpos : 0 < r := lt_of_lt_of_le hl hboundr
  have hTT : 0 ≤ T ⬝ᵥ T := by
    change 0 ≤ ∑ i : Fin 3, T i * T i
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (T i)
  have hrr : r * r = T ⬝ᵥ T := by
    dsimp [r]
    exact Real.mul_self_sqrt hTT
  obtain ⟨V, hV, hV0, hV1, hV2, hcz, hTc⟩ :=
    frame_construct z T r hz htz hrpos hrr
  have hGdecomp : G = T + (G ⬝ᵥ z) • z := by
    dsimp [T]
    rw [sub_add_cancel]
  let c := crossProduct (-z) (-(r⁻¹ • T))
  have hGc : G ⬝ᵥ c = 0 := by
    calc
      G ⬝ᵥ c = (T + (G ⬝ᵥ z) • z) ⬝ᵥ c := by
        exact congrArg (fun v : Fin 3 → ℝ => v ⬝ᵥ c) hGdecomp
      _ = T ⬝ᵥ c + (G ⬝ᵥ z) * (z ⬝ᵥ c) := by
        rw [add_dotProduct, smul_dotProduct]
        simp only [smul_eq_mul]
      _ = 0 := by
        have hzc : z ⬝ᵥ c = 0 := by rw [dotProduct_comm]; exact hcz
        rw [hTc, hzc]
        ring
  have hGT : G ⬝ᵥ T = T ⬝ᵥ T := by
    calc
      G ⬝ᵥ T = (T + (G ⬝ᵥ z) • z) ⬝ᵥ T := by
        exact congrArg (fun v : Fin 3 → ℝ => v ⬝ᵥ T) hGdecomp
      _ = T ⬝ᵥ T + (G ⬝ᵥ z) * (z ⬝ᵥ T) := by
        rw [add_dotProduct, smul_dotProduct]
        simp only [smul_eq_mul]
      _ = T ⬝ᵥ T := by
        have hzt : z ⬝ᵥ T = 0 := by rw [dotProduct_comm]; exact htz
        rw [hzt]
        ring
  have hDnorm : fderiv ℝ f z (r⁻¹ • T) = r := by
    calc
      fderiv ℝ f z (r⁻¹ • T) = G ⬝ᵥ (r⁻¹ • T) := hrepr _
      _ = r⁻¹ * (G ⬝ᵥ T) := by rw [dotProduct_smul]; simp only [smul_eq_mul]
      _ = r := by
        rw [hGT, ← hrr]
        calc
          r⁻¹ * (r * r) = (r⁻¹ * r) * r := by ring
          _ = r := by rw [inv_mul_cancel₀ (ne_of_gt hrpos)]; ring
  have hchain (w : Fin 3 → ℝ) :
      fderiv ℝ (fun x => f (V *ᵥ x)) ![-1, 0, 0] w =
        fderiv ℝ f z (V *ᵥ w) := by
    rw [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.fderiv_mul_apply
      V f hf ![-1, 0, 0] w, hV0]
  have hzero :
      fderiv ℝ (fun x => f (V *ᵥ x)) ![-1, 0, 0] ![0, 0, 1] = 0 := by
    rw [hchain ![0, 0, 1], hV2, hrepr c, hGc]
  have hdir' :
      fderiv ℝ (fun x => f (V *ᵥ x)) ![-1, 0, 0] ![0, -1, 0] = r := by
    rw [hchain ![0, -1, 0], hV1, hDnorm]
  exact ⟨V, hV, hV0, hzero, by rw [hdir']; exact hboundr⟩


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_frame
