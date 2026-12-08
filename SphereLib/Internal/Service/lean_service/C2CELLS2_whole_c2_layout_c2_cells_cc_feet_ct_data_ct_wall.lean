import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_shift
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_band
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_loops
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_wall of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_wall

/-!
The full target statement (proved here only after the two geometric steps recorded in
`answer.md`): given `hArc : c2ArcSystem Z P κ r n γ len`, `hFrame : c2FrameOK Z U κ r`,
`0 ≤ κ`, `0 < r`, a crossing pair `a ∈ Ω`, `b ∉ Ω` with `sphereDist a b < δ / 16` that lies
in no common `ctCell`/`ctSeam`, one shows `ctWallOK Ω Z U κ r n γ len δ s` for all small `δ`
and all `ctShiftOK` shifts `s`, by:
  1. `c2Separates` + covering give `w = γ j t ∈ Z` within `d` of both `toSphere a`, `toSphere b`;
  2. (case analysis, NOT formalized here) with `M = ctM (len j) δ (s j) ≥ 7` walls
     `u_k = s j + k * δ`, either some wall `u_m` has `c2cd (len j) u_m t ≤ δ / 16`, and then the
     flip at wall `m` or the pieces `(m-1, m)` both contain `a` and `b`; or `t` lies strictly
     inside a gap `(u_g, u_h)`, and then `opp_pair`/`opp_pair_wrap` (transversality, proved for
     the parametric case as `opp_pair`; the wrap case needs `opp_pair_wrap`, whose statement is
     in `answer.md`) force `a`, `b` into the same piece `ctCell`/`ctSeam`;
  3. either way the first disjunct of `ctWallOK` holds (wall within `min r (3/4)`, `κ`-bound
     `≤ 1 / 8`, weak sign flip `σ(a) * σ(b) ≤ 0` from `pair_transv` and `pin_sign`), or the
     hypothesis `¬ (common cell ∨ common seam)` is contradicted.
All analytic ingredients are machine-checked below: SO(3) column calculus (`cols_dot`,
`basis_exp`, `coord_sum_sq`), arc metrics (`gam_lipschitz`, `cd_eq_sub`, `cd_eq_wrap`),
the key pair transversality `pair_transv` (from `pair_identity` + `pair_c_sq` + `pair_A_pos`),
sign stability along the loop (`sign_stable`, `sign_stable_wrap`), pinning (`pin_sign`) and the
parametric opposition `opp_pair`.
-/

/-! ## Chunk A: columns of a frame, SO(3) orthonormality, side coordinates -/

noncomputable def colm (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) : Fin 3 → ℝ := fun i => A i k

theorem colm_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (k i : Fin 3) : colm A k i = A i k := rfl

theorem side_eq (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (f x : Fin 3 → ℝ) :
    ctSide U f x = x ⬝ᵥ colm (U f) 1 := by
  show ((U f)ᵀ *ᵥ x) 1 = x ⬝ᵥ colm (U f) 1
  show (∑ i, (U f)ᵀ 1 i * x i) = _
  show (∑ i, U f i 1 * x i) = (∑ i, x i * U f i 1)
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem so3_trans (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : V.transpose * V = 1 :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.so3_orth V hV

theorem so3_transR (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : V * V.transpose = 1 :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.so3_orthR V hV

theorem cols_dot (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) :
    colm V i ⬝ᵥ colm V j = if i = j then (1:ℝ) else 0 := by
  have h := congrFun (congrFun (so3_trans V hV) i) j
  have h2 : (V.transpose * V) i j = (∑ k : Fin 3, V k i * V k j) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by rfl)
  rw [h2, Matrix.one_apply] at h
  show (∑ k, colm V i k * colm V j k) = _
  have key : (fun k : Fin 3 => colm V i k * colm V j k) = fun k => V k i * V k j := rfl
  rw [key]
  exact h

theorem so3_dotT (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    (V.transpose *ᵥ x) ⬝ᵥ (V.transpose *ᵥ y) = x ⬝ᵥ y :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.dot_presT V
    (so3_transR V hV) x y

theorem coord_dot (V : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (k : Fin 3) :
    (V.transpose *ᵥ x) k = x ⬝ᵥ colm V k := by
  show (∑ i, V.transpose k i * x i) = _
  show (∑ i, V i k * x i) = (∑ i, x i * V i k)
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem coord_sum_sq (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (x ⬝ᵥ colm V 0) ^ 2 + (x ⬝ᵥ colm V 1) ^ 2 + (x ⬝ᵥ colm V 2) ^ 2 = x ⬝ᵥ x := by
  have h : (∑ k : Fin 3, (x ⬝ᵥ colm V k) ^ 2) = x ⬝ᵥ x := by
    rw [← so3_dotT V hV x x]
    show (∑ k : Fin 3, (x ⬝ᵥ colm V k) ^ 2) = (∑ i, (V.transpose *ᵥ x) i * (V.transpose *ᵥ x) i)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [coord_dot, pow_two]
  rw [Fin.sum_univ_three] at h
  exact h

theorem dot_self_sq_sum (a : Fin 3 → ℝ) : a ⬝ᵥ a = ∑ i, a i ^ 2 := by
  show (∑ i, a i * a i) = _
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_two])

theorem dot_self_nonneg (a : Fin 3 → ℝ) : 0 ≤ a ⬝ᵥ a := by
  rw [dot_self_sq_sum]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem dot_le_norm (a b : Fin 3 → ℝ) :
    |a ⬝ᵥ b| ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b) := by
  have hcs : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
    show (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i * a i) * (∑ i, b i * b i)
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => a i) (fun i => b i)
    simpa [pow_two] using h
  have hnn : 0 ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b) := by positivity
  refine abs_le_of_sq_le_sq ?_ hnn
  rw [mul_pow, Real.sq_sqrt (dot_self_nonneg a), Real.sq_sqrt (dot_self_nonneg b)]
  exact hcs

/-! ## Chunk B: arc system facts -/

theorem arc_len_pos {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j : Fin n) : 0 < len j := hArc.1 j

theorem arc_per {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j : Fin n) : γ j (len j) = γ j 0 := hArc.2.2.1 j

theorem arc_inZ {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j : Fin n) (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ len j) :
    γ j t ∈ Z := hArc.2.2.2.1 j t ht ht2

theorem arc_cover {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) {z : Fin 3 → ℝ} (hz : z ∈ Z) :
    ∃ j t, 0 ≤ t ∧ t ≤ len j ∧ γ j t = z := hArc.2.2.2.2.1 z hz

theorem arc_gd_le_cd {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j : Fin n) (s t : ℝ)
    (hs : 0 ≤ s) (hs2 : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j) :
    c2gd (γ j s) (γ j t) ≤ c2cd (len j) s t :=
  (hArc.2.2.2.2.2.1 j s t hs hs2 ht ht2).1

theorem arc_cd_le_gd {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j : Fin n) (s t : ℝ)
    (hs : 0 ≤ s) (hs2 : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hcd : c2cd (len j) s t ≤ r) :
    c2cd (len j) s t ≤ c2gd (γ j s) (γ j t) + κ * c2cd (len j) s t ^ 2 :=
  (hArc.2.2.2.2.2.1 j s t hs hs2 ht ht2).2 hcd

theorem arc_sep {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j k : Fin n) (s t : ℝ)
    (hs : 0 ≤ s) (hs2 : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len k)
    (hgd : c2gd (γ j s) (γ k t) < r) :
    j = k ∧ c2cd (len j) s t ≤ 2 * c2gd (γ j s) (γ k t) :=
  hArc.2.2.2.2.2.2 j k s t hs hs2 ht ht2 hgd

theorem cd_le_abs (L s t : ℝ) : c2cd L s t ≤ |s - t| := by
  show min |s - t| (L - |s - t|) ≤ |s - t|
  exact min_le_left _ _

/-! ## Chunk C: frame columns and side coordinates -/

theorem frame_col0 {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) :
    colm (U z) 0 = z := by
  funext i
  exact hFrame.2.1 z hz i

theorem frame_flat {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) {z w : Fin 3 → ℝ} (hz : z ∈ Z) (hw : w ∈ Z)
    (hd : c2gd z w ≤ r) : |w ⬝ᵥ colm (U z) 2| ≤ κ * c2gd z w ^ 2 := by
  have h := (hFrame.2.2 z hz w hw hd).2
  show |(∑ i, w i * U z i 2)| ≤ κ * c2gd z w ^ 2
  exact h

theorem frame_lip {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) {z w : Fin 3 → ℝ} (hz : z ∈ Z) (hw : w ∈ Z)
    (hd : c2gd z w ≤ r) (i k : Fin 3) : |U z i k - U w i k| ≤ κ * c2gd z w :=
  (hFrame.2.2 z hz w hw hd).1 i k

theorem frame_SO3 {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) :
    U z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := hFrame.1 z hz

theorem side_sq (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (f x : Fin 3 → ℝ)
    (hU : U f ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hf0 : ∀ i, U f i 0 = f i)
    (hx : x ⬝ᵥ x = 1) :
    (x ⬝ᵥ f) ^ 2 + (x ⬝ᵥ colm (U f) 1) ^ 2 + (x ⬝ᵥ colm (U f) 2) ^ 2 = 1 := by
  have h := coord_sum_sq (U f) hU x
  rw [hx] at h
  have e0 : colm (U f) 0 = f := by
    funext i
    exact hf0 i
  rw [e0] at h
  exact h

theorem side_sub_le (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (f x y : Fin 3 → ℝ) :
    |(x ⬝ᵥ colm (U f) 1) - (y ⬝ᵥ colm (U f) 1)| ≤
      Real.sqrt ((x - y) ⬝ᵥ (x - y)) * Real.sqrt (colm (U f) 1 ⬝ᵥ colm (U f) 1) := by
  have h : (x - y) ⬝ᵥ colm (U f) 1 = (x ⬝ᵥ colm (U f) 1) - (y ⬝ᵥ colm (U f) 1) := by
    rw [sub_dotProduct]
  rw [← h]
  exact dot_le_norm (x - y) (colm (U f) 1)

theorem side_sub_le_one {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) {f : Fin 3 → ℝ} (hf : f ∈ Z) (x y : Fin 3 → ℝ) :
    |(x ⬝ᵥ colm (U f) 1) - (y ⬝ᵥ colm (U f) 1)| ≤ Real.sqrt ((x - y) ⬝ᵥ (x - y)) := by
  have h := side_sub_le U f x y
  have hn : colm (U f) 1 ⬝ᵥ colm (U f) 1 = 1 := by
    rw [cols_dot (U f) (frame_SO3 hFrame hf) 1 1]
    simp
  rw [hn, Real.sqrt_one, mul_one] at h
  exact h

/-! ## Chunk D: basis expansion and pair transversality -/

theorem unit_mem {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) {x : Fin 3 → ℝ} (hx : x ∈ Z) : x ⬝ᵥ x = 1 :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_shift.ct_frame_unit
    hFrame hx

theorem col_perp (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (i j : Fin 3) (hij : i ≠ j) : colm V i ⬝ᵥ colm V j = 0 := by
  rw [cols_dot V hV i j]
  simp [hij]

theorem col_norm (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (i : Fin 3) : colm V i ⬝ᵥ colm V i = 1 := by
  rw [cols_dot V hV i i]
  simp

theorem basis_exp (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    x = (x ⬝ᵥ colm V 0) • colm V 0 + (x ⬝ᵥ colm V 1) • colm V 1 + (x ⬝ᵥ colm V 2) • colm V 2 := by
  have h : V *ᵥ (V.transpose *ᵥ x) = x :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lr_hyp.mul_T V
      (so3_transR V hV) x
  have key : V *ᵥ (V.transpose *ᵥ x) = V *ᵥ (fun k => x ⬝ᵥ colm V k) := by
    congr 1
    funext k
    exact coord_dot V x k
  have base : V *ᵥ (fun k : Fin 3 => x ⬝ᵥ colm V k) =
      (x ⬝ᵥ colm V 0) • colm V 0 + (x ⬝ᵥ colm V 1) • colm V 1 + (x ⬝ᵥ colm V 2) • colm V 2 := by
    funext i
    show (∑ j, V i j * (x ⬝ᵥ colm V j)) = _
    rw [Fin.sum_univ_three]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, colm_apply]
    ring
  calc x = V *ᵥ (V.transpose *ᵥ x) := h.symm
    _ = V *ᵥ (fun k => x ⬝ᵥ colm V k) := key
    _ = _ := base

theorem gd_symm (x y : Fin 3 → ℝ) : c2gd x y = c2gd y x := by
  show Real.arccos (x ⬝ᵥ y) = Real.arccos (y ⬝ᵥ x)
  rw [dotProduct_comm]

theorem gd_nonneg (x y : Fin 3 → ℝ) : 0 ≤ c2gd x y := Real.arccos_nonneg _

theorem pair_identity {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) {f f' : Fin 3 → ℝ} (hf : f ∈ Z) (hf' : f' ∈ Z) :
    (f ⬝ᵥ f') * (f' ⬝ᵥ colm (U f) 1) + (f ⬝ᵥ colm (U f') 1) * (colm (U f') 1 ⬝ᵥ colm (U f) 1)
      + (f ⬝ᵥ colm (U f') 2) * (colm (U f') 2 ⬝ᵥ colm (U f) 1) = 0 := by
  have hexp := basis_exp (U f') (frame_SO3 hFrame hf') f
  have hperp : f ⬝ᵥ colm (U f) 1 = 0 := by
    have h : colm (U f) 0 ⬝ᵥ colm (U f) 1 = 0 :=
      col_perp (U f) (frame_SO3 hFrame hf) 0 1 (by decide)
    rw [frame_col0 hFrame hf] at h
    exact h
  have h := congrArg (fun v : Fin 3 → ℝ => v ⬝ᵥ colm (U f) 1) hexp
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
  have e0 : colm (U f') 0 = f' := frame_col0 hFrame hf'
  rw [e0, hperp] at h
  linarith

theorem col_lip_sq {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ) {f f' : Fin 3 → ℝ}
    (hf : f ∈ Z) (hf' : f' ∈ Z) (hdr : c2gd f f' ≤ r) (k : Fin 3) :
    (∑ i, (colm (U f') k i - colm (U f) k i) ^ 2) ≤ 3 * (κ * c2gd f f') ^ 2 := by
  have hd' : c2gd f' f ≤ r := by rwa [gd_symm]
  have hb : ∀ i : Fin 3, |U f' i k - U f i k| ≤ κ * c2gd f f' := by
    intro i
    have h := frame_lip hFrame hf' hf hd' i k
    rwa [gd_symm] at h
  have hsq : ∀ i : Fin 3, (colm (U f') k i - colm (U f) k i) ^ 2 ≤ (κ * c2gd f f') ^ 2 := by
    intro i
    have habs : |κ * c2gd f f'| = κ * c2gd f f' :=
      abs_of_nonneg (mul_nonneg hκ (gd_nonneg _ _))
    refine sq_le_sq.mpr ?_
    rw [habs, colm_apply, colm_apply]
    exact hb i
  have hsum : (∑ i : Fin 3, (colm (U f') k i - colm (U f) k i) ^ 2) ≤
      ∑ i : Fin 3, (κ * c2gd f f') ^ 2 := Finset.sum_le_sum (fun i _ => hsq i)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

theorem dot_sq_le (a b : Fin 3 → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  show (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i * a i) * (∑ i, b i * b i)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => a i) (fun i => b i)
  simpa [pow_two] using h

theorem sin_le_id (d : ℝ) (hd : 0 ≤ d) : Real.sin d ≤ d := Real.sin_le hd

theorem cos_ge_half (d : ℝ) (h1 : 0 ≤ d) (h2 : d ≤ Real.pi / 6) : 1 / 2 ≤ Real.cos d := by
  have hc : 1 - d ^ 2 / 2 ≤ Real.cos d := Real.one_sub_sq_div_two_le_cos
  have h4 : Real.pi ≤ 4 := Real.pi_le_four
  have hp : 0 < Real.pi := Real.pi_pos
  have hd : d ≤ 2 / 3 := by linarith [h2]
  have hdp : d * (d - 2 / 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem sin_half_le (d : ℝ) (h1 : 0 ≤ d) (h2 : d ≤ Real.pi / 6) : d / 2 ≤ Real.sin d := by
  have hp : 0 < Real.pi := Real.pi_pos
  have h4 : Real.pi ≤ 4 := Real.pi_le_four
  have hm := Real.mul_le_sin h1 (by linarith)
  have h2' : 2 * d ≤ Real.pi * Real.sin d := by
    have h3 : Real.pi * (2 / Real.pi * d) = 2 * d := by field_simp [Real.pi_ne_zero]
    have h4' : Real.pi * (2 / Real.pi * d) ≤ Real.pi * Real.sin d :=
      mul_le_mul_of_nonneg_left hm hp.le
    linarith
  nlinarith

theorem pair_cos_sq_le (d : ℝ) (h1 : 0 ≤ d) : Real.sin d ^ 2 ≤ d ^ 2 := by
  by_cases hd : d ≤ Real.pi
  · have h : Real.sin d ≤ d := Real.sin_le h1
    have hsn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi h1 hd
    have h2 : Real.sin d * Real.sin d ≤ d * d := mul_le_mul h h hsn h1
    rw [pow_two, pow_two]
    exact h2
  · have hd' : Real.pi < d := lt_of_not_ge hd
    have hsn : Real.sin d ^ 2 ≤ 1 := by
      have h := Real.abs_sin_le_one d
      have h2 : |Real.sin d| * |Real.sin d| ≤ (1:ℝ) * 1 :=
        mul_le_mul h h (abs_nonneg _) (by norm_num)
      nlinarith [sq_abs (Real.sin d)]
    nlinarith [Real.pi_gt_three, hd']

theorem pair_c_sq {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ) {f f' : Fin 3 → ℝ} (hf : f ∈ Z)
    (hf' : f' ∈ Z) {d : ℝ} (hde : d = c2gd f f') (hdpos : 0 < d) (hd6 : d ≤ Real.pi / 6)
    (hdr : c2gd f f' ≤ r) (hk : (1 + κ) * d ≤ 1 / 10) :
    d ^ 2 / 4 - κ ^ 2 * d ^ 4 ≤ (f' ⬝ᵥ colm (U f) 1) ^ 2 ∧ (f' ⬝ᵥ colm (U f) 1) ^ 2 ≤ d ^ 2 := by
  subst hde
  have hfU : f ⬝ᵥ f = 1 := unit_mem hFrame hf
  have hf'U : f' ⬝ᵥ f' = 1 := unit_mem hFrame hf'
  have hside : (f' ⬝ᵥ f) ^ 2 + (f' ⬝ᵥ colm (U f) 1) ^ 2 + (f' ⬝ᵥ colm (U f) 2) ^ 2 = 1 :=
    side_sq U f f' (frame_SO3 hFrame hf) (hFrame.2.1 f hf) hf'U
  have hf'f : f' ⬝ᵥ f = Real.cos (c2gd f f') := by
    rw [dotProduct_comm]
    exact (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.cos_gd
      f f' hfU hf'U).symm
  have hf'f2 : (f' ⬝ᵥ f) ^ 2 = Real.cos (c2gd f f') ^ 2 := by rw [hf'f]
  have hflat : |f' ⬝ᵥ colm (U f) 2| ≤ κ * c2gd f f' ^ 2 := frame_flat hFrame hf hf' hdr
  have hsin : (c2gd f f' / 2) ^ 2 ≤ Real.sin (c2gd f f') ^ 2 := by
    have h := sin_half_le (c2gd f f') (gd_nonneg _ _) hd6
    have hsn : 0 ≤ Real.sin (c2gd f f') := by linarith
    have h2 : (c2gd f f' / 2) * (c2gd f f' / 2) ≤ Real.sin (c2gd f f') * Real.sin (c2gd f f') :=
      mul_le_mul h h (by linarith) hsn
    rw [pow_two, pow_two]
    exact h2
  have hsin2 : Real.sin (c2gd f f') ^ 2 = 1 - Real.cos (c2gd f f') ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (c2gd f f')]
  have hflat2 : (f' ⬝ᵥ colm (U f) 2) ^ 2 ≤ κ ^ 2 * c2gd f f' ^ 4 := by
    have h : (f' ⬝ᵥ colm (U f) 2) ^ 2 ≤ (κ * c2gd f f' ^ 2) ^ 2 := by
      refine sq_le_sq.mpr ?_
      have habs : |κ * c2gd f f' ^ 2| = κ * c2gd f f' ^ 2 :=
        abs_of_nonneg (mul_nonneg hκ (sq_nonneg _))
      rw [habs]
      exact hflat
    have heq : (κ * c2gd f f' ^ 2) ^ 2 = κ ^ 2 * c2gd f f' ^ 4 := by ring
    rw [heq] at h
    exact h
  have hkd : κ ^ 2 * c2gd f f' ^ 4 ≤ c2gd f f' ^ 2 / 100 := by
    have hk0 : 0 ≤ κ * c2gd f f' := mul_nonneg hκ (gd_nonneg _ _)
    have hk1 : κ * c2gd f f' ≤ 1 / 10 := by nlinarith [hk]
    have h1 : (κ * c2gd f f') ^ 2 ≤ 1 / 100 := by
      have h2 : κ * c2gd f f' * (κ * c2gd f f') ≤ (1 / 10 : ℝ) * (1 / 10) :=
        mul_le_mul hk1 hk1 hk0 (by norm_num)
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (c2gd f f'))
    nlinarith
  have hsin3 : c2gd f f' ^ 2 ≤ 4 * Real.sin (c2gd f f') ^ 2 := by
    have h := sin_half_le (c2gd f f') (gd_nonneg _ _) hd6
    have hsn : 0 ≤ Real.sin (c2gd f f') := by linarith
    have h2 : (c2gd f f' / 2) * (c2gd f f' / 2) ≤ Real.sin (c2gd f f') * Real.sin (c2gd f f') :=
      mul_le_mul h h (by linarith) hsn
    nlinarith
  constructor
  · nlinarith [hsin3, hsin2, hflat2, hkd, hside, hf'f2]
  · have hsq : Real.sin (c2gd f f') ^ 2 ≤ c2gd f f' ^ 2 := pair_cos_sq_le _ (gd_nonneg _ _)
    nlinarith [hside, hsin2, hsq, hf'f2, sq_nonneg (f' ⬝ᵥ colm (U f) 2)]

theorem pair_e_bounds {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ) {f f' : Fin 3 → ℝ} (hf : f ∈ Z)
    (hf' : f' ∈ Z) (hdr : c2gd f f' ≤ r) :
    |f ⬝ᵥ colm (U f') 2| ≤ κ * c2gd f f' ^ 2 ∧
      |colm (U f') 2 ⬝ᵥ colm (U f) 1| ≤ 2 * κ * c2gd f f' := by
  have h1 : |f ⬝ᵥ colm (U f') 2| ≤ κ * c2gd f' f ^ 2 :=
    frame_flat hFrame hf' hf (by rwa [gd_symm])
  have h1' : |f ⬝ᵥ colm (U f') 2| ≤ κ * c2gd f f' ^ 2 := by rwa [gd_symm] at h1
  have hq : colm (U f) 2 ⬝ᵥ colm (U f) 1 = 0 :=
    col_perp (U f) (frame_SO3 hFrame hf) 2 1 (by decide)
  have hpn : colm (U f) 1 ⬝ᵥ colm (U f) 1 = 1 := col_norm (U f) (frame_SO3 hFrame hf) 1
  have hexp : colm (U f') 2 ⬝ᵥ colm (U f) 1 = (colm (U f') 2 - colm (U f) 2) ⬝ᵥ colm (U f) 1 := by
    rw [sub_dotProduct, hq]
    ring
  have he2 : |colm (U f') 2 ⬝ᵥ colm (U f) 1| ≤ 2 * κ * c2gd f f' := by
    rw [hexp]
    have hcs2 : ((colm (U f') 2 - colm (U f) 2) ⬝ᵥ colm (U f) 1) ^ 2 ≤
        ((colm (U f') 2 - colm (U f) 2) ⬝ᵥ (colm (U f') 2 - colm (U f) 2)) := by
      have h := dot_sq_le (colm (U f') 2 - colm (U f) 2) (colm (U f) 1)
      rwa [hpn, mul_one] at h
    have hss2 : ((colm (U f') 2 - colm (U f) 2) ⬝ᵥ (colm (U f') 2 - colm (U f) 2))
        ≤ 3 * (κ * c2gd f f') ^ 2 := by
      rw [dot_self_sq_sum]
      exact col_lip_sq hFrame hκ hf hf' hdr 2
    have heq : (2 * κ * c2gd f f') ^ 2 = 4 * (κ * c2gd f f') ^ 2 := by ring
    have h4 : ((colm (U f') 2 - colm (U f) 2) ⬝ᵥ colm (U f) 1) ^ 2 ≤ (2 * κ * c2gd f f') ^ 2 := by
      nlinarith [hcs2, hss2, heq, sq_nonneg (κ * c2gd f f')]
    refine abs_le_of_sq_le_sq h4 ?_
    exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hκ) (gd_nonneg _ _)
  exact ⟨h1', he2⟩

theorem pair_A_pos {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ) {f f' : Fin 3 → ℝ} (hf : f ∈ Z)
    (hf' : f' ∈ Z) (hdr : c2gd f f' ≤ r) {d : ℝ} (hde : d = c2gd f f') (hdpos : 0 < d)
    (hk : (1 + κ) * d ≤ 1 / 10) : 0 < colm (U f') 1 ⬝ᵥ colm (U f) 1 := by
  subst hde
  have hdist : ((colm (U f') 1 - colm (U f) 1) ⬝ᵥ (colm (U f') 1 - colm (U f) 1)) =
      colm (U f') 1 ⬝ᵥ colm (U f') 1 - 2 * (colm (U f') 1 ⬝ᵥ colm (U f) 1)
        + colm (U f) 1 ⬝ᵥ colm (U f) 1 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hc : colm (U f) 1 ⬝ᵥ colm (U f') 1 = colm (U f') 1 ⬝ᵥ colm (U f) 1 :=
      dotProduct_comm _ _
    rw [hc]
    ring
  have hn1 : colm (U f') 1 ⬝ᵥ colm (U f') 1 = 1 := col_norm (U f') (frame_SO3 hFrame hf') 1
  have hn2 : colm (U f) 1 ⬝ᵥ colm (U f) 1 = 1 := col_norm (U f) (frame_SO3 hFrame hf) 1
  have hsum : (colm (U f') 1 - colm (U f) 1) ⬝ᵥ (colm (U f') 1 - colm (U f) 1)
      = ∑ i, (colm (U f') 1 i - colm (U f) 1 i) ^ 2 := dot_self_sq_sum _
  have hlip := col_lip_sq hFrame hκ hf hf' hdr 1
  have hkd : (κ * c2gd f f') ^ 2 ≤ 1 / 100 := by
    have hk0 : 0 ≤ κ * c2gd f f' := mul_nonneg hκ (gd_nonneg _ _)
    have hk1 : κ * c2gd f f' ≤ 1 / 10 := by nlinarith [hk]
    have h2 : κ * c2gd f f' * (κ * c2gd f f') ≤ (1 / 10 : ℝ) * (1 / 10) :=
      mul_le_mul hk1 hk1 hk0 (by norm_num)
    nlinarith
  nlinarith [hdist, hn1, hn2, hsum, hlip, hkd]

theorem pair_transv {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ) {f f' : Fin 3 → ℝ} (hf : f ∈ Z)
    (hf' : f' ∈ Z) {d : ℝ} (hde : d = c2gd f f') (hdpos : 0 < d) (hd6 : d ≤ Real.pi / 6)
    (hdr : c2gd f f' ≤ r) (hk : (1 + κ) * d ≤ 1 / 10) :
    (f' ⬝ᵥ colm (U f) 1) * (f ⬝ᵥ colm (U f') 1) < 0 := by
  subst hde
  have hcb := pair_c_sq hFrame hκ hf hf' (rfl) hdpos hd6 hdr hk
  have heb := pair_e_bounds hFrame hκ hf hf' hdr
  have hA : 0 < colm (U f') 1 ⬝ᵥ colm (U f) 1 :=
    pair_A_pos hFrame hκ hf hf' hdr (rfl) hdpos hk
  have hkey : Real.cos (c2gd f f') * (f' ⬝ᵥ colm (U f) 1)
      + (f ⬝ᵥ colm (U f') 1) * (colm (U f') 1 ⬝ᵥ colm (U f) 1)
      + (f ⬝ᵥ colm (U f') 2) * (colm (U f') 2 ⬝ᵥ colm (U f) 1) = 0 := by
    have h := pair_identity hFrame hf hf'
    have hcos : f ⬝ᵥ f' = Real.cos (c2gd f f') :=
      (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.cos_gd
        f f' (unit_mem hFrame hf) (unit_mem hFrame hf')).symm
    rw [hcos] at h
    exact h
  have hPabs : |(f ⬝ᵥ colm (U f') 2) * (colm (U f') 2 ⬝ᵥ colm (U f) 1)
      * (f' ⬝ᵥ colm (U f) 1)| ≤ 2 * κ ^ 2 * c2gd f f' ^ 4 := by
    rw [abs_mul, abs_mul]
    have t1 : |f ⬝ᵥ colm (U f') 2| * |colm (U f') 2 ⬝ᵥ colm (U f) 1| ≤
        (κ * c2gd f f' ^ 2) * (2 * κ * c2gd f f') :=
      mul_le_mul heb.1 heb.2 (abs_nonneg _) (by positivity)
    have t2 : |f ⬝ᵥ colm (U f') 2| * |colm (U f') 2 ⬝ᵥ colm (U f) 1| * |f' ⬝ᵥ colm (U f) 1| ≤
        (κ * c2gd f f' ^ 2) * (2 * κ * c2gd f f') * c2gd f f' :=
      mul_le_mul t1 (abs_le_of_sq_le_sq hcb.2 (gd_nonneg _ _)) (abs_nonneg _) (by positivity)
    have heq : (κ * c2gd f f' ^ 2) * (2 * κ * c2gd f f') * c2gd f f' = 2 * κ ^ 2 * c2gd f f' ^ 4 := by
      ring
    nlinarith [t2, heq]
  have hPlow : -(2 * κ ^ 2 * c2gd f f' ^ 4) ≤
      (f ⬝ᵥ colm (U f') 2) * (colm (U f') 2 ⬝ᵥ colm (U f) 1) * (f' ⬝ᵥ colm (U f) 1) :=
    neg_le_of_abs_le hPabs
  have hcos_half : 1 / 2 ≤ Real.cos (c2gd f f') :=
    cos_ge_half _ (gd_nonneg _ _) hd6
  have hcc : 1 / 2 * (f' ⬝ᵥ colm (U f) 1) ^ 2 ≤ Real.cos (c2gd f f') * (f' ⬝ᵥ colm (U f) 1) ^ 2 := by
    have h1 : (0:ℝ) ≤ Real.cos (c2gd f f') - 1 / 2 := sub_nonneg.mpr hcos_half
    have h2 : 0 ≤ (f' ⬝ᵥ colm (U f) 1) ^ 2 := sq_nonneg _
    have h3 := mul_nonneg h1 h2
    nlinarith
  have hmid : 0 < Real.cos (c2gd f f') * (f' ⬝ᵥ colm (U f) 1) ^ 2
      + (f ⬝ᵥ colm (U f') 2) * (colm (U f') 2 ⬝ᵥ colm (U f) 1) * (f' ⬝ᵥ colm (U f) 1) := by
    have hk0 : 0 ≤ κ * c2gd f f' := mul_nonneg hκ (gd_nonneg _ _)
    have hk1 : κ * c2gd f f' ≤ 1 / 10 := by nlinarith [hk]
    have hkd : κ ^ 2 * c2gd f f' ^ 4 ≤ c2gd f f' ^ 2 / 100 := by
      have h2 : (κ * c2gd f f') ^ 2 ≤ 1 / 100 := by
        have h3 : κ * c2gd f f' * (κ * c2gd f f') ≤ (1 / 10 : ℝ) * (1 / 10) :=
          mul_le_mul hk1 hk1 hk0 (by norm_num)
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (c2gd f f'))
      nlinarith
    nlinarith [hcc, hPlow, hcb.1, hkd, sq_nonneg (c2gd f f'), gd_nonneg f f']
  have hmul := congrArg (fun t : ℝ => t * (f' ⬝ᵥ colm (U f) 1)) hkey
  simp only [add_mul] at hmul
  by_contra hnn
  have hX : 0 ≤ (f' ⬝ᵥ colm (U f) 1) * (f ⬝ᵥ colm (U f') 1) := le_of_not_gt hnn
  nlinarith [hA, hmid, hmul, mul_nonneg (le_of_lt hA) hX]

/-! ## Chunk E: sides along a loop -/


theorem gd_le_cd {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j : Fin n) (s t : ℝ)
    (hs : 0 ≤ s) (hs2 : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j) :
    c2gd (γ j s) (γ j t) ≤ c2cd (len j) s t :=
  arc_gd_le_cd hArc j s t hs hs2 ht ht2

theorem cd_ge_gd_sub {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j : Fin n) (s t : ℝ)
    (hs : 0 ≤ s) (hs2 : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hcd : c2cd (len j) s t ≤ r) :
    c2cd (len j) s t - κ * c2cd (len j) s t ^ 2 ≤ c2gd (γ j s) (γ j t) := by
  have h := arc_cd_le_gd hArc j s t hs hs2 ht ht2 hcd
  linarith

theorem side_lower {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ) {f f' : Fin 3 → ℝ} (hf : f ∈ Z)
    (hf' : f' ∈ Z) (hdr : c2gd f f' ≤ r) {d : ℝ} (hde : d = c2gd f f') (hdpos : 0 < d)
    (hd6 : d ≤ Real.pi / 6) (hk : (1 + κ) * d ≤ 1 / 10) :
    d / 3 ≤ |f' ⬝ᵥ colm (U f) 1| := by
  subst hde
  have hcb := pair_c_sq hFrame hκ hf hf' (rfl) hdpos hd6 hdr hk
  have hkey : c2gd f f' ^ 2 / 9 ≤ (f' ⬝ᵥ colm (U f) 1) ^ 2 := by
    have hk0 : 0 ≤ κ * c2gd f f' := mul_nonneg hκ (gd_nonneg _ _)
    have hk1 : κ * c2gd f f' ≤ 1 / 10 := by nlinarith [hk]
    have h2 : (κ * c2gd f f') ^ 2 ≤ 1 / 100 := by
      have h3 : κ * c2gd f f' * (κ * c2gd f f') ≤ (1 / 10 : ℝ) * (1 / 10) :=
        mul_le_mul hk1 hk1 hk0 (by norm_num)
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (c2gd f f'))
    nlinarith [hcb.1]
  have h3 : |c2gd f f' / 3| ≤ |f' ⬝ᵥ colm (U f) 1| := by
    refine (sq_le_sq (a := c2gd f f' / 3) (b := f' ⬝ᵥ colm (U f) 1)).1 ?_
    have h5 : (c2gd f f' / 3) ^ 2 = c2gd f f' ^ 2 / 9 := by ring
    rw [h5]
    exact hkey
  have h6 : 0 ≤ c2gd f f' / 3 := by positivity
  rwa [abs_of_nonneg h6] at h3


theorem arc_unit {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len)
    (hFrame : c2FrameOK Z U κ r) (j : Fin n) (v : ℝ)
    (hv : 0 ≤ v) (hv2 : v ≤ len j) : γ j v ⬝ᵥ γ j v = 1 :=
  unit_mem hFrame (arc_inZ hArc j v hv hv2)

theorem cd_nonneg (L s t : ℝ) (h : |s - t| ≤ L) : 0 ≤ c2cd L s t := by
  show 0 ≤ min |s - t| (L - |s - t|)
  exact le_min (abs_nonneg _) (by linarith)

theorem gam_lipschitz {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len)
    (hFrame : c2FrameOK Z U κ r) (j : Fin n) (v v' : ℝ)
    (hv : 0 ≤ v) (hv2 : v ≤ len j) (hv' : 0 ≤ v') (hv'2 : v' ≤ len j) (i : Fin 3) :
    |γ j v i - γ j v' i| ≤ |v - v'| := by
  have hu : γ j v ⬝ᵥ γ j v = 1 := arc_unit hArc hFrame j v hv hv2
  have hu' : γ j v' ⬝ᵥ γ j v' = 1 := arc_unit hArc hFrame j v' hv' hv'2
  have hg : c2gd (γ j v) (γ j v') ≤ c2cd (len j) v v' := gd_le_cd hArc j v v' hv hv2 hv' hv'2
  have hchord : Real.sqrt ((γ j v - γ j v') ⬝ᵥ (γ j v - γ j v')) ≤ c2gd (γ j v) (γ j v') :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.chord_le_gd
      (γ j v) (γ j v') hu hu'
  have hcd : c2cd (len j) v v' ≤ |v - v'| := cd_le_abs _ _ _
  have hi : (γ j v i - γ j v' i) ^ 2 ≤ (γ j v - γ j v') ⬝ᵥ (γ j v - γ j v') := by
    rw [dot_self_sq_sum]
    exact Finset.single_le_sum
      (fun (k : Fin 3) (_ : k ∈ Finset.univ) => sq_nonneg (γ j v k - γ j v' k))
      (Finset.mem_univ i)
  have hab : |v - v'| ≤ len j := abs_le.mpr ⟨by linarith, by linarith⟩
  have hch : (γ j v - γ j v') ⬝ᵥ (γ j v - γ j v') ≤ |v - v'| ^ 2 := by
    have hsq1 : 0 ≤ Real.sqrt ((γ j v - γ j v') ⬝ᵥ (γ j v - γ j v')) := Real.sqrt_nonneg _
    have h1 : Real.sqrt ((γ j v - γ j v') ⬝ᵥ (γ j v - γ j v')) *
        Real.sqrt ((γ j v - γ j v') ⬝ᵥ (γ j v - γ j v')) =
        (γ j v - γ j v') ⬝ᵥ (γ j v - γ j v') :=
      Real.mul_self_sqrt (dot_self_nonneg _)
    have h2 : Real.sqrt ((γ j v - γ j v') ⬝ᵥ (γ j v - γ j v')) *
        Real.sqrt ((γ j v - γ j v') ⬝ᵥ (γ j v - γ j v')) ≤
        c2gd (γ j v) (γ j v') * c2gd (γ j v) (γ j v') :=
      mul_le_mul hchord hchord hsq1 (gd_nonneg _ _)
    have h3 : c2gd (γ j v) (γ j v') * c2gd (γ j v) (γ j v') ≤
        c2cd (len j) v v' * c2cd (len j) v v' :=
      mul_le_mul hg hg (gd_nonneg _ _) (cd_nonneg (len j) v v' hab)
    have h4 : c2cd (len j) v v' * c2cd (len j) v v' ≤ |v - v'| * |v - v'| :=
      mul_le_mul hcd hcd (cd_nonneg (len j) v v' hab) (abs_nonneg _)
    have h5 : |v - v'| * |v - v'| = |v - v'| ^ 2 := (pow_two _).symm
    nlinarith [h1, h2, h3, h4, h5]
  refine abs_le_of_sq_le_sq ?_ (abs_nonneg _)
  nlinarith [hi, hch]

theorem gam_cont_coord {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len)
    (hFrame : c2FrameOK Z U κ r) (j : Fin n) (i : Fin 3) :
    ContinuousOn (fun v : ℝ => γ j v i) (Set.Icc 0 (len j)) := by
  have hZ : ∀ x ∈ Z, x ⬝ᵥ x = 1 := fun x hx => unit_mem hFrame hx
  have h1 : ContinuousOn (fun v : ℝ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE'
        (γ j v)) (Set.Icc 0 (len j)) :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_arcs_cont
      hArc hZ j
  have h2 : Continuous (fun w : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE =>
      WithLp.ofLp w i) :=
    (continuous_apply i).comp
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_econt
  have hh : (fun v : ℝ => γ j v i)
      = (fun w : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE
          => WithLp.ofLp w i) ∘
        (fun v : ℝ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zE'
          (γ j v)) := rfl
  rw [hh]
  exact h2.comp_continuousOn h1

theorem side_cont {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len)
    (hFrame : c2FrameOK Z U κ r) (j : Fin n) (q : Fin 3 → ℝ) :
    ContinuousOn (fun v : ℝ => γ j v ⬝ᵥ q) (Set.Icc 0 (len j)) := by
  have h : (fun v : ℝ => γ j v ⬝ᵥ q)
      = fun v => γ j v 0 * q 0 + γ j v 1 * q 1 + γ j v 2 * q 2 := by
    funext v
    rw [dotProduct, Fin.sum_univ_three]
  rw [h]
  exact (((gam_cont_coord hArc hFrame j 0).mul continuousOn_const).add
      ((gam_cont_coord hArc hFrame j 1).mul continuousOn_const)).add
      ((gam_cont_coord hArc hFrame j 2).mul continuousOn_const)

theorem side_zero_at_foot {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len)
    (hFrame : c2FrameOK Z U κ r) (j : Fin n) (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ len j) :
    γ j a ⬝ᵥ colm (U (γ j a)) 1 = 0 := by
  have h : colm (U (γ j a)) 0 ⬝ᵥ colm (U (γ j a)) 1 = 0 :=
    col_perp (U (γ j a)) (frame_SO3 hFrame (arc_inZ hArc j a ha ha2)) 0 1 (by decide)
  rw [frame_col0 hFrame (arc_inZ hArc j a ha ha2)] at h
  exact h

theorem side_nonzero {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len)
    (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ) (j : Fin n) (δ : ℝ)
    (hδ : 0 < δ) (hsm : 3 * δ ≤ Real.pi / 6) (hk : (1 + κ) * (3 * δ) ≤ 1 / 10)
    (a v : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ len j) (hv : 0 ≤ v) (hv2 : v ≤ len j)
    (hcd : c2cd (len j) a v ≤ 3 * δ) (hcd0 : 0 < c2cd (len j) a v) (hr : c2cd (len j) a v ≤ r) :
    γ j v ⬝ᵥ colm (U (γ j a)) 1 ≠ 0 := by
  have hg : c2gd (γ j a) (γ j v) ≤ r := by
    refine (gd_le_cd hArc j a v ha ha2 hv hv2).trans ?_
    linarith
  have hdpos : 0 < c2gd (γ j a) (γ j v) := by
    have h1 := cd_ge_gd_sub hArc j a v ha ha2 hv hv2 hr
    by_contra hn
    push_neg at hn
    nlinarith
  have hdb : c2gd (γ j a) (γ j v) ≤ Real.pi / 6 := by
    refine (gd_le_cd hArc j a v ha ha2 hv hv2).trans ?_
    linarith
  have hkk : (1 + κ) * c2gd (γ j a) (γ j v) ≤ 1 / 10 := by
    have h1 := gd_le_cd hArc j a v ha ha2 hv hv2
    nlinarith
  have hl := side_lower hFrame hκ (arc_inZ hArc j a ha ha2) (arc_inZ hArc j v hv hv2) hg
    (rfl) hdpos hdb hkk
  intro hz
  have : c2gd (γ j a) (γ j v) / 3 ≤ 0 := by rwa [hz, abs_zero] at hl
  nlinarith [hdpos]



theorem uIcc_mem {v₁ v₂ v : ℝ} (hv : v ∈ Set.uIcc v₁ v₂) :
    min v₁ v₂ ≤ v ∧ v ≤ max v₁ v₂ := by
  rcases le_total v₁ v₂ with h | h
  · rw [Set.uIcc_of_le h] at hv
    exact ⟨le_trans (min_le_left _ _) hv.1, le_trans hv.2 (le_max_right _ _)⟩
  · rw [Set.uIcc_of_ge h] at hv
    exact ⟨le_trans (min_le_right _ _) hv.1, le_trans hv.2 (le_max_left _ _)⟩

theorem sign_stable {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hsm : 3 * δ ≤ Real.pi / 6) (hk : (1 + κ) * (3 * δ) ≤ 1 / 10)
    (a v₁ v₂ : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ len j)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₁2 : v₁ ≤ v₂) (hv₂2 : v₂ ≤ len j)
    (hout : ∀ v, v ∈ Set.Icc v₁ v₂ → 0 < c2cd (len j) a v)
    (hsmall : ∀ v, v ∈ Set.Icc v₁ v₂ → c2cd (len j) a v ≤ 3 * δ)
    (hr : ∀ v, v ∈ Set.Icc v₁ v₂ → c2cd (len j) a v ≤ r) :
    0 < (γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) * (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1) := by
  have hbd : ∀ v, v ∈ Set.Icc v₁ v₂ → 0 ≤ v ∧ v ≤ len j := by
    intro v hv
    exact ⟨by linarith [hv.1], by linarith [hv.2, hv₂2]⟩
  have hne : ∀ v, v ∈ Set.Icc v₁ v₂ → (γ j v ⬝ᵥ colm (U (γ j a)) 1) ≠ 0 := by
    intro v hv
    refine side_nonzero hArc hFrame hκ j δ hδ hsm hk a v ha ha2
      (hbd v hv).1 (hbd v hv).2 (hsmall v hv) ?_ (hr v hv)
    have hab : |a - v| ≤ len j := abs_le.mpr ⟨by linarith [hbd v hv, ha, ha2],
      by linarith [hbd v hv, ha, ha2]⟩
    exact hout v hv
  by_contra h
  have hle : (γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) * (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1) ≤ 0 :=
    le_of_not_gt h
  have h1 : (γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) ≠ 0 := hne v₁ ⟨le_refl _, hv₁2⟩
  have h2 : (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1) ≠ 0 := hne v₂ ⟨hv₁2, le_refl _⟩
  have h3 : ((γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) < 0 ∧ 0 < (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1)) ∨
      ((γ j v₂ ⬝ᵥ colm (U (γ j a)) 1) < 0 ∧ 0 < (γ j v₁ ⬝ᵥ colm (U (γ j a)) 1)) := by
    by_cases hp : 0 < γ j v₁ ⬝ᵥ colm (U (γ j a)) 1
    · have hneg : γ j v₂ ⬝ᵥ colm (U (γ j a)) 1 < 0 := by
        by_contra hnn
        have h5 : 0 ≤ γ j v₂ ⬝ᵥ colm (U (γ j a)) 1 := le_of_not_gt hnn
        have h6 : 0 < γ j v₂ ⬝ᵥ colm (U (γ j a)) 1 :=
          lt_of_le_of_ne h5 (fun heq => h2 heq.symm)
        nlinarith [mul_pos hp h6]
      exact Or.inr ⟨hneg, hp⟩
    · have hp' : γ j v₁ ⬝ᵥ colm (U (γ j a)) 1 < 0 :=
        lt_of_not_ge (fun hh => hp (lt_of_le_of_ne hh (fun heq => h1 heq.symm)))
      have hneg : 0 < γ j v₂ ⬝ᵥ colm (U (γ j a)) 1 := by
        by_contra hnn
        have h5 : γ j v₂ ⬝ᵥ colm (U (γ j a)) 1 ≤ 0 := le_of_not_gt hnn
        have h6 : γ j v₂ ⬝ᵥ colm (U (γ j a)) 1 < 0 := lt_of_le_of_ne h5 h2
        nlinarith [mul_pos_of_neg_of_neg hp' h6]
      exact Or.inl ⟨hp', hneg⟩
  have hcont : ContinuousOn (fun v => γ j v ⬝ᵥ colm (U (γ j a)) 1) (Set.uIcc v₁ v₂) := by
    have hsub : Set.uIcc v₁ v₂ ⊆ Set.Icc 0 (len j) := by
      intro v hv
      have hm := uIcc_mem hv
      exact ⟨le_trans (le_min hv₁ hv₂) hm.1,
        le_trans hm.2 (max_le (le_trans hv₁2 hv₂2) hv₂2)⟩
    exact (side_cont hArc hFrame j (colm (U (γ j a)) 1)).mono hsub
  have hivt := intermediate_value_uIcc hcont
  have hz : (0:ℝ) ∈ Set.uIcc (γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1) := by
    rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
    · exact Set.mem_uIcc.2 (Or.inl ⟨le_of_lt h3a, le_of_lt h3b⟩)
    · exact Set.mem_uIcc.2 (Or.inr ⟨le_of_lt h3a, le_of_lt h3b⟩)
  obtain ⟨v, hv, hfv⟩ := hivt hz
  have him : v ∈ Set.Icc v₁ v₂ := by
    rw [Set.uIcc_of_le hv₁2] at hv
    exact hv
  exact hne v him hfv

theorem pin_sign {δ : ℝ} (p : Fin 3 → ℝ) (hp : p ⬝ᵥ p = 1) (x w : Fin 3 → ℝ)
    (hx : x ⬝ᵥ x = 1) (hw : w ⬝ᵥ w = 1)
    (hgd : c2gd x w < δ / 16) (hbig : δ / 16 < |w ⬝ᵥ p|) :
    (0 ≤ x ⬝ᵥ p ↔ 0 ≤ w ⬝ᵥ p) ∧ (x ⬝ᵥ p ≤ 0 ↔ w ⬝ᵥ p ≤ 0) := by
  have h1 : |x ⬝ᵥ p - w ⬝ᵥ p| ≤ Real.sqrt ((x - w) ⬝ᵥ (x - w)) := by
    have h := dot_le_norm (x - w) p
    have he : (x - w) ⬝ᵥ p = x ⬝ᵥ p - w ⬝ᵥ p := by rw [sub_dotProduct]
    rw [he, hp, Real.sqrt_one, mul_one] at h
    exact h
  have h2 : Real.sqrt ((x - w) ⬝ᵥ (x - w)) ≤ c2gd x w :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.chord_le_gd x w hx hw
  have h3 : |x ⬝ᵥ p - w ⬝ᵥ p| < δ / 16 := by linarith
  constructor
  · constructor <;> intro hh
    · by_contra hnn
      have h5 : w ⬝ᵥ p < 0 := lt_of_not_ge hnn
      rw [abs_of_pos (by linarith : (0:ℝ) < x ⬝ᵥ p - w ⬝ᵥ p)] at h3
      rw [abs_of_neg h5] at hbig
      linarith
    · by_contra hnn
      have h5 : x ⬝ᵥ p < 0 := lt_of_not_ge hnn
      rw [abs_of_neg (by linarith : x ⬝ᵥ p - w ⬝ᵥ p < 0)] at h3
      rw [abs_of_nonneg hh] at hbig
      linarith
  · constructor <;> intro hh
    · by_contra hnn
      have h5 : 0 < w ⬝ᵥ p := lt_of_not_ge hnn
      rw [abs_of_neg (by linarith : x ⬝ᵥ p - w ⬝ᵥ p < 0)] at h3
      rw [abs_of_pos h5] at hbig
      linarith
    · by_contra hnn
      have h5 : 0 < x ⬝ᵥ p := lt_of_not_ge hnn
      rw [abs_of_pos (by linarith : (0:ℝ) < x ⬝ᵥ p - w ⬝ᵥ p)] at h3
      rw [abs_of_nonpos hh] at hbig
      linarith

theorem cd_symm (L s t : ℝ) : c2cd L s t = c2cd L t s := by
  show min |s - t| (L - |s - t|) = min |t - s| (L - |t - s|)
  rw [abs_sub_comm]

theorem cd_eq_sub (L x y : ℝ) (h : 0 ≤ x) (h2 : x ≤ y) (h3 : 2 * (y - x) ≤ L) :
    c2cd L x y = y - x := by
  have h5 : |x - y| = y - x := by
    rw [abs_of_nonpos (show x - y ≤ 0 by linarith)]
    ring
  show min |x - y| (L - |x - y|) = y - x
  rw [h5]
  exact min_eq_left (show y - x ≤ L - (y - x) by linarith)

theorem opp_pair {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ)
    (hsm : 12 * δ ≤ Real.pi / 6) (hk : (1 + κ) * (12 * δ) ≤ 1 / 10)
    (u₁ u₂ t : ℝ) (hu₁ : 0 ≤ u₁) (hut : u₁ < t) (htu : t < u₂) (hu₂2 : u₂ ≤ len j)
    (hgap : c2cd (len j) u₁ u₂ = u₂ - u₁) (hgap2 : u₂ - u₁ ≤ 4 * δ) (hgapr : u₂ - u₁ ≤ r)
    (hL : 2 * (u₂ - u₁) ≤ len j) :
    (γ j t ⬝ᵥ colm (U (γ j u₁)) 1) * (γ j t ⬝ᵥ colm (U (γ j u₂)) 1) < 0 := by
  have hbd : 0 ≤ t ∧ t ≤ len j := ⟨by linarith [hu₁, hut], by linarith [htu, hu₂2]⟩
  have hu₁2 : u₁ ≤ len j := by linarith
  have hsub : ∀ v, u₁ ≤ v → v ≤ u₂ → c2cd (len j) u₁ v = v - u₁ := by
    intro v hv1 hv2
    exact cd_eq_sub (len j) u₁ v hu₁ hv1 (by linarith [hL])
  have hsub2 : ∀ v, u₁ ≤ v → v ≤ u₂ → c2cd (len j) v u₂ = u₂ - v := by
    intro v hv1 hv2
    exact cd_eq_sub (len j) v u₂ (by linarith) hv2 (by linarith [hL])
  have hg1 : 0 < c2gd (γ j u₁) (γ j u₂) := by
    have h1 := cd_ge_gd_sub hArc j u₁ u₂ hu₁ hu₁2 (by linarith [hut, htu]) hu₂2 (by rwa [hgap])
    by_contra hn
    have h2 : c2gd (γ j u₁) (γ j u₂) ≤ 0 := le_of_not_gt hn
    have hkd : κ * δ ≤ 1 / 120 := by nlinarith [hκ, hk, hδ]
    have hmul := mul_le_mul_of_nonneg_left hgap2 hκ
    have h3 : κ * (u₂ - u₁) * (u₂ - u₁) ≤ (u₂ - u₁) / 30 := by nlinarith [hkd, hmul]
    nlinarith [hgap2, h3, h1]
  have hgd12 : c2gd (γ j u₁) (γ j u₂) ≤ u₂ - u₁ := by
    rw [← hgap]
    exact gd_le_cd hArc j u₁ u₂ hu₁ hu₁2 (by linarith [hut, htu]) hu₂2
  have hg2 : c2gd (γ j u₁) (γ j u₂) ≤ Real.pi / 6 := by linarith
  have hg3 : (1 + κ) * c2gd (γ j u₁) (γ j u₂) ≤ 1 / 10 := by nlinarith
  have hT : ((γ j u₂) ⬝ᵥ colm (U (γ j u₁)) 1) * ((γ j u₁) ⬝ᵥ colm (U (γ j u₂)) 1) < 0 :=
    pair_transv hFrame hκ (arc_inZ hArc j u₁ hu₁ hu₁2)
      (arc_inZ hArc j u₂ (by linarith [hut, htu]) hu₂2) (rfl) hg1 hg2 (by linarith [hgd12, hgapr]) hg3
  have hsm3 : 3 * (4 * δ) ≤ Real.pi / 6 := by
    have h1 : 3 * (4 * δ) = 12 * δ := by ring
    rw [h1]
    exact hsm
  have hk3 : (1 + κ) * (3 * (4 * δ)) ≤ 1 / 10 := by
    have h1 : (1 + κ) * (3 * (4 * δ)) = (1 + κ) * (12 * δ) := by ring
    rw [h1]
    exact hk
  have hS1 : 0 < (γ j t ⬝ᵥ colm (U (γ j u₁)) 1) * (γ j u₂ ⬝ᵥ colm (U (γ j u₁)) 1) := by
    refine sign_stable hArc hFrame hκ j (4 * δ) (by positivity) hsm3 hk3
      u₁ t u₂ hu₁ hu₁2 (by linarith [hu₁, hut]) (by linarith [hut, htu])
      (le_of_lt htu) hu₂2 ?_ ?_ ?_
    · intro v hv
      rw [hsub v (by linarith [hv.1]) (by linarith [hv.2])]
      linarith [hv.1, hut]
    · intro v hv
      rw [hsub v (by linarith [hv.1]) (by linarith [hv.2])]
      linarith [hv.2, hgap2]
    · intro v hv
      rw [hsub v (by linarith [hv.1]) (by linarith [hv.2])]
      linarith [hv.2, hgap2, hgapr]
  have hS2 : 0 < (γ j u₁ ⬝ᵥ colm (U (γ j u₂)) 1) * (γ j t ⬝ᵥ colm (U (γ j u₂)) 1) := by
    refine sign_stable hArc hFrame hκ j (4 * δ) (by positivity) hsm3 hk3
      u₂ u₁ t (by linarith [hut, htu]) hu₂2 hu₁ (by linarith [hu₁, hut])
      (le_of_lt hut) (by linarith [htu, hu₂2]) ?_ ?_ ?_
    · intro v hv
      rw [cd_symm (len j) u₂ v, hsub2 v (by linarith [hv.1]) (by linarith [hv.2])]
      linarith [hv.2, htu]
    · intro v hv
      rw [cd_symm (len j) u₂ v, hsub2 v (by linarith [hv.1]) (by linarith [hv.2])]
      linarith [hv.1, hgap2]
    · intro v hv
      rw [cd_symm (len j) u₂ v, hsub2 v (by linarith [hv.1]) (by linarith [hv.2])]
      linarith [hv.1, hgap2, hgapr]
  have hkey : ((γ j t ⬝ᵥ colm (U (γ j u₁)) 1) * (γ j t ⬝ᵥ colm (U (γ j u₂)) 1)) *
      (((γ j u₂) ⬝ᵥ colm (U (γ j u₁)) 1) * ((γ j u₁) ⬝ᵥ colm (U (γ j u₂)) 1)) =
      ((γ j t ⬝ᵥ colm (U (γ j u₁)) 1) * ((γ j u₂) ⬝ᵥ colm (U (γ j u₁)) 1)) *
      (((γ j u₁) ⬝ᵥ colm (U (γ j u₂)) 1) * (γ j t ⬝ᵥ colm (U (γ j u₂)) 1)) := by ring
  have hpos : 0 < ((γ j t ⬝ᵥ colm (U (γ j u₁)) 1) * (γ j t ⬝ᵥ colm (U (γ j u₂)) 1)) *
      (((γ j u₂) ⬝ᵥ colm (U (γ j u₁)) 1) * ((γ j u₁) ⬝ᵥ colm (U (γ j u₂)) 1)) := by
    rw [hkey]
    exact mul_pos hS1 hS2
  by_contra hn
  have hle : 0 ≤ (γ j t ⬝ᵥ colm (U (γ j u₁)) 1) * (γ j t ⬝ᵥ colm (U (γ j u₂)) 1) :=
    le_of_not_gt hn
  have h2 : ((γ j t ⬝ᵥ colm (U (γ j u₁)) 1) * (γ j t ⬝ᵥ colm (U (γ j u₂)) 1)) *
      (((γ j u₂) ⬝ᵥ colm (U (γ j u₁)) 1) * ((γ j u₁) ⬝ᵥ colm (U (γ j u₂)) 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hle (le_of_lt hT)
  linarith


theorem cd_eq_wrap (L x y : ℝ) (h : 0 ≤ x) (h2 : x ≤ y) (h3 : L ≤ 2 * (y - x)) (h4 : y - x ≤ L) :
    c2cd L x y = L - (y - x) := by
  have h5 : |x - y| = y - x := by
    rw [abs_of_nonpos (show x - y ≤ 0 by linarith)]
    ring
  show min |x - y| (L - |x - y|) = L - (y - x)
  rw [h5]
  exact min_eq_right (show L - (y - x) ≤ y - x by linarith)

theorem sign_stable_wrap {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hsm : 3 * δ ≤ Real.pi / 6)
    (hk : (1 + κ) * (3 * δ) ≤ 1 / 10)
    (a v₁ v₂ : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ len j)
    (hv₂ : 0 ≤ v₂) (hav₂ : v₂ ≤ a) (hav₁ : a ≤ v₁) (hv₁2 : v₁ ≤ len j)
    (hout : ∀ v, v ∈ Set.Icc v₁ (len j) ∨ v ∈ Set.Icc 0 v₂ → 0 < c2cd (len j) a v)
    (hsmall : ∀ v, v ∈ Set.Icc v₁ (len j) ∨ v ∈ Set.Icc 0 v₂ → c2cd (len j) a v ≤ 3 * δ)
    (hr : ∀ v, v ∈ Set.Icc v₁ (len j) ∨ v ∈ Set.Icc 0 v₂ → c2cd (len j) a v ≤ r) :
    0 < (γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) * (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1) := by
  have hA : 0 < (γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) * (γ j (len j) ⬝ᵥ colm (U (γ j a)) 1) := by
    refine sign_stable hArc hFrame hκ j δ (by positivity) hsm hk a v₁ (len j) ha ha2
      (by linarith [hav₁]) (by linarith [hv₂, hav₂, hav₁]) hv₁2 (le_refl _) ?_ ?_ ?_
    · intro v hv
      exact hout v (Or.inl hv)
    · intro v hv
      exact hsmall v (Or.inl hv)
    · intro v hv
      exact hr v (Or.inl hv)
  have hB : 0 < (γ j 0 ⬝ᵥ colm (U (γ j a)) 1) * (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1) := by
    refine sign_stable hArc hFrame hκ j δ (by positivity) hsm hk a 0 v₂ ha ha2
      (le_refl _) hv₂ (by linarith [hv₂, hav₂]) (by linarith [hv₂, hav₂, hav₁, hv₁2]) ?_ ?_ ?_
    · intro v hv
      exact hout v (Or.inr hv)
    · intro v hv
      exact hsmall v (Or.inr hv)
    · intro v hv
      exact hr v (Or.inr hv)
  have hbridge : γ j (len j) = γ j 0 := arc_per hArc j
  rw [hbridge] at hA
  by_contra hn
  have hle : (γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) * (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1) ≤ 0 :=
    le_of_not_gt hn
  have hkey : ((γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) * (γ j 0 ⬝ᵥ colm (U (γ j a)) 1)) *
      ((γ j 0 ⬝ᵥ colm (U (γ j a)) 1) * (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1)) =
      ((γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) * (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1)) *
      ((γ j 0 ⬝ᵥ colm (U (γ j a)) 1) * (γ j 0 ⬝ᵥ colm (U (γ j a)) 1)) := by ring
  have hpos : 0 < ((γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) * (γ j 0 ⬝ᵥ colm (U (γ j a)) 1)) *
      ((γ j 0 ⬝ᵥ colm (U (γ j a)) 1) * (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1)) :=
    mul_pos hA hB
  rw [hkey] at hpos
  have h2 : ((γ j v₁ ⬝ᵥ colm (U (γ j a)) 1) * (γ j v₂ ⬝ᵥ colm (U (γ j a)) 1)) *
      ((γ j 0 ⬝ᵥ colm (U (γ j a)) 1) * (γ j 0 ⬝ᵥ colm (U (γ j a)) 1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle (mul_self_nonneg _)
  linarith


theorem opp_glue {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (j : Fin n)
    (α β t : ℝ)
    (hT : ((γ j β) ⬝ᵥ colm (U (γ j α)) 1) * ((γ j α) ⬝ᵥ colm (U (γ j β)) 1) < 0)
    (hS1 : 0 < (γ j t ⬝ᵥ colm (U (γ j α)) 1) * (γ j β ⬝ᵥ colm (U (γ j α)) 1))
    (hS2 : 0 < (γ j α ⬝ᵥ colm (U (γ j β)) 1) * (γ j t ⬝ᵥ colm (U (γ j β)) 1)) :
    (γ j t ⬝ᵥ colm (U (γ j α)) 1) * (γ j t ⬝ᵥ colm (U (γ j β)) 1) < 0 := by
  have hkey : ((γ j t ⬝ᵥ colm (U (γ j α)) 1) * (γ j t ⬝ᵥ colm (U (γ j β)) 1)) *
      (((γ j β) ⬝ᵥ colm (U (γ j α)) 1) * ((γ j α) ⬝ᵥ colm (U (γ j β)) 1)) =
      ((γ j t ⬝ᵥ colm (U (γ j α)) 1) * ((γ j β) ⬝ᵥ colm (U (γ j α)) 1)) *
      (((γ j α) ⬝ᵥ colm (U (γ j β)) 1) * (γ j t ⬝ᵥ colm (U (γ j β)) 1)) := by ring
  have hpos : 0 < ((γ j t ⬝ᵥ colm (U (γ j α)) 1) * (γ j t ⬝ᵥ colm (U (γ j β)) 1)) *
      (((γ j β) ⬝ᵥ colm (U (γ j α)) 1) * ((γ j α) ⬝ᵥ colm (U (γ j β)) 1)) := by
    rw [hkey]
    exact mul_pos hS1 hS2
  by_contra hn
  have hle : 0 ≤ (γ j t ⬝ᵥ colm (U (γ j α)) 1) * (γ j t ⬝ᵥ colm (U (γ j β)) 1) :=
    le_of_not_gt hn
  have h2 : ((γ j t ⬝ᵥ colm (U (γ j α)) 1) * (γ j t ⬝ᵥ colm (U (γ j β)) 1)) *
      (((γ j β) ⬝ᵥ colm (U (γ j α)) 1) * ((γ j α) ⬝ᵥ colm (U (γ j β)) 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hle (le_of_lt hT)
  linarith

theorem ow_fa {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j : Fin n)
    (α β : ℝ) (hβ : 0 ≤ β) (hα2 : α ≤ len j) (hL : 2 * (len j - (α - β)) ≤ len j) :
    (∀ v, 0 ≤ v → v ≤ β → c2cd (len j) α v = len j - (α - v)) ∧
    (∀ v, α ≤ v → v ≤ len j → c2cd (len j) α v = v - α) ∧
    (∀ v, 0 ≤ v → v ≤ β → c2cd (len j) β v = β - v) ∧
    (∀ v, α ≤ v → v ≤ len j → c2cd (len j) β v = len j - (v - β)) := by
  have hgapL : len j ≤ 2 * (α - β) := by linarith
  have hLβ : β ≤ len j := by linarith
  have hLh : len j / 2 ≤ α := by linarith [hgapL, hβ]
  have hβh : β ≤ len j / 2 := by linarith [hgapL, hα2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv1 hv2
    have e : c2cd (len j) v α = len j - (α - v) :=
      cd_eq_wrap (len j) v α hv1 (by linarith) (by linarith [hgapL, hv2]) (by linarith)
    rw [cd_symm (len j) α v]
    exact e
  · intro v hv1 hv2
    exact cd_eq_sub (len j) α v (by linarith) hv1 (by linarith [hβh, hv2])
  · intro v hv1 hv2
    have e : c2cd (len j) v β = β - v :=
      cd_eq_sub (len j) v β hv1 hv2 (by linarith [hβh])
    rw [cd_symm (len j) β v]
    exact e
  · intro v hv1 hv2
    exact cd_eq_wrap (len j) β v hβ (by linarith) (by linarith [hgapL, hv1]) (by linarith)

theorem opp_pair_wrap {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ)
    (hsm : 12 * δ ≤ Real.pi / 6) (hk : (1 + κ) * (12 * δ) ≤ 1 / 10)
    (α β t : ℝ) (hβ : 0 ≤ β) (hαβ : β < α) (hα2 : α ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (htcase : t ≤ β ∨ α ≤ t)
    (hcdat : 0 < c2cd (len j) α t) (hcdbt : 0 < c2cd (len j) t β)
    (hgap0 : 0 < len j - (α - β)) (hβ4 : β ≤ 4 * δ)
    (hgap : c2cd (len j) α β = len j - (α - β)) (hgap2 : len j - (α - β) ≤ 4 * δ)
    (hgapr : len j - (α - β) ≤ r) (hL : 2 * (len j - (α - β)) ≤ len j) :
    (γ j t ⬝ᵥ colm (U (γ j α)) 1) * (γ j t ⬝ᵥ colm (U (γ j β)) 1) < 0 := by
  have hsm3 : 3 * (4 * δ) ≤ Real.pi / 6 := by linarith [hsm]
  have hk3 : (1 + κ) * (3 * (4 * δ)) ≤ 1 / 10 := by linarith [hk]
  have hLβ : β ≤ len j := by linarith
  obtain ⟨f1, f2, f3, f4⟩ := ow_fa hArc j α β hβ hα2 hL
  have hcdbt' : 0 < c2cd (len j) β t := by
    rw [cd_symm (len j) β t]
    exact hcdbt
  have hg1 : 0 < c2gd (γ j α) (γ j β) := by
    have h1 := cd_ge_gd_sub hArc j α β (by linarith) hα2 hβ hLβ (by rwa [hgap])
    rw [hgap] at h1
    by_contra hn
    have h2 : c2gd (γ j α) (γ j β) ≤ 0 := le_of_not_gt hn
    have hkd : κ * δ ≤ 1 / 120 := by nlinarith [hκ, hk, hδ]
    have hmul := mul_le_mul_of_nonneg_left hgap2 hκ
    have h3 : κ * (len j - (α - β)) * (len j - (α - β)) ≤ (len j - (α - β)) / 30 := by
      nlinarith [hkd, hmul]
    nlinarith [hgap2, h3, h1, hgap0]
  have hgd12 : c2gd (γ j α) (γ j β) ≤ len j - (α - β) := by
    rw [← hgap]
    exact gd_le_cd hArc j α β (by linarith) hα2 hβ hLβ
  have hg2 : c2gd (γ j α) (γ j β) ≤ Real.pi / 6 := by linarith
  have hg3 : (1 + κ) * c2gd (γ j α) (γ j β) ≤ 1 / 10 := by nlinarith
  have hT : ((γ j β) ⬝ᵥ colm (U (γ j α)) 1) * ((γ j α) ⬝ᵥ colm (U (γ j β)) 1) < 0 :=
    pair_transv hFrame hκ (arc_inZ hArc j α (by linarith) hα2)
      (arc_inZ hArc j β hβ hLβ) (rfl) hg1 hg2 (by linarith [hgd12, hgapr]) hg3
  have hS1 : 0 < (γ j t ⬝ᵥ colm (U (γ j α)) 1) * (γ j β ⬝ᵥ colm (U (γ j α)) 1) := by
    rcases htcase with h | h
    · refine sign_stable hArc hFrame hκ j (4 * δ) (by positivity) hsm3 hk3
        α t β (by linarith) hα2 (by linarith) hβ (by linarith) hLβ ?_ ?_ ?_
      · intro v hv
        rw [f1 v (by linarith [hv.1]) (by linarith [hv.2])]
        have e : c2cd (len j) α t = len j - (α - t) := f1 t ht (by linarith)
        linarith [hcdat, e, hv.1, hv.2, ht2, hα2]
      · intro v hv
        rw [f1 v (by linarith [hv.1]) (by linarith [hv.2])]
        linarith [hv.1, hv.2, hgap2]
      · intro v hv
        rw [f1 v (by linarith [hv.1]) (by linarith [hv.2])]
        linarith [hv.1, hv.2, hgap2, hgapr]
    · refine sign_stable_wrap hArc hFrame hκ j (4 * δ) (by positivity) hsm3 hk3
        α t β (by linarith) hα2 hβ (by linarith) (by linarith) (by linarith) ?_ ?_ ?_
      · intro v hv
        rcases hv with hv | hv
        · rw [f2 v (by linarith [hv.1]) (by linarith [hv.2])]
          have e : c2cd (len j) α t = t - α := f2 t (by linarith) ht2
          linarith [hcdat, e, hv.1, hv.2, ht2, hα2]
        · rw [f1 v (by linarith [hv.1]) (by linarith [hv.2])]
          have e : c2cd (len j) α t = t - α := f2 t (by linarith) ht2
          linarith [hcdat, e, h, ht2, hα2, hv.1, hv.2, hβ]
      · intro v hv
        rcases hv with hv | hv
        · rw [f2 v (by linarith [hv.1]) (by linarith [hv.2])]
          linarith [hv.1, hv.2, hgap2, hgapr, hα2]
        · rw [f1 v (by linarith [hv.1]) (by linarith [hv.2])]
          linarith [hv.1, hv.2, hgap2, hgapr, hβ4, hα2]
      · intro v hv
        rcases hv with hv | hv
        · rw [f2 v (by linarith [hv.1]) (by linarith [hv.2])]
          linarith [hv.1, hv.2, hgap2, hgapr, hα2]
        · rw [f1 v (by linarith [hv.1]) (by linarith [hv.2])]
          linarith [hv.1, hv.2, hgap2, hgapr, hβ4, hα2]
  have hS2 : 0 < (γ j α ⬝ᵥ colm (U (γ j β)) 1) * (γ j t ⬝ᵥ colm (U (γ j β)) 1) := by
    rcases htcase with h | h
    · have hv2' : 0 ≤ t := by linarith
      have hav2' : t ≤ β := by linarith
      have hav1' : β ≤ α := by linarith
      refine sign_stable_wrap hArc hFrame hκ j (4 * δ) (by positivity) hsm3 hk3
        β α t hβ hLβ hv2' hav2' hav1' hα2 ?_ ?_ ?_
      · intro v hv
        rcases hv with hv | hv
        · rw [f4 v (by linarith [hv.1]) (by linarith [hv.2])]
          have e : c2cd (len j) β t = β - t := f3 t ht (by linarith)
          linarith [hcdbt, e, hv.2, cd_symm (len j) t β]
        · rw [f3 v (by linarith [hv.1]) (by linarith [hv.2])]
          have e : c2cd (len j) β t = β - t := f3 t ht (by linarith)
          linarith [hcdbt, e, hv.1, hv.2, cd_symm (len j) t β]
      · intro v hv
        rcases hv with hv | hv
        · rw [f4 v (by linarith [hv.1]) (by linarith [hv.2])]
          linarith [hv.1, hgap2, hgapr]
        · rw [f3 v (by linarith [hv.1]) (by linarith [hv.2])]
          linarith [hv.1, hv.2, hgap2, hgapr, hβ4]
      · intro v hv
        rcases hv with hv | hv
        · rw [f4 v (by linarith [hv.1]) (by linarith [hv.2])]
          linarith [hv.1, hgap2, hgapr]
        · rw [f3 v (by linarith [hv.1]) (by linarith [hv.2])]
          linarith [hv.1, hv.2, hgap2, hgapr, hβ4]
    · refine sign_stable hArc hFrame hκ j (4 * δ) (by positivity) hsm3 hk3
        β α t hβ hLβ (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ ?_
      · intro v hv
        rw [f4 v (by linarith [hv.1]) (by linarith [hv.2])]
        have e : c2cd (len j) β t = len j - (t - β) := f4 t (by linarith) ht2
        linarith [hcdbt', e, hv.2]
      · intro v hv
        rw [f4 v (by linarith [hv.1]) (by linarith [hv.2])]
        linarith [hv.1, hgap2, hgapr]
      · intro v hv
        rw [f4 v (by linarith [hv.1]) (by linarith [hv.2])]
        linarith [hv.1, hgap2, hgapr]
  exact opp_glue hArc hFrame j α β t hT hS1 hS2

theorem toSphere_unit (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 := by
  show (∑ i, SphereLib.Slepian.toSphere θ φ i * SphereLib.Slepian.toSphere θ φ i) = 1
  rw [Fin.sum_univ_three]
  simp only [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_band.ts0,
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_band.ts1,
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_mask_mk_band.ts2]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ,
    sq_nonneg (Real.sin θ * Real.cos φ), sq_nonneg (Real.sin θ * Real.sin φ)]

theorem flip_of_prod {u v : ℝ} (h : u * v ≤ 0) :
    (0 ≤ u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ v) := by
  rcases le_total 0 u with hu | hu
  · rcases le_total 0 v with hv | hv
    · have hz : u * v = 0 := le_antisymm h (mul_nonneg hu hv)
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hz with h | h
      · exact Or.inr ⟨le_of_eq h, hv⟩
      · exact Or.inl ⟨hu, le_of_eq h⟩
    · exact Or.inl ⟨hu, hv⟩
  · rcases le_total 0 v with hv | hv
    · exact Or.inr ⟨hu, hv⟩
    · have hz : u * v = 0 := le_antisymm h (mul_nonneg_of_nonpos_of_nonpos hu hv)
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hz with h | h
      · exact Or.inl ⟨le_of_eq h.symm, hv⟩
      · exact Or.inr ⟨hu, le_of_eq h.symm⟩

theorem ctBetween_of_prod {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (f f' x : Fin 3 → ℝ)
    (h : (x ⬝ᵥ colm (U f) 1) * (x ⬝ᵥ colm (U f') 1) < 0) : ctBetween U f f' x := by
  have e1 : ctSide U f x = x ⬝ᵥ colm (U f) 1 := side_eq U f x
  have e2 : ctSide U f' x = x ⬝ᵥ colm (U f') 1 := side_eq U f' x
  have h1 : (x ⬝ᵥ colm (U f) 1) * (x ⬝ᵥ colm (U f') 1) ≠ 0 := ne_of_lt h
  have h2 : (x ⬝ᵥ colm (U f) 1) ≠ 0 ∧ (x ⬝ᵥ colm (U f') 1) ≠ 0 := by
    constructor
    · intro hz
      rw [hz, zero_mul] at h1
      exact h1 rfl
    · intro hz
      rw [hz, mul_zero] at h1
      exact h1 rfl
  have hmain : (0 ≤ x ⬝ᵥ colm (U f) 1 ∧ x ⬝ᵥ colm (U f') 1 < 0) ∨
      (x ⬝ᵥ colm (U f) 1 < 0 ∧ 0 ≤ x ⬝ᵥ colm (U f') 1) := by
    by_cases hp : 0 ≤ x ⬝ᵥ colm (U f) 1
    · refine Or.inl ⟨hp, ?_⟩
      by_contra hn
      have : (0:ℝ) ≤ x ⬝ᵥ colm (U f') 1 := not_lt.mp hn
      nlinarith [mul_nonneg hp this]
    · have hp' : x ⬝ᵥ colm (U f) 1 < 0 := lt_of_not_ge hp
      refine Or.inr ⟨hp', ?_⟩
      by_contra hn
      have : x ⬝ᵥ colm (U f') 1 < 0 := lt_of_not_ge hn
      nlinarith [mul_pos_of_neg_of_neg hp' this]
  rcases hmain with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨by rwa [e1], by rwa [e2]⟩
  · exact Or.inr ⟨by rwa [e1], by rwa [e2]⟩

theorem sin_ge_half (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : δ / 2 ≤ Real.sin δ := by
  have h2 : (2:ℝ) ≤ Real.pi := Real.two_le_pi
  have h4 : Real.pi ≤ 4 := Real.pi_le_four
  have hm : 2 / Real.pi * δ ≤ Real.sin δ :=
    Real.mul_le_sin (le_of_lt hδ) (by linarith [h2, hδ1])
  have hcmp : δ / 2 ≤ 2 / Real.pi * δ := by
    rw [show (2 / Real.pi * δ) = 2 * δ / Real.pi by ring]
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith
  linarith

theorem abs_arcsin_eq (y : ℝ) : |Real.arcsin y| = Real.arcsin |y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (Real.arcsin_nonneg.2 hy)]
  · rw [abs_of_nonpos hy, abs_of_nonpos (Real.arcsin_nonpos.2 hy), Real.arcsin_neg y]

theorem band_dist {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : κ * δ ≤ 1 / 100)
    (m t : ℝ) (hm : 0 ≤ m) (hm2 : m ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hcd : c2cd (len j) m t ≤ 3 * δ / 2) (hr : c2gd (γ j m) (γ j t) ≤ r)
    (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hgd : c2gd x (γ j t) < δ / 16) :
    |Real.arcsin (((U (γ j m))ᵀ *ᵥ x) 2)| < δ ∧ c2gd x (γ j m) < 2 * δ := by
  have hw : γ j t ⬝ᵥ γ j t = 1 := arc_unit hArc hFrame j t ht ht2
  have hgm : γ j m ⬝ᵥ γ j m = 1 := arc_unit hArc hFrame j m hm hm2
  have hgdmt : c2gd (γ j m) (γ j t) ≤ c2cd (len j) m t := gd_le_cd hArc j m t hm hm2 ht ht2
  have hdist : c2gd x (γ j m) < 2 * δ := by
    have htri := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_loops.mygd_tri
      x (γ j t) (γ j m) hx hw hgm
    have hstep : c2gd x (γ j m) ≤ c2gd x (γ j t) + c2gd (γ j t) (γ j m) := htri
    have hb : c2gd (γ j t) (γ j m) ≤ 3 * δ / 2 := by
      rw [gd_symm (γ j t) (γ j m)]
      exact le_trans hgdmt hcd
    linarith [hstep, hgd, hb]
  have hband : |Real.arcsin (((U (γ j m))ᵀ *ᵥ x) 2)| < δ := by
    have heq : ((U (γ j m))ᵀ *ᵥ x) 2 = x ⬝ᵥ colm (U (γ j m)) 2 := by
      show (∑ i, (U (γ j m))ᵀ 2 i * x i) = _
      simp only [Matrix.transpose_apply]
      show (∑ i, U (γ j m) i 2 * x i) = (∑ i, x i * U (γ j m) i 2)
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hq : |x ⬝ᵥ colm (U (γ j m)) 2| < Real.sin δ := by
      have hflat := frame_flat hFrame (arc_inZ hArc j m hm hm2) (arc_inZ hArc j t ht ht2) hr
      have hsq : c2gd (γ j m) (γ j t) ^ 2 ≤ c2cd (len j) m t ^ 2 := by
        have hg : 0 ≤ c2gd (γ j m) (γ j t) := gd_nonneg (γ j m) (γ j t)
        have hc : 0 ≤ c2cd (len j) m t := cd_nonneg (len j) m t
          (abs_le.mpr ⟨by linarith [hm, hm2, ht, ht2], by linarith [hm, hm2, ht, ht2]⟩)
        nlinarith [hgdmt, hg, hc]
      have hq2 : |γ j t ⬝ᵥ colm (U (γ j m)) 2| ≤ κ * c2cd (len j) m t ^ 2 :=
        le_trans hflat (mul_le_mul_of_nonneg_left hsq hκ)
      have hchain : |x ⬝ᵥ colm (U (γ j m)) 2| ≤
          |x ⬝ᵥ colm (U (γ j m)) 2 - γ j t ⬝ᵥ colm (U (γ j m)) 2| +
          |γ j t ⬝ᵥ colm (U (γ j m)) 2| := by
        have := abs_add_le (x ⬝ᵥ colm (U (γ j m)) 2 - γ j t ⬝ᵥ colm (U (γ j m)) 2)
          (γ j t ⬝ᵥ colm (U (γ j m)) 2)
        rw [sub_add_cancel] at this
        exact this
      have hsub2 : |x ⬝ᵥ colm (U (γ j m)) 2 - γ j t ⬝ᵥ colm (U (γ j m)) 2| ≤
          Real.sqrt ((x - γ j t) ⬝ᵥ (x - γ j t)) := by
        have h := dot_le_norm (x - γ j t) (colm (U (γ j m)) 2)
        have he : (x - γ j t) ⬝ᵥ colm (U (γ j m)) 2 =
            x ⬝ᵥ colm (U (γ j m)) 2 - γ j t ⬝ᵥ colm (U (γ j m)) 2 := by
          rw [sub_dotProduct]
        rw [he, col_norm (U (γ j m)) (frame_SO3 hFrame (arc_inZ hArc j m hm hm2)) 2,
          Real.sqrt_one, mul_one] at h
        exact h
      have hchord : Real.sqrt ((x - γ j t) ⬝ᵥ (x - γ j t)) ≤ c2gd x (γ j t) :=
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow.chord_le_gd
          x (γ j t) hx hw
      have hconv : κ * (3 * δ / 2) ^ 2 = (9 / 4) * (κ * δ ^ 2) := by ring
      have h3 : κ * c2cd (len j) m t ^ 2 ≤ (9 / 4) * (κ * δ ^ 2) := by
        have h4 : c2cd (len j) m t ^ 2 ≤ (3 * δ / 2) ^ 2 := by
          have hc : 0 ≤ c2cd (len j) m t := cd_nonneg (len j) m t
            (abs_le.mpr ⟨by linarith [hm, hm2, ht, ht2], by linarith [hm, hm2, ht, ht2]⟩)
          nlinarith [hcd, hc]
        have := mul_le_mul_of_nonneg_left h4 hκ
        rw [hconv] at this
        exact this
      have hcore : |x ⬝ᵥ colm (U (γ j m)) 2| ≤ δ / 16 + (9 / 4) * (κ * δ ^ 2) := by
        linarith [hchain, hsub2, hchord, hgd, hq2, h3]
      have hkb : κ * δ ^ 2 ≤ δ / 100 := by
        calc κ * δ ^ 2 = (κ * δ) * δ := by ring
          _ ≤ (1 / 100) * δ := mul_le_mul_of_nonneg_right hk (le_of_lt hδ)
          _ = δ / 100 := by ring
      have harr : δ / 16 + (9 / 4) * (κ * δ ^ 2) < δ / 2 := by linarith [hkb, hδ]
      have hsm : δ / 2 ≤ Real.sin δ := sin_ge_half δ hδ hδ1
      linarith [hcore, harr, hsm]
    rw [heq, abs_arcsin_eq]
    refine (Real.arcsin_lt_iff_lt_sin ?_ ?_).2 hq
    · have h1 : |x ⬝ᵥ colm (U (γ j m)) 2| ≤
          Real.sqrt (x ⬝ᵥ x) * Real.sqrt (colm (U (γ j m)) 2 ⬝ᵥ colm (U (γ j m)) 2) :=
        dot_le_norm x (colm (U (γ j m)) 2)
      have h3 : colm (U (γ j m)) 2 ⬝ᵥ colm (U (γ j m)) 2 = 1 :=
        col_norm (U (γ j m)) (frame_SO3 hFrame (arc_inZ hArc j m hm hm2)) 2
      rw [hx, h3, Real.sqrt_one, mul_one] at h1
      exact ⟨by linarith [abs_nonneg (x ⬝ᵥ colm (U (γ j m)) 2)], by linarith⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi, hδ1]⟩
  exact ⟨hband, hdist⟩

theorem wall_time {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (j : Fin n) (δ s : ℝ) (hδ : 0 < δ)
    (hs : 0 ≤ s) (hsL : s ≤ len j) (k : ℕ) (hk : k ≤ ctM (len j) δ s) :
    0 ≤ s + (k:ℝ) * δ ∧ s + (k:ℝ) * δ ≤ len j := by
  have h := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build.ctBuild_time_le
    hδ hs hsL k hk
  refine ⟨?_, h⟩
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  nlinarith
theorem cd_tri (L x y z : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ L) (hy : 0 ≤ y) (hy2 : y ≤ L)
    (hz : 0 ≤ z) (hz2 : z ≤ L) : c2cd L x z ≤ c2cd L x y + c2cd L y z := by
  have hxy : |x - y| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
  have hyz : |y - z| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxz : |x - z| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
  show min |x - z| (L - |x - z|) ≤ min |x - y| (L - |x - y|) + min |y - z| (L - |y - z|)
  have htri : |x - z| ≤ |x - y| + |y - z| := by
    have := abs_add_le (x - y) (y - z)
    have e : (x - y) + (y - z) = x - z := by ring
    rw [e] at this
    exact this
  have htri2 : |x - y| ≤ |x - z| + |y - z| := by
    have := abs_add_le (x - z) (z - y)
    have e : (x - z) + (z - y) = x - y := by ring
    rw [e] at this
    rwa [abs_sub_comm z y] at this
  have htri3 : |y - z| ≤ |x - y| + |x - z| := by
    have := abs_add_le (y - x) (x - z)
    have e : (y - x) + (x - z) = y - z := by ring
    rw [e] at this
    rwa [abs_sub_comm y x] at this
  rcases le_or_gt |x - y| (L / 2) with hxy' | hxy' <;>
    rcases le_or_gt |y - z| (L / 2) with hyz' | hyz'
  · have e1 : min |x - y| (L - |x - y|) = |x - y| := min_eq_left (by linarith)
    have e2 : min |y - z| (L - |y - z|) = |y - z| := min_eq_left (by linarith)
    rw [e1, e2]
    exact le_trans (min_le_left _ _) htri
  · have e1 : min |x - y| (L - |x - y|) = |x - y| := min_eq_left (by linarith)
    have e2 : min |y - z| (L - |y - z|) = L - |y - z| := min_eq_right (by linarith)
    rw [e1, e2]
    have key : L - |x - z| ≤ |x - y| + (L - |y - z|) := by linarith
    exact le_trans (min_le_right _ _) key
  · have e1 : min |x - y| (L - |x - y|) = L - |x - y| := min_eq_right (by linarith)
    have e2 : min |y - z| (L - |y - z|) = |y - z| := min_eq_left (by linarith)
    rw [e1, e2]
    have key : L - |x - z| ≤ (L - |x - y|) + |y - z| := by linarith
    exact le_trans (min_le_right _ _) key
  · rcases le_or_gt (x - y) 0 with hu | hu <;> rcases le_or_gt (y - z) 0 with hv | hv
    · have ha : |x - y| = y - x := by rw [abs_of_nonpos hu]; ring
      have hb : |y - z| = z - y := by rw [abs_of_nonpos hv]; ring
      have hbig : (y - x) + (z - y) > L := by
        have h1 : (y - x) + (z - y) = |x - y| + |y - z| := by rw [← ha, ← hb]
        linarith
      have hc : |x - z| = (y - x) + (z - y) := by
        rw [show x - z = -((y - x) + (z - y)) by ring, abs_neg,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ (y - x) + (z - y))]
      rw [ha, hb, hc, min_eq_right (by linarith)]
      have h1 : (0:ℝ) ≤ min (y - x) (L - (y - x)) := le_min (by linarith) (by linarith)
      have h2 : (0:ℝ) ≤ min (z - y) (L - (z - y)) := le_min (by linarith) (by linarith)
      have h3 : (0:ℝ) ≤ min (y - x) (L - (y - x)) + min (z - y) (L - (z - y)) := by
        linarith [h1, h2]
      linarith [h3, hbig]
    · have ha : |x - y| = y - x := by rw [abs_of_nonpos hu]; ring
      have hb : |y - z| = y - z := abs_of_pos hv
      have e1 : min |x - y| (L - |x - y|) = L - |x - y| := min_eq_right (by rw [ha]; linarith)
      have e2 : min |y - z| (L - |y - z|) = L - |y - z| := min_eq_right (by rw [hb]; linarith)
      rw [e1, e2, ha, hb]
      have hc : x - z = (y - z) - (y - x) := by ring
      rw [hc]
      refine le_trans (min_le_left _ _) ?_
      rcases le_total (y - z) (y - x) with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith
    · have ha : |x - y| = x - y := abs_of_pos hu
      have hb : |y - z| = z - y := by rw [abs_of_nonpos hv]; ring
      have e1 : min |x - y| (L - |x - y|) = L - |x - y| := min_eq_right (by rw [ha]; linarith)
      have e2 : min |y - z| (L - |y - z|) = L - |y - z| := min_eq_right (by rw [hb]; linarith)
      rw [e1, e2, ha, hb]
      have hc : x - z = (x - y) - (z - y) := by ring
      rw [hc]
      refine le_trans (min_le_left _ _) ?_
      rcases le_total (x - y) (z - y) with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith
    · have ha : |x - y| = x - y := abs_of_pos hu
      have hb : |y - z| = y - z := abs_of_pos hv
      have hbig : (x - y) + (y - z) > L := by
        have h1 : (x - y) + (y - z) = |x - y| + |y - z| := by rw [ha, hb]
        linarith
      have hc : |x - z| = (x - y) + (y - z) := by
        rw [show x - z = (x - y) + (y - z) by ring,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ (x - y) + (y - z))]
      rw [ha, hb, hc, min_eq_right (by linarith)]
      have h1 : (0:ℝ) ≤ min (x - y) (L - (x - y)) := le_min (by linarith) (by linarith)
      have h2 : (0:ℝ) ≤ min (y - z) (L - (y - z)) := le_min (by linarith) (by linarith)
      have h3 : (0:ℝ) ≤ min (x - y) (L - (x - y)) + min (y - z) (L - (y - z)) := by
        linarith [h1, h2]
      linarith [h3, hbig]

theorem cell_mem' {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {g : ℝ → Fin 3 → ℝ}
    {δ s : ℝ} {k : ℕ} {p : ℝ × ℝ}
    (hB : ctBetween U (g (s + (k:ℝ) * δ)) (g (s + ((k:ℝ) + 1) * δ))
      (SphereLib.Slepian.toSphere p.1 p.2))
    (hband : |Real.arcsin (((U (g (s + (k:ℝ) * δ + δ / 2)))ᵀ *ᵥ
      SphereLib.Slepian.toSphere p.1 p.2) 2)| < δ)
    (hdist : c2gd (SphereLib.Slepian.toSphere p.1 p.2) (g (s + (k:ℝ) * δ + δ / 2)) < 2 * δ) :
    p ∈ ctCell U g δ s k := by
  show ctBetween U (g (s + k * δ)) (g (s + (k + 1) * δ)) (SphereLib.Slepian.toSphere p.1 p.2) ∧
    _ ∧ _
  exact ⟨hB, hband, hdist⟩

theorem seam_mem' {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {g : ℝ → Fin 3 → ℝ}
    {L δ s : ℝ} {p : ℝ × ℝ}
    (hB : ctBetween U (g (s + ((ctM L δ s:ℕ) : ℝ) * δ)) (g s) (SphereLib.Slepian.toSphere p.1 p.2))
    (hdist : c2gd (SphereLib.Slepian.toSphere p.1 p.2) (g s) < 3 * δ) :
    p ∈ ctSeam U g L δ s := by
  show ctBetween U (g (s + ctM L δ s * δ)) (g s) (SphereLib.Slepian.toSphere p.1 p.2) ∧ _
  exact ⟨hB, hdist⟩

theorem prox_of_cd {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ s t : ℝ) (hδ : 0 < δ) (hs : 0 ≤ s) (hsL : s ≤ len j)
    (ht : 0 ≤ t) (ht2 : t ≤ len j) (k : ℕ) (hk : k ≤ ctM (len j) δ s)
    (hcd : c2cd (len j) (s + (k:ℝ) * δ) t ≤ 3 * δ)
    (hr3 : 3 * δ ≤ r) (h34 : 3 * δ ≤ 3 / 4) (hkap : κ * (3 * δ) ≤ 1 / 8) :
    c2gd (γ j (s + (k:ℝ) * δ)) (γ j t) ≤ min r (3 / 4) ∧
      κ * c2gd (γ j (s + (k:ℝ) * δ)) (γ j t) ≤ 1 / 8 := by
  obtain ⟨hu1, hu2⟩ := wall_time hArc j δ s hδ hs hsL k hk
  have hgd : c2gd (γ j (s + (k:ℝ) * δ)) (γ j t) ≤ c2cd (len j) (s + (k:ℝ) * δ) t :=
    gd_le_cd hArc j (s + (k:ℝ) * δ) t hu1 hu2 ht ht2
  refine ⟨?_, ?_⟩
  · exact le_min (le_trans hgd (le_trans hcd hr3)) (le_trans hgd (le_trans hcd h34))
  · have := mul_le_mul_of_nonneg_left (le_trans hgd hcd) hκ
    linarith

theorem pin_betw {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (f f' x w : Fin 3 → ℝ) (δ : ℝ)
    (hp : colm (U f) 1 ⬝ᵥ colm (U f) 1 = 1) (hp' : colm (U f') 1 ⬝ᵥ colm (U f') 1 = 1)
    (hx : x ⬝ᵥ x = 1) (hw : w ⬝ᵥ w = 1)
    (hgd : c2gd x w < δ / 16)
    (hopp : (w ⬝ᵥ colm (U f) 1) * (w ⬝ᵥ colm (U f') 1) < 0)
    (hb1 : δ / 16 < |w ⬝ᵥ colm (U f) 1|) (hb2 : δ / 16 < |w ⬝ᵥ colm (U f') 1|) :
    ctBetween U f f' x := by
  have e1 : ctSide U f x = x ⬝ᵥ colm (U f) 1 := side_eq U f x
  have e2 : ctSide U f' x = x ⬝ᵥ colm (U f') 1 := side_eq U f' x
  obtain ⟨ha1, ha2⟩ := pin_sign (colm (U f) 1) hp x w hx hw hgd hb1
  obtain ⟨ha3, ha4⟩ := pin_sign (colm (U f') 1) hp' x w hx hw hgd hb2
  rcases mul_neg_iff.1 hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [e1]
      exact ha1.mpr (le_of_lt h1)
    · rw [e2]
      refine lt_of_not_ge (fun hh => ?_)
      exact absurd (ha3.mp hh) (not_le.2 h2)
  · refine Or.inr ⟨?_, ?_⟩
    · rw [e1]
      refine lt_of_not_ge (fun hh => ?_)
      exact absurd (ha1.mp hh) (not_le.2 h1)
    · rw [e2]
      exact ha3.mpr (le_of_lt h2)

theorem m_bounds (L δ s : ℝ) (hδ : 0 < δ) (hs : 0 ≤ s) (hs2 : s < δ) (hL : 8 * δ ≤ L) :
    (7:ℕ) ≤ ctM L δ s ∧ s + ((ctM L δ s:ℕ) : ℝ) * δ ≤ L ∧
    L - ((ctM L δ s:ℕ) : ℝ) * δ < 2 * δ ∧ 0 ≤ L - ((ctM L δ s:ℕ) : ℝ) * δ ∧
    L ≤ 2 * ((ctM L δ s:ℕ) : ℝ) * δ ∧ 2 * δ ≤ L ∧ s ≤ L := by
  have hq : 0 ≤ (L - s) / δ := div_nonneg (by linarith) (le_of_lt hδ)
  have hfloor : ((ctM L δ s:ℕ) : ℝ) ≤ (L - s) / δ := by
    have := Nat.floor_le hq
    exact this
  have hceil : (L - s) / δ < (ctM L δ s:ℕ) + 1 := Nat.lt_floor_add_one _
  have h7 : (7:ℕ) ≤ ctM L δ s := by
    refine (Nat.le_floor_iff hq).2 ?_
    have : (7:ℝ) * δ ≤ L - s := by linarith
    rwa [le_div_iff₀ hδ]
  have huM : s + ((ctM L δ s:ℕ) : ℝ) * δ ≤ L := by
    have := mul_le_mul_of_nonneg_right hfloor (le_of_lt hδ)
    have he : (L - s) / δ * δ = L - s := by field_simp [ne_of_gt hδ]
    nlinarith
  have hwrap : L - ((ctM L δ s:ℕ) : ℝ) * δ < 2 * δ := by
    have hmul := mul_lt_mul_of_pos_right hceil hδ
    have he0 : (L - s) / δ * δ = L - s := by field_simp [ne_of_gt hδ]
    rw [he0] at hmul
    have he : ((ctM L δ s:ℕ) + 1 : ℝ) * δ = ((ctM L δ s:ℕ) : ℝ) * δ + δ := by push_cast; ring
    linarith [he, hs2]
  exact ⟨h7, huM, hwrap, by linarith, by linarith, by linarith, by linarith⟩
theorem opp_wrap_pair {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hL : 8 * δ ≤ len j) (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hwrap : t < s ∨ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ < t)
    (hfaM : δ / 2 < c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t)
    (hfar0 : δ / 2 < c2cd (len j) t s) :
    (γ j t ⬝ᵥ colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1) *
      (γ j t ⬝ᵥ colm (U (γ j s)) 1) < 0 := by
  obtain ⟨hM7, huM, hwrapb, hwrap0, hL2M, h2L, hsL⟩ := m_bounds (len j) δ s hδ hs hs2 hL
  have hM7r : (7:ℝ) ≤ ((ctM (len j) δ s:ℕ) : ℝ) := by exact_mod_cast hM7
  have hgap0 : 0 < len j - (((ctM (len j) δ s:ℕ) : ℝ) * δ) := by
    by_cases he : len j = ((ctM (len j) δ s:ℕ) : ℝ) * δ
    · exfalso
      have hu : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ = len j := by linarith
      rcases hwrap with h | h <;> linarith
    · have hne : len j - (((ctM (len j) δ s:ℕ) : ℝ) * δ) ≠ 0 := by
        intro hc
        exact he (by linarith)
      exact lt_of_le_of_ne hwrap0 hne.symm
  have hcdM0 : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) s =
      len j - (((ctM (len j) δ s:ℕ) : ℝ) * δ) := by
    rw [cd_symm (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) s]
    have h := cd_eq_wrap (len j) s (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) hs
      (by nlinarith [hM7r, hδ]) (by nlinarith [hL2M]) (by nlinarith)
    rw [h]
    ring
  exact opp_pair_wrap hArc hFrame hκ j δ hδ hsm hkk
    (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) s t hs
    (by nlinarith [hM7r, hδ]) huM ht ht2 (hwrap.imp le_of_lt le_of_lt) (by linarith [hfaM]) (by linarith [hfar0]) (by linarith [hgap0])
    (by linarith [hs2, hδ])
    (by rw [hcdM0]; nlinarith [hwrapb])
    (by nlinarith [hwrapb])
    (by nlinarith [hwrapb, hδr])
    (by nlinarith [hL2M])

theorem kap_sq (κ δ : ℝ) (hδ : 0 < δ) (hk : κ * δ ≤ 1 / 100) : κ * δ ^ 2 ≤ δ / 100 := by
  calc κ * δ ^ 2 = (κ * δ) * δ := by ring
    _ ≤ (1 / 100) * δ := mul_le_mul_of_nonneg_right hk (le_of_lt hδ)
    _ = δ / 100 := by ring

theorem one_pin {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hδr : 5 * δ ≤ r)
    (f t : ℝ) (hf : 0 ≤ f) (hf2 : f ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hcd : c2cd (len j) f t ≤ 3 * δ) (hbig : δ / 2 ≤ c2cd (len j) f t) :
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j f)) 1| := by
  have hgd2 : c2gd (γ j f) (γ j t) ≤ r :=
    le_trans (gd_le_cd hArc j f t hf hf2 ht ht2) (le_trans hcd (by linarith [hδr]))
  have hkb := kap_sq κ δ hδ hk
  have hc0 : 0 ≤ c2cd (len j) f t := by linarith
  have hsq : c2cd (len j) f t ^ 2 ≤ (3 * δ) ^ 2 := by nlinarith [hcd, hc0, hδ]
  have hmul : κ * c2cd (len j) f t ^ 2 ≤ κ * (3 * δ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hκ
  have hk2 : κ * (3 * δ) ^ 2 = 9 * (κ * δ ^ 2) := by ring
  rw [hk2] at hmul
  have hsub := cd_ge_gd_sub hArc j f t hf hf2 ht ht2 (le_trans hcd (by linarith [hδr]))
  have hd : 3 * δ / 16 < c2gd (γ j f) (γ j t) := by
    linarith [hsub, hmul, hkb, hbig]
  have hg : 0 < c2gd (γ j f) (γ j t) := by linarith
  have hlow := side_lower hFrame hκ (arc_inZ hArc j f hf hf2) (arc_inZ hArc j t ht ht2) hgd2
    rfl hg (by have := gd_le_cd hArc j f t hf hf2 ht ht2; linarith [hsm, hcd])
    (by have := gd_le_cd hArc j f t hf hf2 ht ht2; nlinarith [hkk, hcd, this, hκ, hδ])
  nlinarith [hd, hlow]

theorem wrap_pin_bounds {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hwrap : t < s ∨ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ < t)
    (hfaM : δ / 2 < c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t)
    (hfar0 : δ / 2 < c2cd (len j) t s) :
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1| ∧
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j s)) 1| := by
  obtain ⟨hM7, huM, hwrapb, hwrap0, hL2M, h2L, hsL⟩ := m_bounds (len j) δ s hδ hs hs2 hL
  have hMuM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ := by nlinarith
  have hcdM : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤ 3 * δ := by
    rcases hwrap with h | h
    · have hpos : 0 ≤ (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t := by nlinarith
      have habs : |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t| =
          (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t := abs_of_nonneg hpos
      have h1 : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤
          len j - |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t| := by
        show min _ (len j - _) ≤ _
        exact min_le_right _ _
      rw [habs] at h1
      nlinarith [hwrapb]
    · have habs : |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t| =
          t - (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have h1 := cd_le_abs (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t
      rw [habs] at h1
      nlinarith [hwrapb, huM]
  have hcd0 : c2cd (len j) t s ≤ 3 * δ := by
    rcases hwrap with h | h
    · have habs : |t - s| = s - t := by rw [abs_of_nonpos (by linarith)]; ring
      have h1 := cd_le_abs (len j) t s
      rw [habs] at h1
      linarith
    · have habs : |t - s| = t - s := abs_of_nonneg (by linarith)
      have h1 : c2cd (len j) t s ≤ len j - |t - s| := by
        show min _ (len j - _) ≤ _
        exact min_le_right _ _
      rw [habs] at h1
      nlinarith [huM]
  refine ⟨one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t hMuM huM ht ht2 hcdM (by linarith [hfaM]), ?_⟩
  exact one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr s t hs hsL ht ht2
    (by rw [cd_symm (len j) s t]; exact hcd0) (by rw [cd_symm (len j) s t]; linarith [hfar0])
theorem case_far_wrap {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hwrap : t < s ∨ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ < t)
    (hfaM : δ / 2 < c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t)
    (hfar0 : δ / 2 < c2cd (len j) t s)
    (a b : ℝ × ℝ)
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16) :
    a ∈ ctSeam U (γ j) (len j) δ s ∧ b ∈ ctSeam U (γ j) (len j) δ s := by
  obtain ⟨hM7, huM, hwrapb, hwrap0, hL2M, h2L, hsL⟩ := m_bounds (len j) δ s hδ hs hs2 hL
  have hMuM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ := by nlinarith
  have hopp := opp_wrap_pair hArc hFrame hκ j δ hδ hsm hkk hL hδr s t hs hs2 ht ht2
    hwrap hfaM hfar0
  obtain ⟨hbigM, hbig0⟩ := wrap_pin_bounds hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr
    s t hs hs2 ht ht2 hwrap hfaM hfar0
  have hw : γ j t ⬝ᵥ γ j t = 1 := arc_unit hArc hFrame j t ht ht2
  have hunitA : SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ SphereLib.Slepian.toSphere a.1 a.2 = 1 :=
    toSphere_unit a.1 a.2
  have hunitB : SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ SphereLib.Slepian.toSphere b.1 b.2 = 1 :=
    toSphere_unit b.1 b.2
  have hcolM : colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1 ⬝ᵥ
      colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1 = 1 :=
    col_norm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)))
      (frame_SO3 hFrame (arc_inZ hArc j _ hMuM huM)) 1
  have hcol0 : colm (U (γ j s)) 1 ⬝ᵥ colm (U (γ j s)) 1 = 1 :=
    col_norm (U (γ j s)) (frame_SO3 hFrame (arc_inZ hArc j s hs hsL)) 1
  have hbetwA : ctBetween U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)) (γ j s)
      (SphereLib.Slepian.toSphere a.1 a.2) :=
    pin_betw (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)) (γ j s)
      (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) δ hcolM hcol0 hunitA hw hga hopp hbigM hbig0
  have hbetwB : ctBetween U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)) (γ j s)
      (SphereLib.Slepian.toSphere b.1 b.2) :=
    pin_betw (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)) (γ j s)
      (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) δ hcolM hcol0 hunitB hw hgb hopp hbigM hbig0
  have hgm0 : γ j s ⬝ᵥ γ j s = 1 := arc_unit hArc hFrame j s hs hsL
  have hcd2 : c2gd (γ j t) (γ j s) ≤ c2cd (len j) t s := gd_le_cd hArc j t s ht ht2 hs hsL
  have hcore : ∀ (x : Fin 3 → ℝ), x ⬝ᵥ x = 1 → c2gd x (γ j t) < δ / 16 →
      c2gd x (γ j s) < 3 * δ := by
    intro x hx hgd
    have htri := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_loops.mygd_tri
      x (γ j t) (γ j s) hx hw hgm0
    have hstep : c2gd x (γ j s) ≤ c2gd x (γ j t) + c2gd (γ j t) (γ j s) := htri
    rcases hwrap with h | h
    · have habs : |t - s| = s - t := by rw [abs_of_nonpos (by linarith)]; ring
      have h1 := cd_le_abs (len j) t s
      rw [habs] at h1
      nlinarith [hgd, hcd2, hstep, h1]
    · have habs : |t - s| = t - s := abs_of_nonneg (by linarith)
      have h1 : c2cd (len j) t s ≤ len j - |t - s| := by
        show min _ (len j - _) ≤ _
        exact min_le_right _ _
      rw [habs] at h1
      nlinarith [hgd, hcd2, hstep, h1, hwrapb, huM]
  exact ⟨seam_mem' hbetwA (hcore _ hunitA hga), seam_mem' hbetwB (hcore _ hunitB hgb)⟩

theorem case_far_interior {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hfar : ∀ k : ℕ, k ≤ ctM (len j) δ s → δ / 2 < c2cd (len j) (s + (k:ℝ) * δ) t)
    (g : ℕ) (hg : g + 1 ≤ ctM (len j) δ s)
    (hgl : s + (g:ℝ) * δ < t) (hgr : t < s + ((g:ℝ) + 1) * δ)
    (a b : ℝ × ℝ)
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16) :
    a ∈ ctCell U (γ j) δ s g ∧ b ∈ ctCell U (γ j) δ s g := by
  have hsL : s ≤ len j := by linarith
  have hMuM : 0 ≤ s + (g:ℝ) * δ := by nlinarith
  have hg0 : g ≤ ctM (len j) δ s := by linarith
  have hu2 : s + ((g:ℝ) + 1) * δ ≤ len j := by
    have := (wall_time hArc j δ s hδ hs hsL (g + 1) hg).2
    rw [Nat.cast_add_one] at this
    exact this
  have hsub : c2cd (len j) (s + (g:ℝ) * δ) (s + ((g:ℝ) + 1) * δ) = δ := by
    have h := cd_eq_sub (len j) (s + (g:ℝ) * δ) (s + ((g:ℝ) + 1) * δ) hMuM
      (by nlinarith) (by nlinarith)
    rw [h]
    ring
  have hopp := opp_pair hArc hFrame hκ j δ hδ hsm hkk
    (s + (g:ℝ) * δ) (s + ((g:ℝ) + 1) * δ) t hMuM hgl hgr hu2 (by rw [hsub]; ring)
    (by linarith) (by linarith [hδr]) (by nlinarith)
  have hcdL : c2cd (len j) (s + (g:ℝ) * δ) t ≤ 3 * δ := by
    have h := cd_eq_sub (len j) (s + (g:ℝ) * δ) t hMuM (by linarith) (by nlinarith)
    rw [h]
    linarith
  have hcdR : c2cd (len j) (s + ((g:ℝ) + 1) * δ) t ≤ 3 * δ := by
    have h : c2cd (len j) t (s + ((g:ℝ) + 1) * δ) = s + ((g:ℝ) + 1) * δ - t :=
      cd_eq_sub (len j) t (s + ((g:ℝ) + 1) * δ) (by linarith) (by linarith) (by nlinarith)
    rw [cd_symm (len j) (s + ((g:ℝ) + 1) * δ) t, h]
    linarith
  have hpinL := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    (s + (g:ℝ) * δ) t hMuM (by linarith) ht ht2 hcdL (by linarith [hfar g hg0])
  have hpinR := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    (s + ((g:ℝ) + 1) * δ) t (by linarith) hu2 ht ht2 hcdR
    (by have h := hfar (g + 1) hg; rw [Nat.cast_add_one] at h; linarith [h])
  have hw : γ j t ⬝ᵥ γ j t = 1 := arc_unit hArc hFrame j t ht ht2
  have hunitA : SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ SphereLib.Slepian.toSphere a.1 a.2 = 1 :=
    toSphere_unit a.1 a.2
  have hunitB : SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ SphereLib.Slepian.toSphere b.1 b.2 = 1 :=
    toSphere_unit b.1 b.2
  have hcolL : colm (U (γ j (s + (g:ℝ) * δ))) 1 ⬝ᵥ colm (U (γ j (s + (g:ℝ) * δ))) 1 = 1 :=
    col_norm (U (γ j (s + (g:ℝ) * δ)))
      (frame_SO3 hFrame (arc_inZ hArc j _ hMuM (by linarith))) 1
  have hcolR : colm (U (γ j (s + ((g:ℝ) + 1) * δ))) 1 ⬝ᵥ colm (U (γ j (s + ((g:ℝ) + 1) * δ))) 1 = 1 :=
    col_norm (U (γ j (s + ((g:ℝ) + 1) * δ)))
      (frame_SO3 hFrame (arc_inZ hArc j _ (by linarith) hu2)) 1
  have hbetwA := pin_betw (γ j (s + (g:ℝ) * δ)) (γ j (s + ((g:ℝ) + 1) * δ))
    (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) δ hcolL hcolR hunitA hw hga hopp hpinL hpinR
  have hbetwB := pin_betw (γ j (s + (g:ℝ) * δ)) (γ j (s + ((g:ℝ) + 1) * δ))
    (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) δ hcolL hcolR hunitB hw hgb hopp hpinL hpinR
  have hm : 0 ≤ s + (g:ℝ) * δ + δ / 2 ∧ s + (g:ℝ) * δ + δ / 2 ≤ len j :=
    ⟨by nlinarith, by nlinarith⟩
  have hcdm : c2cd (len j) (s + (g:ℝ) * δ + δ / 2) t ≤ 3 * δ / 2 := by
    have h := cd_le_abs (len j) (s + (g:ℝ) * δ + δ / 2) t
    have habs : |s + (g:ℝ) * δ + δ / 2 - t| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [h, habs]
  have hbandA := band_dist hArc hFrame hκ j δ hδ hδ1 hk (s + (g:ℝ) * δ + δ / 2) t
    hm.1 hm.2 ht ht2 hcdm (by
      have h1 := gd_le_cd hArc j (s + (g:ℝ) * δ + δ / 2) t hm.1 hm.2 ht ht2
      have h2 : c2cd (len j) (s + (g:ℝ) * δ + δ / 2) t ≤ r := by nlinarith [hδr]
      exact le_trans h1 h2)
    (SphereLib.Slepian.toSphere a.1 a.2) hunitA hga
  have hbandB := band_dist hArc hFrame hκ j δ hδ hδ1 hk (s + (g:ℝ) * δ + δ / 2) t
    hm.1 hm.2 ht ht2 hcdm (by
      have h1 := gd_le_cd hArc j (s + (g:ℝ) * δ + δ / 2) t hm.1 hm.2 ht ht2
      have h2 : c2cd (len j) (s + (g:ℝ) * δ + δ / 2) t ≤ r := by nlinarith [hδr]
      exact le_trans h1 h2)
    (SphereLib.Slepian.toSphere b.1 b.2) hunitB hgb
  exact ⟨cell_mem' hbetwA hbandA.1 hbandA.2, cell_mem' hbetwB hbandB.1 hbandB.2⟩
theorem pin_signs {δ : ℝ} (p x w : Fin 3 → ℝ) (hp : p ⬝ᵥ p = 1) (hx : x ⬝ᵥ x = 1)
    (hw : w ⬝ᵥ w = 1) (hgd : c2gd x w < δ / 16) (hbig : δ / 16 < |w ⬝ᵥ p|) :
    (0 < x ⬝ᵥ p ↔ 0 < w ⬝ᵥ p) ∧ (x ⬝ᵥ p < 0 ↔ w ⬝ᵥ p < 0) := by
  obtain ⟨h1, h2⟩ := pin_sign p hp x w hx hw hgd hbig
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hh
    exact lt_of_not_ge (fun hn => absurd (h2.mpr hn) (not_le.mpr hh))
  · intro hh
    exact lt_of_not_ge (fun hn => absurd (h2.mp hn) (not_le.mpr hh))
  · intro hh
    exact lt_of_not_ge (fun hn => absurd (h1.mpr hn) (not_le.mpr hh))
  · intro hh
    exact lt_of_not_ge (fun hn => absurd (h1.mp hn) (not_le.mpr hh))

theorem betw_of_signs {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (f f' x : Fin 3 → ℝ)
    (h : (0 < x ⬝ᵥ colm (U f) 1 ∧ x ⬝ᵥ colm (U f') 1 < 0) ∨
      (x ⬝ᵥ colm (U f) 1 < 0 ∧ 0 < x ⬝ᵥ colm (U f') 1)) :
    ctBetween U f f' x := by
  have e1 : ctSide U f x = x ⬝ᵥ colm (U f) 1 := side_eq U f x
  have e2 : ctSide U f' x = x ⬝ᵥ colm (U f') 1 := side_eq U f' x
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [e1]; linarith
    · rw [e2]; exact h2
  · refine Or.inr ⟨?_, ?_⟩
    · rw [e1]; exact h1
    · rw [e2]; linarith

theorem cell_from_band {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : κ * δ ≤ 1 / 100) (hδr : 5 * δ ≤ r)
    (s t : ℝ) (k : ℕ) (p : ℝ × ℝ)
    (hs : 0 ≤ s) (hsL : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hm' : 0 ≤ s + (k:ℝ) * δ + δ / 2) (hm'2 : s + (k:ℝ) * δ + δ / 2 ≤ len j)
    (hcdm : c2cd (len j) (s + (k:ℝ) * δ + δ / 2) t ≤ 3 * δ / 2)
    (hB : ctBetween U (γ j (s + (k:ℝ) * δ)) (γ j (s + ((k:ℝ) + 1) * δ))
      (SphereLib.Slepian.toSphere p.1 p.2))
    (hgd : c2gd (SphereLib.Slepian.toSphere p.1 p.2) (γ j t) < δ / 16) :
    p ∈ ctCell U (γ j) δ s k := by
  have hunit := toSphere_unit p.1 p.2
  have hgd2 : c2gd (γ j (s + (k:ℝ) * δ + δ / 2)) (γ j t) ≤ r :=
    le_trans (gd_le_cd hArc j (s + (k:ℝ) * δ + δ / 2) t hm' hm'2 ht ht2)
      (le_trans hcdm (by linarith [hδr]))
  have hband := band_dist hArc hFrame hκ j δ hδ hδ1 hk (s + (k:ℝ) * δ + δ / 2) t
    hm' hm'2 ht ht2 hcdm hgd2 (SphereLib.Slepian.toSphere p.1 p.2) hunit hgd
  exact cell_mem' hB hband.1 hband.2

theorem seam_from_dist {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (s t : ℝ) (p : ℝ × ℝ)
    (hs : 0 ≤ s) (hsL : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hB : ctBetween U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)) (γ j s)
      (SphereLib.Slepian.toSphere p.1 p.2))
    (hgd : c2gd (SphereLib.Slepian.toSphere p.1 p.2) (γ j t) < δ / 16)
    (hcd : c2cd (len j) t s ≤ 5 * δ / 2) :
    p ∈ ctSeam U (γ j) (len j) δ s := by
  have hunit := toSphere_unit p.1 p.2
  have hw : γ j t ⬝ᵥ γ j t = 1 := arc_unit hArc hFrame j t ht ht2
  have hgm0 : γ j s ⬝ᵥ γ j s = 1 := arc_unit hArc hFrame j s hs hsL
  have htri := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_loops.mygd_tri
    (SphereLib.Slepian.toSphere p.1 p.2) (γ j t) (γ j s) hunit hw hgm0
  have hstep : c2gd (SphereLib.Slepian.toSphere p.1 p.2) (γ j s) ≤
      c2gd (SphereLib.Slepian.toSphere p.1 p.2) (γ j t) + c2gd (γ j t) (γ j s) := htri
  have hcd2 : c2gd (γ j t) (γ j s) ≤ c2cd (len j) t s := gd_le_cd hArc j t s ht ht2 hs hsL
  have hdist : c2gd (SphereLib.Slepian.toSphere p.1 p.2) (γ j s) < 3 * δ := by
    linarith [hstep, hgd, hcd2, hcd]
  exact seam_mem' hB hdist

theorem flip_prod {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (f x y : Fin 3 → ℝ)
    (h : ctSide U f x * ctSide U f y ≤ 0) :
    x ⬝ᵥ colm (U f) 1 * (y ⬝ᵥ colm (U f) 1) ≤ 0 := by
  have e1 : ctSide U f x = x ⬝ᵥ colm (U f) 1 := side_eq U f x
  have e2 : ctSide U f y = y ⬝ᵥ colm (U f) 1 := side_eq U f y
  rw [e1, e2] at h
  exact h
theorem cast_m1 (m : ℕ) (hm : 1 ≤ m) : ((m - 1 : ℕ) : ℝ) + 1 = (m:ℝ) := by
  rw [Nat.cast_sub hm]
  push_cast
  ring

theorem cast_p1 (m : ℕ) : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := Nat.cast_add_one m

theorem near_int_htu {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hL : 8 * δ ≤ len j)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (m : ℕ) (hm : 1 ≤ m) (hmM : m + 1 ≤ ctM (len j) δ s)
    (hne : c2cd (len j) (s + (m:ℝ) * δ) t ≤ δ / 2) :
    |t - (s + (m:ℝ) * δ)| ≤ δ / 2 := by
  have hsL : s ≤ len j := by linarith
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hu2 : s + (m:ℝ) * δ ≤ len j - δ := by
    have h := (wall_time hArc j δ s hδ hs hsL (m + 1) hmM).2
    rw [Nat.cast_add_one] at h
    nlinarith
  have hu1 : δ ≤ s + (m:ℝ) * δ := by nlinarith
  by_contra hc
  have hgt : δ / 2 < |t - (s + (m:ℝ) * δ)| := lt_of_not_ge hc
  have hmin : c2cd (len j) (s + (m:ℝ) * δ) t =
      min |(s + (m:ℝ) * δ) - t| (len j - |(s + (m:ℝ) * δ) - t|) := rfl
  rw [hmin, abs_sub_comm] at hne
  have hA := min_le_iff.1 hne
  have hB : len j - |t - (s + (m:ℝ) * δ)| ≤ δ / 2 := hA.resolve_left (by linarith)
  have hub : |t - (s + (m:ℝ) * δ)| ≤ len j - δ := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  nlinarith
theorem near_int_data {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (m : ℕ) (hm : 1 ≤ m) (hmM : m + 1 ≤ ctM (len j) δ s)
    (hne : c2cd (len j) (s + (m:ℝ) * δ) t ≤ δ / 2) :
    (γ j t ⬝ᵥ colm (U (γ j (s + ((m - 1 : ℕ) : ℝ) * δ))) 1) *
      (γ j t ⬝ᵥ colm (U (γ j (s + ((m + 1 : ℕ) : ℝ) * δ))) 1) < 0 ∧
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j (s + ((m - 1 : ℕ) : ℝ) * δ))) 1| ∧
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j (s + ((m + 1 : ℕ) : ℝ) * δ))) 1| := by
  have hsL : s ≤ len j := by linarith
  have hA1 : s + ((m - 1 : ℕ) : ℝ) * δ = s + (m:ℝ) * δ - δ := by
    have : ((m - 1 : ℕ) : ℝ) = (m:ℝ) - 1 := by linarith [cast_m1 m hm]
    rw [this]; ring
  have hA2 : s + ((m + 1 : ℕ) : ℝ) * δ = s + (m:ℝ) * δ + δ := by
    rw [cast_p1 m]; ring
  have htu := near_int_htu hArc j δ hδ hL s t hs hs2 ht ht2 m hm hmM hne
  have htu' : -(δ / 2) ≤ t - (s + (m:ℝ) * δ) ∧ t - (s + (m:ℝ) * δ) ≤ δ / 2 := abs_le.1 htu
  have hum1 : 0 ≤ s + ((m - 1 : ℕ) : ℝ) * δ ∧ s + ((m - 1 : ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (m - 1) (by omega)
  have hup1 : 0 ≤ s + ((m + 1 : ℕ) : ℝ) * δ ∧ s + ((m + 1 : ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (m + 1) hmM
  have hgapm : c2cd (len j) (s + ((m - 1 : ℕ) : ℝ) * δ) (s + ((m + 1 : ℕ) : ℝ) * δ) =
      s + ((m + 1 : ℕ) : ℝ) * δ - (s + ((m - 1 : ℕ) : ℝ) * δ) :=
    cd_eq_sub (len j) (s + ((m - 1 : ℕ) : ℝ) * δ) (s + ((m + 1 : ℕ) : ℝ) * δ)
      hum1.1 (by linarith [hA1, hA2]) (by linarith [hA1, hA2, hL])
  have hopp := opp_pair hArc hFrame hκ j δ hδ hsm hkk
    (s + ((m - 1 : ℕ) : ℝ) * δ) (s + ((m + 1 : ℕ) : ℝ) * δ) t hum1.1
    (by linarith [hA1, htu']) (by linarith [hA2, htu']) hup1.2 hgapm
    (by linarith [hA1, hA2]) (by linarith [hA1, hA2, hδr]) (by linarith [hA1, hA2, hL])
  have hcdL : c2cd (len j) (s + ((m - 1 : ℕ) : ℝ) * δ) t ≤ 3 * δ :=
    le_trans (cd_le_abs (len j) _ _)
      (abs_le.2 ⟨by linarith [hA1, htu'], by linarith [hA1, htu']⟩)
  have hcdR : c2cd (len j) (s + ((m + 1 : ℕ) : ℝ) * δ) t ≤ 3 * δ :=
    le_trans (cd_le_abs (len j) _ _)
      (abs_le.2 ⟨by linarith [hA2, htu'], by linarith [hA2, htu']⟩)
  have habs1 : |t - (s + ((m - 1 : ℕ) : ℝ) * δ)| ≤ 3 * δ / 2 :=
    abs_le.2 ⟨by linarith [hA1, htu'], by linarith [hA1, htu']⟩
  have habs2 : |t - (s + ((m + 1 : ℕ) : ℝ) * δ)| ≤ 3 * δ / 2 :=
    abs_le.2 ⟨by linarith [hA2, htu'], by linarith [hA2, htu']⟩
  have hpinL := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    (s + ((m - 1 : ℕ) : ℝ) * δ) t hum1.1 hum1.2 ht ht2 hcdL
    (by
      have hmin : c2cd (len j) (s + ((m - 1 : ℕ) : ℝ) * δ) t =
          min |(s + ((m - 1 : ℕ) : ℝ) * δ) - t| (len j - |(s + ((m - 1 : ℕ) : ℝ) * δ) - t|) := rfl
      rw [hmin]
      refine le_min ?_ ?_
      · rw [abs_sub_comm]
        exact le_trans (by linarith [hA1, htu'] : (δ:ℝ) / 2 ≤ t - (s + ((m - 1 : ℕ) : ℝ) * δ))
          (le_abs_self _)
      · rw [abs_sub_comm]; linarith [habs1])
  have hpinR := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    (s + ((m + 1 : ℕ) : ℝ) * δ) t hup1.1 hup1.2 ht ht2 hcdR
    (by
      have hmin : c2cd (len j) (s + ((m + 1 : ℕ) : ℝ) * δ) t =
          min |(s + ((m + 1 : ℕ) : ℝ) * δ) - t| (len j - |(s + ((m + 1 : ℕ) : ℝ) * δ) - t|) := rfl
      rw [hmin]
      refine le_min ?_ ?_
      · exact le_trans
          (by linarith [hA2, htu'] : (δ:ℝ) / 2 ≤ (s + ((m + 1 : ℕ) : ℝ) * δ) - t)
          (le_abs_self _)
      · rw [abs_sub_comm]; linarith [habs2])
  exact ⟨hopp, hpinL, hpinR⟩

theorem case_near_interior {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (m : ℕ) (hm : 1 ≤ m) (hmM : m + 1 ≤ ctM (len j) δ s)
    (hne : c2cd (len j) (s + (m:ℝ) * δ) t ≤ δ / 2)
    (a b : ℝ × ℝ)
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16) :
    (∃ k : ℕ, k ≤ ctM (len j) δ s ∧
        ctSide U (γ j (s + (k:ℝ) * δ)) (SphereLib.Slepian.toSphere a.1 a.2) *
        ctSide U (γ j (s + (k:ℝ) * δ)) (SphereLib.Slepian.toSphere b.1 b.2) ≤ 0 ∧
        c2cd (len j) (s + (k:ℝ) * δ) t ≤ 3 * δ)
    ∨ (∃ k : ℕ, k < ctM (len j) δ s ∧ a ∈ ctCell U (γ j) δ s k ∧ b ∈ ctCell U (γ j) δ s k) := by
  obtain ⟨hopp, hpinL, hpinR⟩ := near_int_data hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr
    s t hs hs2 ht ht2 m hm hmM hne
  have hsL : s ≤ len j := by linarith
  have e1 := cast_m1 m hm
  have e2 := cast_p1 m
  have htu := near_int_htu hArc j δ hδ hL s t hs hs2 ht ht2 m hm hmM hne
  have htu' : -(δ / 2) ≤ t - (s + (m:ℝ) * δ) ∧ t - (s + (m:ℝ) * δ) ≤ δ / 2 := abs_le.1 htu
  have hA1 : s + ((m - 1 : ℕ) : ℝ) * δ = s + (m:ℝ) * δ - δ := by
    have : ((m - 1 : ℕ) : ℝ) = (m:ℝ) - 1 := by linarith [e1]
    rw [this]; ring
  have hA2 : s + ((m + 1 : ℕ) : ℝ) * δ = s + (m:ℝ) * δ + δ := by
    rw [e2]; ring
  have hcdm : c2cd (len j) (s + (m:ℝ) * δ + δ / 2) t ≤ 3 * δ / 2 :=
    le_trans (cd_le_abs (len j) _ _) (abs_le.2 ⟨by linarith [htu'], by linarith [htu']⟩)
  have hcdm1 : c2cd (len j) (s + ((m - 1 : ℕ) : ℝ) * δ + δ / 2) t ≤ 3 * δ / 2 :=
    le_trans (cd_le_abs (len j) _ _) (abs_le.2 ⟨by linarith [hA1, htu'], by linarith [hA1, htu']⟩)
  have hum1 : 0 ≤ s + ((m - 1 : ℕ) : ℝ) * δ ∧ s + ((m - 1 : ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (m - 1) (by omega)
  have hupm : 0 ≤ s + (m:ℝ) * δ ∧ s + (m:ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL m (by linarith [hmM])
  have hup1 : 0 ≤ s + ((m + 1 : ℕ) : ℝ) * δ ∧ s + ((m + 1 : ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (m + 1) hmM
  have hcolL : colm (U (γ j (s + ((m - 1 : ℕ) : ℝ) * δ))) 1 ⬝ᵥ
      colm (U (γ j (s + ((m - 1 : ℕ) : ℝ) * δ))) 1 = 1 :=
    col_norm _ (frame_SO3 hFrame (arc_inZ hArc j _ hum1.1 hum1.2)) 1
  have hcolM : colm (U (γ j (s + (m:ℝ) * δ))) 1 ⬝ᵥ colm (U (γ j (s + (m:ℝ) * δ))) 1 = 1 :=
    col_norm _ (frame_SO3 hFrame (arc_inZ hArc j _ hupm.1 hupm.2)) 1
  have hcolR : colm (U (γ j (s + ((m + 1 : ℕ) : ℝ) * δ))) 1 ⬝ᵥ
      colm (U (γ j (s + ((m + 1 : ℕ) : ℝ) * δ))) 1 = 1 :=
    col_norm _ (frame_SO3 hFrame (arc_inZ hArc j _ hup1.1 hup1.2)) 1
  have hw : γ j t ⬝ᵥ γ j t = 1 := arc_unit hArc hFrame j t ht ht2
  have hunitA : SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ SphereLib.Slepian.toSphere a.1 a.2 = 1 :=
    toSphere_unit a.1 a.2
  have hunitB : SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ SphereLib.Slepian.toSphere b.1 b.2 = 1 :=
    toSphere_unit b.1 b.2
  have hmk : ∀ (k : ℕ) (hkq : k + 1 ≤ ctM (len j) δ s)
      (hkc : c2cd (len j) (s + (k:ℝ) * δ + δ / 2) t ≤ 3 * δ / 2)
      (hBA : ctBetween U (γ j (s + (k:ℝ) * δ)) (γ j (s + ((k:ℝ) + 1) * δ))
        (SphereLib.Slepian.toSphere a.1 a.2))
      (hBB : ctBetween U (γ j (s + (k:ℝ) * δ)) (γ j (s + ((k:ℝ) + 1) * δ))
        (SphereLib.Slepian.toSphere b.1 b.2)),
      ∃ q : ℕ, q < ctM (len j) δ s ∧ a ∈ ctCell U (γ j) δ s q ∧ b ∈ ctCell U (γ j) δ s q := by
    intro k hkq hkc hBA hBB
    have hm' : 0 ≤ s + (k:ℝ) * δ + δ / 2 ∧ s + (k:ℝ) * δ + δ / 2 ≤ len j := by
      have h1 := (wall_time hArc j δ s hδ hs hsL k (by linarith)).1
      have h2 := (wall_time hArc j δ s hδ hs hsL (k + 1) hkq).2
      rw [Nat.cast_add_one] at h2
      exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨k, by linarith [hkq],
      cell_from_band hArc hFrame hκ j δ hδ hδ1 hk hδr s t k a hs hsL ht ht2 hm'.1 hm'.2 hkc hBA hga,
      cell_from_band hArc hFrame hκ j δ hδ hδ1 hk hδr s t k b hs hsL ht ht2 hm'.1 hm'.2 hkc hBB hgb⟩
  by_cases hflip : ctSide U (γ j (s + (m:ℝ) * δ)) (SphereLib.Slepian.toSphere a.1 a.2) *
      ctSide U (γ j (s + (m:ℝ) * δ)) (SphereLib.Slepian.toSphere b.1 b.2) ≤ 0
  · exact Or.inl ⟨m, by linarith [hmM], hflip, by linarith [hne]⟩
  · have hh : 0 < (SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ colm (U (γ j (s + (m:ℝ) * δ))) 1) *
        (SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ colm (U (γ j (s + (m:ℝ) * δ))) 1) := by
      have eA : ctSide U (γ j (s + (m:ℝ) * δ)) (SphereLib.Slepian.toSphere a.1 a.2) =
          SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ colm (U (γ j (s + (m:ℝ) * δ))) 1 := side_eq _ _ _
      have eB : ctSide U (γ j (s + (m:ℝ) * δ)) (SphereLib.Slepian.toSphere b.1 b.2) =
          SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ colm (U (γ j (s + (m:ℝ) * δ))) 1 := side_eq _ _ _
      rw [eA, eB] at hflip
      exact lt_of_not_ge hflip
    have psA1 := pin_signs (colm (U (γ j (s + ((m - 1 : ℕ) : ℝ) * δ))) 1)
      (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) hcolL hunitA hw hga hpinL
    have psA2 := pin_signs (colm (U (γ j (s + ((m + 1 : ℕ) : ℝ) * δ))) 1)
      (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) hcolR hunitA hw hga hpinR
    have psB1 := pin_signs (colm (U (γ j (s + ((m - 1 : ℕ) : ℝ) * δ))) 1)
      (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) hcolL hunitB hw hgb hpinL
    have psB2 := pin_signs (colm (U (γ j (s + ((m + 1 : ℕ) : ℝ) * δ))) 1)
      (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) hcolR hunitB hw hgb hpinR
    rcases mul_neg_iff.1 hopp with ⟨hwo1, hwo2⟩ | ⟨hwo1, hwo2⟩
    · rcases mul_pos_iff.1 hh with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · refine Or.inr (hmk m hmM hcdm ?_ ?_)
        · rw [← Nat.cast_add_one]; exact betw_of_signs _ _ _ (Or.inl ⟨ha0, psA2.2.2 hwo2⟩)
        · rw [← Nat.cast_add_one]; exact betw_of_signs _ _ _ (Or.inl ⟨hb0, psB2.2.2 hwo2⟩)
      · refine Or.inr (hmk (m - 1) (by omega) hcdm1 ?_ ?_)
        · rw [e1]; exact betw_of_signs _ _ _ (Or.inl ⟨psA1.1.2 hwo1, ha0⟩)
        · rw [e1]; exact betw_of_signs _ _ _ (Or.inl ⟨psB1.1.2 hwo1, hb0⟩)
    · rcases mul_pos_iff.1 hh with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · refine Or.inr (hmk (m - 1) (by omega) hcdm1 ?_ ?_)
        · rw [e1]; exact betw_of_signs _ _ _ (Or.inr ⟨psA1.2.2 hwo1, ha0⟩)
        · rw [e1]; exact betw_of_signs _ _ _ (Or.inr ⟨psB1.2.2 hwo1, hb0⟩)
      · refine Or.inr (hmk m hmM hcdm ?_ ?_)
        · rw [← Nat.cast_add_one]; exact betw_of_signs _ _ _ (Or.inr ⟨ha0, psA2.1.2 hwo2⟩)
        · rw [← Nat.cast_add_one]; exact betw_of_signs _ _ _ (Or.inr ⟨hb0, psB2.1.2 hwo2⟩)
theorem both_cell {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : κ * δ ≤ 1 / 100) (hδr : 5 * δ ≤ r)
    (s t : ℝ) (k : ℕ) (a b : ℝ × ℝ)
    (hs : 0 ≤ s) (hsL : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hkq : k + 1 ≤ ctM (len j) δ s)
    (hkc : c2cd (len j) (s + (k:ℝ) * δ + δ / 2) t ≤ 3 * δ / 2)
    (hBA : ctBetween U (γ j (s + (k:ℝ) * δ)) (γ j (s + ((k:ℝ) + 1) * δ))
      (SphereLib.Slepian.toSphere a.1 a.2))
    (hBB : ctBetween U (γ j (s + (k:ℝ) * δ)) (γ j (s + ((k:ℝ) + 1) * δ))
      (SphereLib.Slepian.toSphere b.1 b.2))
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16) :
    a ∈ ctCell U (γ j) δ s k ∧ b ∈ ctCell U (γ j) δ s k := by
  have hm' : 0 ≤ s + (k:ℝ) * δ + δ / 2 ∧ s + (k:ℝ) * δ + δ / 2 ≤ len j := by
    have h1 := (wall_time hArc j δ s hδ hs hsL k (by linarith)).1
    have h2 := (wall_time hArc j δ s hδ hs hsL (k + 1) hkq).2
    rw [Nat.cast_add_one] at h2
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨cell_from_band hArc hFrame hκ j δ hδ hδ1 hk hδr s t k a hs hsL ht ht2
      hm'.1 hm'.2 hkc hBA hga,
    cell_from_band hArc hFrame hκ j δ hδ hδ1 hk hδr s t k b hs hsL ht ht2
      hm'.1 hm'.2 hkc hBB hgb⟩

theorem both_seam {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (s t : ℝ) (a b : ℝ × ℝ)
    (hs : 0 ≤ s) (hsL : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hBA : ctBetween U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)) (γ j s)
      (SphereLib.Slepian.toSphere a.1 a.2))
    (hBB : ctBetween U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)) (γ j s)
      (SphereLib.Slepian.toSphere b.1 b.2))
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16)
    (hcd : c2cd (len j) t s ≤ 5 * δ / 2) :
    a ∈ ctSeam U (γ j) (len j) δ s ∧ b ∈ ctSeam U (γ j) (len j) δ s :=
  ⟨seam_from_dist hArc hFrame j δ hδ hδ1 s t a hs hsL ht ht2 hBA hga hcd,
    seam_from_dist hArc hFrame j δ hδ hδ1 s t b hs hsL ht ht2 hBB hgb hcd⟩
theorem piece_cell0 {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : κ * δ ≤ 1 / 100) (hδr : 5 * δ ≤ r)
    (s t : ℝ) (a b : ℝ × ℝ)
    (hs : 0 ≤ s) (hs2 : s < δ) (hsL : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j) (hL : 8 * δ ≤ len j)
    (hM : 1 ≤ ctM (len j) δ s)
    (hkc : c2cd (len j) (s + δ / 2) t ≤ 3 * δ / 2)
    (hBA : ctBetween U (γ j s) (γ j (s + δ)) (SphereLib.Slepian.toSphere a.1 a.2))
    (hBB : ctBetween U (γ j s) (γ j (s + δ)) (SphereLib.Slepian.toSphere b.1 b.2))
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16) :
    ∃ k : ℕ, k < ctM (len j) δ s ∧ a ∈ ctCell U (γ j) δ s k ∧ b ∈ ctCell U (γ j) δ s k := by
  have ez0 : s + ((0:ℕ) : ℝ) * δ = s := by push_cast; ring
  have ez1 : s + (((0:ℕ) : ℝ) + 1) * δ = s + δ := by push_cast; ring
  refine ⟨0, by exact Nat.succ_le_iff.mp hM, ?_, ?_⟩
  · refine cell_from_band hArc hFrame hκ j δ hδ hδ1 hk hδr s t 0 a hs hsL ht ht2 ?_ ?_ ?_ ?_ hga
    · rw [ez0]; nlinarith
    · rw [ez0]; nlinarith [hL, hs2]
    · rw [ez0]; exact hkc
    · rw [ez0, ez1]; exact hBA
  · refine cell_from_band hArc hFrame hκ j δ hδ hδ1 hk hδr s t 0 b hs hsL ht ht2 ?_ ?_ ?_ ?_ hgb
    · rw [ez0]; nlinarith
    · rw [ez0]; nlinarith [hL, hs2]
    · rw [ez0]; exact hkc
    · rw [ez0, ez1]; exact hBB

theorem piece_cellM1 {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : κ * δ ≤ 1 / 100) (hδr : 5 * δ ≤ r)
    (s t : ℝ) (a b : ℝ × ℝ)
    (hs : 0 ≤ s) (hsL : s ≤ len j) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hM7 : 7 ≤ ctM (len j) δ s) (huM : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j)
    (hkc : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2) t ≤ 3 * δ / 2)
    (hBA : ctBetween U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))
      (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)) (SphereLib.Slepian.toSphere a.1 a.2))
    (hBB : ctBetween U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))
      (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)) (SphereLib.Slepian.toSphere b.1 b.2))
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16) :
    ∃ k : ℕ, k < ctM (len j) δ s ∧ a ∈ ctCell U (γ j) δ s k ∧ b ∈ ctCell U (γ j) δ s k := by
  have hM1b : s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ = s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ := by
    have h : ((ctM (len j) δ s - 1 : ℕ) : ℝ) = ((ctM (len j) δ s:ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ctM (len j) δ s)]
      push_cast
      ring
    rw [h]; ring
  have e1 := cast_m1 (ctM (len j) δ s) (by omega : 1 ≤ ctM (len j) δ s)
  refine ⟨ctM (len j) δ s - 1, by omega, ?_, ?_⟩
  · refine cell_from_band hArc hFrame hκ j δ hδ hδ1 hk hδr s t (ctM (len j) δ s - 1) a
      hs hsL ht ht2 ?_ ?_ ?_ ?_ hga
    · nlinarith [hM1b, huM]
    · nlinarith [hM1b, huM]
    · have h : c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ + δ / 2) t =
          c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2) t := by
        rw [hM1b]; ring
      rw [h]; exact hkc
    · rw [e1]; exact hBA
  · refine cell_from_band hArc hFrame hκ j δ hδ hδ1 hk hδr s t (ctM (len j) δ s - 1) b
      hs hsL ht ht2 ?_ ?_ ?_ ?_ hgb
    · nlinarith [hM1b, huM]
    · nlinarith [hM1b, huM]
    · have h : c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ + δ / 2) t =
          c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2) t := by
        rw [hM1b]; ring
      rw [h]; exact hkc
    · rw [e1]; exact hBB

theorem bdry_alpha_data {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hM7 : 7 ≤ ctM (len j) δ s) (huM : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j)
    (hwrapb : len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ < 2 * δ)
    (hwrap0 : 0 ≤ len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ)
    (hb0 : c2cd (len j) s t ≤ δ / 2) (hbM : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤ δ / 2) :
    (γ j t ⬝ᵥ colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1) *
      (γ j t ⬝ᵥ colm (U (γ j (s + δ))) 1) < 0 ∧
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1| ∧
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j (s + δ))) 1| ∧
    c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t ≤ 3 * δ ∧
    δ / 2 ≤ c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t ∧
    c2cd (len j) (s + δ) t ≤ 3 * δ ∧
    δ / 2 ≤ c2cd (len j) (s + δ) t ∧
    c2cd (len j) (s + δ / 2) t ≤ 3 * δ / 2 ∧
    c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2) t ≤ 3 * δ / 2 ∧
    c2cd (len j) t s ≤ 5 * δ / 2 ∧
    (t ≤ s + δ ∨ s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ≤ t) := by
  have hsL : s ≤ len j := by linarith
  have hM7r : (7:ℝ) ≤ ((ctM (len j) δ s:ℕ) : ℝ) := by exact_mod_cast hM7
  have hMδ : 7 * δ ≤ ((ctM (len j) δ s:ℕ) : ℝ) * δ := by nlinarith [hM7r, hδ]
  have hM1b : s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ = s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ := by
    have h : ((ctM (len j) δ s - 1 : ℕ) : ℝ) = ((ctM (len j) δ s:ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ctM (len j) δ s)]
      push_cast
      ring
    rw [h]; ring
  have hum1 : 0 ≤ s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s - 1) (by omega)
  have hupM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s) (Nat.le_refl _)
  have hu1 : 0 ≤ s + δ ∧ s + δ ≤ len j := ⟨by nlinarith, by nlinarith [hL]⟩
  have huc1 : 0 ≤ s + δ / 2 ∧ s + δ / 2 ≤ len j := ⟨by nlinarith, by nlinarith [hL]⟩
  have hucM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2 ∧
      s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2 ≤ len j := ⟨by nlinarith, by linarith [hupM.2]⟩
  have hMlo : len j - s - δ < ((ctM (len j) δ s:ℕ) : ℝ) * δ := by
    have hfloor : (len j - s) / δ < ((ctM (len j) δ s:ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have := mul_lt_mul_of_pos_right hfloor hδ
    have he : (len j - s) / δ * δ = len j - s := by field_simp [ne_of_gt hδ]
    rw [he] at this
    linarith
  have hcd_a : c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) = δ := by
    have h := cd_eq_sub (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) hum1.1 (by linarith [hM1b, hMδ])
      (by linarith [hM1b, hL])
    rw [h]; linarith [hM1b]
  have hcd_b : c2cd (len j) s (s + δ) = δ := by
    have h := cd_eq_sub (len j) s (s + δ) hs (by linarith) (by linarith [hL])
    rw [h]; ring
  have hcd_c : c2cd (len j) s (s + δ / 2) = δ / 2 := by
    have h := cd_eq_sub (len j) s (s + δ / 2) hs (by linarith) (by linarith [hL])
    rw [h]; ring
  have hcd_d : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) = δ / 2 := by
    have h := cd_eq_sub (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) hucM.1 (by linarith) (by linarith [hL])
    rw [h]; ring
  have hcdM1 : c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t ≤ 3 * δ := by
    have h := cd_tri (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t hum1.1 hum1.2 hupM.1 hupM.2 ht ht2
    linarith [hcd_a, hbM]
  have hlowM1 : δ / 2 ≤ c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t := by
    have h := cd_tri (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) hum1.1 hum1.2 ht ht2 hupM.1 hupM.2
    rw [cd_symm (len j) t (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)] at h
    linarith [hcd_a, hbM]
  have hcd1 : c2cd (len j) (s + δ) t ≤ 3 * δ := by
    have h := cd_tri (len j) (s + δ) s t hu1.1 hu1.2 hs hsL ht ht2
    rw [cd_symm (len j) (s + δ) s] at h
    linarith [hcd_b, hb0]
  have hlow1 : δ / 2 ≤ c2cd (len j) (s + δ) t := by
    have h := cd_tri (len j) (s + δ) t s hu1.1 hu1.2 ht ht2 hs hsL
    rw [cd_symm (len j) (s + δ) s, cd_symm (len j) t s] at h
    linarith [hcd_b, hb0]
  have hcdc1 : c2cd (len j) (s + δ / 2) t ≤ 3 * δ / 2 := by
    have h := cd_tri (len j) (s + δ / 2) s t huc1.1 huc1.2 hs hsL ht ht2
    rw [cd_symm (len j) (s + δ / 2) s] at h
    linarith [hcd_c, hb0]
  have hcdcM : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2) t ≤ 3 * δ / 2 := by
    have h := cd_tri (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t hucM.1 hucM.2 hupM.1 hupM.2 ht ht2
    linarith [hcd_d, hbM]
  have hbet : t ≤ s + δ ∨ s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ≤ t := by
    by_contra hc
    push_neg at hc
    have h1 : δ / 2 < c2cd (len j) s t := by
      have habs : |s - t| = t - s := by rw [abs_of_nonpos (by linarith)]; ring
      have hmin : c2cd (len j) s t = min |s - t| (len j - |s - t|) := rfl
      rw [hmin, habs]
      refine lt_min ?_ ?_
      · linarith
      · linarith [hM1b, hMδ, hwrap0]
    have h2 : δ / 2 < c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t := by
      have hpos : 0 ≤ (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t := by linarith [hM1b]
      have habs : |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t| = (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t :=
        abs_of_nonneg hpos
      have hmin : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t =
          min |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t|
            (len j - |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t|) := rfl
      rw [hmin, habs]
      refine lt_min ?_ ?_
      · linarith [hM1b, hMδ]
      · linarith [hwrap0]
    linarith [hb0, hbM, h1, h2]
  have hgapm : c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) (s + δ) =
      len j - ((s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) - (s + δ)) := by
    rw [cd_symm (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) (s + δ)]
    refine cd_eq_wrap (len j) (s + δ) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ)
      (by linarith) (by linarith [hM1b, hMδ]) ?_ ?_
    · linarith [hM1b, hMlo, hL]
    · linarith [hM1b, hupM.2]
  have hopp := opp_pair_wrap hArc hFrame hκ j δ hδ hsm hkk
    (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) (s + δ) t (by linarith)
    (by linarith [hM1b, hMδ, hδ]) (by linarith [hM1b, hupM.2]) ht ht2 hbet
    (by linarith [hlowM1, hδ]) (by rw [cd_symm (len j) t (s + δ)]; linarith [hlow1, hδ])
    (by linarith [hM1b, hwrapb, hwrap0])
    (by linarith [hs2, hδ])
    (by exact hgapm)
    (by linarith [hM1b, hwrapb, hwrap0])
    (by linarith [hM1b, hwrapb, hwrap0, hδr])
    (by linarith [hM1b, hwrapb, hwrap0, hL])
  have hpinM1 := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t hum1.1 hum1.2 ht ht2 hcdM1 hlowM1
  have hpin1 := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    (s + δ) t hu1.1 hu1.2 ht ht2 hcd1 hlow1
  refine ⟨hopp, hpinM1, hpin1, hcdM1, hlowM1, hcd1, hlow1, hcdc1, hcdcM,
    by rw [cd_symm (len j) t s]; linarith, hbet⟩

theorem bdry_alpha {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hM7 : 7 ≤ ctM (len j) δ s) (huM : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j)
    (hwrapb : len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ < 2 * δ)
    (hwrap0 : 0 ≤ len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ)
    (hb0 : c2cd (len j) s t ≤ δ / 2) (hbM : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤ δ / 2)
    (a b : ℝ × ℝ)
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16)
    (nc0 : 0 < (SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ colm (U (γ j s)) 1) *
      (SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ colm (U (γ j s)) 1))
    (ncM : 0 < (SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ
        colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1) *
      (SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ
        colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1)) :
    (∃ k : ℕ, k < ctM (len j) δ s ∧ a ∈ ctCell U (γ j) δ s k ∧ b ∈ ctCell U (γ j) δ s k)
      ∨ (a ∈ ctSeam U (γ j) (len j) δ s ∧ b ∈ ctSeam U (γ j) (len j) δ s) := by
  obtain ⟨hopp, hpinM1, hpin1, hcdM1, hlowM1, hcd1, hlow1, hcdc1, hcdcM, hcds, hbet⟩ :=
    bdry_alpha_data hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr s t hs hs2 ht ht2
      hM7 huM hwrapb hwrap0 hb0 hbM
  have hsL : s ≤ len j := by linarith
  have hM1b : s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ = s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ := by
    have h : ((ctM (len j) δ s - 1 : ℕ) : ℝ) = ((ctM (len j) δ s:ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ctM (len j) δ s)]
      push_cast
      ring
    rw [h]; ring
  have hum1 : 0 ≤ s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s - 1) (by omega)
  have hupM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s) (Nat.le_refl _)
  have hu1 : 0 ≤ s + δ ∧ s + δ ≤ len j := ⟨by nlinarith, by nlinarith [hL]⟩
  have hw : γ j t ⬝ᵥ γ j t = 1 := arc_unit hArc hFrame j t ht ht2
  have hunitA : SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ SphereLib.Slepian.toSphere a.1 a.2 = 1 :=
    toSphere_unit a.1 a.2
  have hunitB : SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ SphereLib.Slepian.toSphere b.1 b.2 = 1 :=
    toSphere_unit b.1 b.2
  have hcolM1 : colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1 ⬝ᵥ
      colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1 = 1 :=
    col_norm _ (frame_SO3 hFrame (arc_inZ hArc j _ hum1.1 hum1.2)) 1
  have hcol1 : colm (U (γ j (s + δ))) 1 ⬝ᵥ colm (U (γ j (s + δ))) 1 = 1 :=
    col_norm _ (frame_SO3 hFrame (arc_inZ hArc j _ hu1.1 hu1.2)) 1
  have psM1A := pin_signs (colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1)
    (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) hcolM1 hunitA hw hga hpinM1
  have ps1A := pin_signs (colm (U (γ j (s + δ))) 1)
    (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) hcol1 hunitA hw hga hpin1
  have psM1B := pin_signs (colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1)
    (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) hcolM1 hunitB hw hgb hpinM1
  have ps1B := pin_signs (colm (U (γ j (s + δ))) 1)
    (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) hcol1 hunitB hw hgb hpin1
  have hpos0 := mul_pos_iff.1 nc0
  have hposM := mul_pos_iff.1 ncM
  rcases mul_neg_iff.1 hopp with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
  · rcases hpos0 with ⟨ca0, cb0⟩ | ⟨ca0, cb0⟩ <;> rcases hposM with ⟨caM, cbM⟩ | ⟨caM, cbM⟩
    · left
      exact piece_cell0 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hs2 hsL ht ht2 hL
        (by omega) hcdc1
        (betw_of_signs _ _ _ (Or.inl ⟨ca0, ps1A.2.2 hw2⟩))
        (betw_of_signs _ _ _ (Or.inl ⟨cb0, ps1B.2.2 hw2⟩)) hga hgb
    · left
      exact piece_cell0 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hs2 hsL ht ht2 hL
        (by omega) hcdc1
        (betw_of_signs _ _ _ (Or.inl ⟨ca0, ps1A.2.2 hw2⟩))
        (betw_of_signs _ _ _ (Or.inl ⟨cb0, ps1B.2.2 hw2⟩)) hga hgb
    · right
      exact both_seam hArc hFrame j δ hδ hδ1 s t a b hs hsL ht ht2
        (betw_of_signs _ _ _ (Or.inl ⟨caM, ca0⟩))
        (betw_of_signs _ _ _ (Or.inl ⟨cbM, cb0⟩)) hga hgb hcds
    · left
      exact piece_cellM1 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hsL ht ht2 hM7 huM hcdcM
        (betw_of_signs _ _ _ (Or.inl ⟨psM1A.1.2 hw1, caM⟩))
        (betw_of_signs _ _ _ (Or.inl ⟨psM1B.1.2 hw1, cbM⟩)) hga hgb
  · rcases hpos0 with ⟨ca0, cb0⟩ | ⟨ca0, cb0⟩ <;> rcases hposM with ⟨caM, cbM⟩ | ⟨caM, cbM⟩
    · left
      exact piece_cellM1 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hsL ht ht2 hM7 huM hcdcM
        (betw_of_signs _ _ _ (Or.inr ⟨psM1A.2.2 hw1, caM⟩))
        (betw_of_signs _ _ _ (Or.inr ⟨psM1B.2.2 hw1, cbM⟩)) hga hgb
    · right
      exact both_seam hArc hFrame j δ hδ hδ1 s t a b hs hsL ht ht2
        (betw_of_signs _ _ _ (Or.inr ⟨caM, ca0⟩))
        (betw_of_signs _ _ _ (Or.inr ⟨cbM, cb0⟩)) hga hgb hcds
    · left
      exact piece_cell0 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hs2 hsL ht ht2 hL
        (by omega) hcdc1
        (betw_of_signs _ _ _ (Or.inr ⟨ca0, ps1A.1.2 hw2⟩))
        (betw_of_signs _ _ _ (Or.inr ⟨cb0, ps1B.1.2 hw2⟩)) hga hgb
    · left
      exact piece_cell0 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hs2 hsL ht ht2 hL
        (by omega) hcdc1
        (betw_of_signs _ _ _ (Or.inr ⟨ca0, ps1A.1.2 hw2⟩))
        (betw_of_signs _ _ _ (Or.inr ⟨cb0, ps1B.1.2 hw2⟩)) hga hgb

theorem bdry_beta_data {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hM7 : 7 ≤ ctM (len j) δ s) (huM : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j)
    (hwrapb : len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ < 2 * δ)
    (hwrap0 : 0 ≤ len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ)
    (hb0 : c2cd (len j) s t ≤ δ / 2) (hfarM : δ / 2 < c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t) :
    (γ j t ⬝ᵥ colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1) *
      (γ j t ⬝ᵥ colm (U (γ j (s + δ))) 1) < 0 ∧
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1| ∧
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j (s + δ))) 1| ∧
    δ / 2 ≤ c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ∧
    c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤ 3 * δ ∧
    c2cd (len j) (s + δ / 2) t ≤ 3 * δ / 2 ∧
    c2cd (len j) t s ≤ 5 * δ / 2 ∧
    (t ≤ s + δ ∨ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ t) := by
  have hsL : s ≤ len j := by linarith
  have hM7r : (7:ℝ) ≤ ((ctM (len j) δ s:ℕ) : ℝ) := by exact_mod_cast hM7
  have hMδ : 7 * δ ≤ ((ctM (len j) δ s:ℕ) : ℝ) * δ := by nlinarith [hM7r, hδ]
  have hupM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s) (Nat.le_refl _)
  have hu1 : 0 ≤ s + δ ∧ s + δ ≤ len j := ⟨by nlinarith, by nlinarith [hL]⟩
  have huc1 : 0 ≤ s + δ / 2 ∧ s + δ / 2 ≤ len j := ⟨by nlinarith, by nlinarith [hL, hs2]⟩
  have hcd_b : c2cd (len j) s (s + δ) = δ := by
    have h := cd_eq_sub (len j) s (s + δ) hs (by linarith) (by linarith [hL])
    rw [h]; ring
  have hcd_c : c2cd (len j) s (s + δ / 2) = δ / 2 := by
    have h := cd_eq_sub (len j) s (s + δ / 2) hs (by linarith) (by linarith [hL])
    rw [h]; ring
  have hcd1 : c2cd (len j) (s + δ) t ≤ 3 * δ := by
    have h := cd_tri (len j) (s + δ) s t hu1.1 hu1.2 hs hsL ht ht2
    rw [cd_symm (len j) (s + δ) s] at h
    linarith [hcd_b, hb0]
  have hlow1 : δ / 2 ≤ c2cd (len j) (s + δ) t := by
    have h := cd_tri (len j) (s + δ) t s hu1.1 hu1.2 ht ht2 hs hsL
    rw [cd_symm (len j) (s + δ) s, cd_symm (len j) t s] at h
    linarith [hcd_b, hb0]
  have hcdc1 : c2cd (len j) (s + δ / 2) t ≤ 3 * δ / 2 := by
    have h := cd_tri (len j) (s + δ / 2) s t huc1.1 huc1.2 hs hsL ht ht2
    rw [cd_symm (len j) (s + δ / 2) s] at h
    linarith [hcd_c, hb0]
  have hcdM : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤ 3 * δ := by
    refine min_le_iff.2 ?_
    have hmin0 : c2cd (len j) s t = min |s - t| (len j - |s - t|) := rfl
    have hsp : |s - t| = |t - s| := abs_sub_comm s t
    rw [hmin0, hsp] at hb0
    rcases min_le_iff.1 hb0 with h | h
    · have h' := abs_le.1 h
      right
      rw [abs_of_nonneg (by linarith only [h', hMδ] :
        (0:ℝ) ≤ (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t)]
      linarith only [hwrapb, h']
    · have h' : len j - δ / 2 ≤ |t - s| := by linarith only [h]
      rcases le_total 0 (t - s) with hp | hp
      · have habs : |t - s| = t - s := abs_of_nonneg hp
        rw [habs] at h'
        left
        rcases le_or_gt t (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) with ht' | ht'
        · rw [abs_of_nonneg (by linarith only [ht'] :
            (0:ℝ) ≤ (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t)]
          linarith only [hupM.2, h', hs, hδ]
        · rw [abs_of_nonpos (by linarith only [ht'] :
            (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t ≤ 0)]
          linarith only [ht2, hwrapb, hs, hδ]
      · have habs : |t - s| = s - t := by rw [abs_of_nonpos hp]; ring
        rw [habs] at h'
        left
        linarith only [h', hp, ht, hL, hs2, hδ]
  have hlowM : δ / 2 ≤ c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t := le_of_lt hfarM
  have hbet : t ≤ s + δ ∨ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ t := by
    by_contra hc
    have hc' : s + δ < t ∧ t < s + ((ctM (len j) δ s:ℕ) : ℝ) * δ := by
      have hnot := not_or.mp hc
      exact ⟨lt_of_not_ge hnot.1, lt_of_not_ge hnot.2⟩
    have habs : |s - t| = t - s := by rw [abs_of_nonpos (by linarith only [hc', hδ])]; ring
    have hmin : c2cd (len j) s t = min |s - t| (len j - |s - t|) := rfl
    have h1 : s + len j - δ / 2 ≤ t := by
      rw [hmin, habs] at hb0
      have hA : ¬(t - s ≤ δ / 2) := by linarith only [hc', hδ]
      have hb0' := (min_le_iff.1 hb0).resolve_left hA
      linarith only [hb0']
    have habs2 : |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t| =
        (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t := abs_of_nonneg (by linarith only [hc'])
    have h4 := cd_le_abs (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t
    rw [habs2] at h4
    linarith only [h1, h4, hfarM, huM, hs]
  have hgapm : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) (s + δ) =
      len j - ((s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - (s + δ)) := by
    rw [cd_symm (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) (s + δ)]
    refine cd_eq_wrap (len j) (s + δ) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)
      (by linarith) (by linarith [hMδ]) ?_ ?_
    · have hMlo : len j - s - δ < ((ctM (len j) δ s:ℕ) : ℝ) * δ := by
        have hfloor : (len j - s) / δ < ((ctM (len j) δ s:ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
        have := mul_lt_mul_of_pos_right hfloor hδ
        have he : (len j - s) / δ * δ = len j - s := by field_simp [ne_of_gt hδ]
        rw [he] at this
        linarith
      linarith [hMlo, hL]
    · linarith [hupM.2]
  have hopp := opp_pair_wrap hArc hFrame hκ j δ hδ hsm hkk
    (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) (s + δ) t (by linarith)
    (by linarith [hMδ]) (by linarith [hupM.2]) ht ht2 hbet
    (by linarith [hlowM, hδ]) (by rw [cd_symm (len j) t (s + δ)]; linarith [hlow1, hδ])
    (by linarith [hwrapb, hwrap0])
    (by linarith [hs2, hδ])
    (by exact hgapm)
    (by linarith [hwrapb, hwrap0])
    (by linarith [hwrapb, hwrap0, hδr])
    (by linarith [hwrapb, hwrap0, hL])
  have hpinM := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t hupM.1 hupM.2 ht ht2 hcdM hlowM
  have hpin1 := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    (s + δ) t hu1.1 hu1.2 ht ht2 hcd1 hlow1
  refine ⟨hopp, hpinM, hpin1, hlowM, hcdM, hcdc1, by rw [cd_symm (len j) t s]; linarith, hbet⟩

theorem bdry_beta {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hM7 : 7 ≤ ctM (len j) δ s) (huM : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j)
    (hwrapb : len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ < 2 * δ)
    (hwrap0 : 0 ≤ len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ)
    (hb0 : c2cd (len j) s t ≤ δ / 2) (hfarM : δ / 2 < c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t)
    (a b : ℝ × ℝ)
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16)
    (nc0 : 0 < (SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ colm (U (γ j s)) 1) *
      (SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ colm (U (γ j s)) 1))
    (ncM : 0 < (SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ
        colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1) *
      (SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ
        colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1)) :
    (∃ k : ℕ, k < ctM (len j) δ s ∧ a ∈ ctCell U (γ j) δ s k ∧ b ∈ ctCell U (γ j) δ s k)
      ∨ (a ∈ ctSeam U (γ j) (len j) δ s ∧ b ∈ ctSeam U (γ j) (len j) δ s) := by
  obtain ⟨hopp, hpinM, hpin1, hlowM, hcdM, hcdc1, hcds, hbet⟩ := bdry_beta_data hArc hFrame hκ j δ
    hδ hδ1 hsm hkk hk hL hδr s t hs hs2 ht ht2 hM7 huM hwrapb hwrap0 hb0 hfarM
  have hsL : s ≤ len j := by linarith
  have hupM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s) (Nat.le_refl _)
  have hu1 : 0 ≤ s + δ ∧ s + δ ≤ len j := ⟨by nlinarith, by nlinarith [hL]⟩
  have hw : γ j t ⬝ᵥ γ j t = 1 := arc_unit hArc hFrame j t ht ht2
  have hunitA : SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ SphereLib.Slepian.toSphere a.1 a.2 = 1 :=
    toSphere_unit a.1 a.2
  have hunitB : SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ SphereLib.Slepian.toSphere b.1 b.2 = 1 :=
    toSphere_unit b.1 b.2
  have hcolM : colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1 ⬝ᵥ
      colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1 = 1 :=
    col_norm _ (frame_SO3 hFrame (arc_inZ hArc j _ hupM.1 hupM.2)) 1
  have hcol1 : colm (U (γ j (s + δ))) 1 ⬝ᵥ colm (U (γ j (s + δ))) 1 = 1 :=
    col_norm _ (frame_SO3 hFrame (arc_inZ hArc j _ hu1.1 hu1.2)) 1
  have psMA := pin_signs (colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1)
    (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) hcolM hunitA hw hga hpinM
  have ps1A := pin_signs (colm (U (γ j (s + δ))) 1)
    (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) hcol1 hunitA hw hga hpin1
  have psMB := pin_signs (colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1)
    (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) hcolM hunitB hw hgb hpinM
  have ps1B := pin_signs (colm (U (γ j (s + δ))) 1)
    (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) hcol1 hunitB hw hgb hpin1
  have hpos0 := mul_pos_iff.1 nc0
  rcases mul_neg_iff.1 hopp with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
  · rcases hpos0 with ⟨ca0, cb0⟩ | ⟨ca0, cb0⟩
    · left
      exact piece_cell0 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hs2 hsL ht ht2 hL
        (by omega) hcdc1
        (betw_of_signs _ _ _ (Or.inl ⟨ca0, ps1A.2.2 hw2⟩))
        (betw_of_signs _ _ _ (Or.inl ⟨cb0, ps1B.2.2 hw2⟩)) hga hgb
    · right
      exact both_seam hArc hFrame j δ hδ hδ1 s t a b hs hsL ht ht2
        (betw_of_signs _ _ _ (Or.inl ⟨psMA.1.2 hw1, ca0⟩))
        (betw_of_signs _ _ _ (Or.inl ⟨psMB.1.2 hw1, cb0⟩)) hga hgb hcds
  · rcases hpos0 with ⟨ca0, cb0⟩ | ⟨ca0, cb0⟩
    · right
      exact both_seam hArc hFrame j δ hδ hδ1 s t a b hs hsL ht ht2
        (betw_of_signs _ _ _ (Or.inr ⟨psMA.2.2 hw1, ca0⟩))
        (betw_of_signs _ _ _ (Or.inr ⟨psMB.2.2 hw1, cb0⟩)) hga hgb hcds
    · left
      exact piece_cell0 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hs2 hsL ht ht2 hL
        (by omega) hcdc1
        (betw_of_signs _ _ _ (Or.inr ⟨ca0, ps1A.1.2 hw2⟩))
        (betw_of_signs _ _ _ (Or.inr ⟨cb0, ps1B.1.2 hw2⟩)) hga hgb

theorem bdry_gamma_data {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hM7 : 7 ≤ ctM (len j) δ s) (huM : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j)
    (hwrapb : len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ < 2 * δ)
    (hwrap0 : 0 ≤ len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ)
    (hbM : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤ δ / 2)
    (hfar0 : δ / 2 < c2cd (len j) s t) :
    (γ j t ⬝ᵥ colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1) *
      (γ j t ⬝ᵥ colm (U (γ j s)) 1) < 0 ∧
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1| ∧
    δ / 16 < |γ j t ⬝ᵥ colm (U (γ j s)) 1| ∧
    δ / 2 ≤ c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t ∧
    c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t ≤ 3 * δ ∧
    δ / 2 ≤ c2cd (len j) s t ∧
    c2cd (len j) s t ≤ 5 * δ / 2 ∧
    c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2) t ≤ 3 * δ / 2 ∧
    c2cd (len j) t s ≤ 5 * δ / 2 ∧
    (t ≤ s ∨ s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ≤ t) := by
  have hsL : s ≤ len j := by linarith
  have hM7r : (7:ℝ) ≤ ((ctM (len j) δ s:ℕ) : ℝ) := by exact_mod_cast hM7
  have hMδ : 7 * δ ≤ ((ctM (len j) δ s:ℕ) : ℝ) * δ := by nlinarith [hM7r, hδ]
  have hM1b : s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ = s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ := by
    have h : ((ctM (len j) δ s - 1 : ℕ) : ℝ) = ((ctM (len j) δ s:ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ctM (len j) δ s)]
      push_cast
      ring
    rw [h]; ring
  have hum1 : 0 ≤ s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s - 1) (by omega)
  have hupM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s) (Nat.le_refl _)
  have hucM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2 ∧
      s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2 ≤ len j := ⟨by nlinarith, by linarith [hupM.2]⟩
  have hcd_a : c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) = δ := by
    have h := cd_eq_sub (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) hum1.1 (by linarith [hM1b, hMδ])
      (by linarith [hM1b, hL])
    rw [h]; linarith [hM1b]
  have hcd_d : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) = δ / 2 := by
    have h := cd_eq_sub (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) hucM.1 (by linarith) (by linarith [hL])
    rw [h]; ring
  have hcdM1 : c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t ≤ 3 * δ := by
    have h := cd_tri (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t hum1.1 hum1.2 hupM.1 hupM.2 ht ht2
    linarith [hcd_a, hbM]
  have hlowM1 : δ / 2 ≤ c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t := by
    have h := cd_tri (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) hum1.1 hum1.2 ht ht2 hupM.1 hupM.2
    rw [cd_symm (len j) t (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)] at h
    linarith [hcd_a, hbM]
  have hcd0 : c2cd (len j) s t ≤ 5 * δ / 2 := by
    have hmin : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t =
        min |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t|
          (len j - |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t|) := rfl
    rw [hmin] at hbM
    rcases min_le_iff.1 hbM with h | h
    · have h' := abs_le.1 h
      refine le_trans (min_le_right _ _) ?_
      rw [abs_sub_comm s t]
      rw [abs_of_nonneg (by linarith only [h', hMδ, hs2, hδ] : (0:ℝ) ≤ t - s)]
      linarith only [h', hwrapb, hs, hδ]
    · have h' : len j - δ / 2 ≤ |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t| := by linarith only [h]
      refine le_trans (min_le_left _ _) ?_
      refine abs_le.2 ⟨?_, ?_⟩
      · rcases le_total 0 ((s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t) with hp | hp
        · rw [abs_of_nonneg hp] at h'
          linarith only [h', hupM.2, hs, hδ]
        · rw [abs_of_nonpos hp] at h'
          linarith only [h', hMδ, ht2, hδ, hs]
      · rcases le_total 0 ((s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t) with hp | hp
        · rw [abs_of_nonneg hp] at h'
          linarith only [h', hupM.2, hs2, ht, hδ]
        · rw [abs_of_nonpos hp] at h'
          linarith only [h', hMδ, ht2, hδ, hs]
  have hlow0 : δ / 2 ≤ c2cd (len j) s t := le_of_lt hfar0
  have hcdcM : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2) t ≤ 3 * δ / 2 := by
    have h := cd_tri (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ / 2)
      (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t hucM.1 hucM.2 hupM.1 hupM.2 ht ht2
    linarith [hcd_d, hbM]
  have hbet : t ≤ s ∨ s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ≤ t := by
    by_contra hc
    have hc' : s < t ∧ t < s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ := by
      have hnot := not_or.mp hc
      exact ⟨lt_of_not_ge hnot.1, lt_of_not_ge hnot.2⟩
    have hmin0 : c2cd (len j) s t = min |s - t| (len j - |s - t|) := rfl
    have habs0 : |s - t| = t - s := by rw [abs_of_nonpos (by linarith only [hc', hδ])]; ring
    rw [hmin0, habs0] at hfar0
    have h1 : δ / 2 < t - s := (lt_min_iff.1 hfar0).1
    have hminM : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t =
        min |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t|
          (len j - |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t|) := rfl
    have habsM : |(s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t| = (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - t :=
      abs_of_nonneg (by linarith only [hc', hM1b, hδ])
    rw [hminM, habsM] at hbM
    rcases min_le_iff.1 hbM with h3 | h4
    · linarith only [h3, hc', hM1b, hδ]
    · linarith only [h4, h1, hupM.2, hs]
  have hgapm : c2cd (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) s =
      len j - ((s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) - s) := by
    rw [cd_symm (len j) (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) s]
    refine cd_eq_wrap (len j) s (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ)
      (by linarith) (by linarith [hM1b, hMδ]) ?_ ?_
    · have hMlo : len j - s - δ < ((ctM (len j) δ s:ℕ) : ℝ) * δ := by
        have hfloor : (len j - s) / δ < ((ctM (len j) δ s:ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
        have := mul_lt_mul_of_pos_right hfloor hδ
        have he : (len j - s) / δ * δ = len j - s := by field_simp [ne_of_gt hδ]
        rw [he] at this
        linarith
      linarith [hMlo, hL]
    · linarith [hM1b, hupM.2]
  have hopp := opp_pair_wrap hArc hFrame hκ j δ hδ hsm hkk
    (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) s t (by linarith)
    (by linarith [hM1b, hMδ]) (by linarith [hM1b, hupM.2]) ht ht2 hbet
    (by linarith [hlowM1, hδ]) (by rw [cd_symm (len j) t s]; linarith [hlow0, hδ])
    (by linarith [hM1b, hwrapb, hwrap0])
    (by linarith [hs2, hδ])
    (by exact hgapm)
    (by linarith [hM1b, hwrapb, hwrap0])
    (by linarith [hM1b, hwrapb, hwrap0, hδr])
    (by linarith [hM1b, hwrapb, hwrap0, hL])
  have hpinM1 := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ) t hum1.1 hum1.2 ht ht2 hcdM1 hlowM1
  have hpin0 := one_pin hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hδr
    s t hs hsL ht ht2 (by linarith [hcd0]) hlow0
  refine ⟨hopp, hpinM1, hpin0, hlowM1, hcdM1, hlow0, hcd0, hcdcM,
    by rw [cd_symm (len j) t s]; linarith [hcd0], hbet⟩

theorem bdry_gamma {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hM7 : 7 ≤ ctM (len j) δ s) (huM : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j)
    (hwrapb : len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ < 2 * δ)
    (hwrap0 : 0 ≤ len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ)
    (hbM : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤ δ / 2)
    (hfar0 : δ / 2 < c2cd (len j) s t)
    (a b : ℝ × ℝ)
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16)
    (nc0 : 0 < (SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ colm (U (γ j s)) 1) *
      (SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ colm (U (γ j s)) 1))
    (ncM : 0 < (SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ
        colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1) *
      (SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ
        colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1)) :
    (∃ k : ℕ, k < ctM (len j) δ s ∧ a ∈ ctCell U (γ j) δ s k ∧ b ∈ ctCell U (γ j) δ s k)
      ∨ (a ∈ ctSeam U (γ j) (len j) δ s ∧ b ∈ ctSeam U (γ j) (len j) δ s) := by
  obtain ⟨hopp, hpinM1, hpin0, hlowM1, hcdM1, hlow0, hcd0, hcdcM, hcds, hbet⟩ :=
    bdry_gamma_data hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr s t hs hs2 ht ht2
      hM7 huM hwrapb hwrap0 hbM hfar0
  have hsL : s ≤ len j := by linarith
  have hM1b : s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ = s + ((ctM (len j) δ s:ℕ) : ℝ) * δ - δ := by
    have h : ((ctM (len j) δ s - 1 : ℕ) : ℝ) = ((ctM (len j) δ s:ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ctM (len j) δ s)]
      push_cast
      ring
    rw [h]; ring
  have hum1 : 0 ≤ s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s - 1) (by omega)
  have hupM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s) (Nat.le_refl _)
  have hw : γ j t ⬝ᵥ γ j t = 1 := arc_unit hArc hFrame j t ht ht2
  have hunitA : SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ SphereLib.Slepian.toSphere a.1 a.2 = 1 :=
    toSphere_unit a.1 a.2
  have hunitB : SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ SphereLib.Slepian.toSphere b.1 b.2 = 1 :=
    toSphere_unit b.1 b.2
  have hcolM1 : colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1 ⬝ᵥ
      colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1 = 1 :=
    col_norm _ (frame_SO3 hFrame (arc_inZ hArc j _ hum1.1 hum1.2)) 1
  have hcol0 : colm (U (γ j s)) 1 ⬝ᵥ colm (U (γ j s)) 1 = 1 :=
    col_norm _ (frame_SO3 hFrame (arc_inZ hArc j s hs hsL)) 1
  have psM1A := pin_signs (colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1)
    (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) hcolM1 hunitA hw hga hpinM1
  have ps0A := pin_signs (colm (U (γ j s)) 1)
    (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) hcol0 hunitA hw hga hpin0
  have psM1B := pin_signs (colm (U (γ j (s + ((ctM (len j) δ s - 1 : ℕ) : ℝ) * δ))) 1)
    (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) hcolM1 hunitB hw hgb hpinM1
  have ps0B := pin_signs (colm (U (γ j s)) 1)
    (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) hcol0 hunitB hw hgb hpin0
  have hposM := mul_pos_iff.1 ncM
  rcases mul_neg_iff.1 hopp with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
  · rcases hposM with ⟨caM, cbM⟩ | ⟨caM, cbM⟩
    · right
      exact both_seam hArc hFrame j δ hδ hδ1 s t a b hs hsL ht ht2
        (betw_of_signs _ _ _ (Or.inl ⟨caM, ps0A.2.2 hw2⟩))
        (betw_of_signs _ _ _ (Or.inl ⟨cbM, ps0B.2.2 hw2⟩)) hga hgb hcds
    · left
      exact piece_cellM1 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hsL ht ht2 hM7 huM hcdcM
        (betw_of_signs _ _ _ (Or.inl ⟨psM1A.1.2 hw1, caM⟩))
        (betw_of_signs _ _ _ (Or.inl ⟨psM1B.1.2 hw1, cbM⟩)) hga hgb
  · rcases hposM with ⟨caM, cbM⟩ | ⟨caM, cbM⟩
    · left
      exact piece_cellM1 hArc hFrame hκ j δ hδ hδ1 hk hδr s t a b hs hsL ht ht2 hM7 huM hcdcM
        (betw_of_signs _ _ _ (Or.inr ⟨psM1A.2.2 hw1, caM⟩))
        (betw_of_signs _ _ _ (Or.inr ⟨psM1B.2.2 hw1, cbM⟩)) hga hgb
    · right
      exact both_seam hArc hFrame j δ hδ hδ1 s t a b hs hsL ht ht2
        (betw_of_signs _ _ _ (Or.inr ⟨caM, ps0A.1.2 hw2⟩))
        (betw_of_signs _ _ _ (Or.inr ⟨cbM, ps0B.1.2 hw2⟩)) hga hgb hcds

theorem case_near_boundary {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (hM7 : 7 ≤ ctM (len j) δ s) (huM : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j)
    (hwrapb : len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ < 2 * δ)
    (hwrap0 : 0 ≤ len j - ((ctM (len j) δ s:ℕ) : ℝ) * δ)
    (hb : c2cd (len j) s t ≤ δ / 2 ∨ c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤ δ / 2)
    (a b : ℝ × ℝ)
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16) :
    (∃ k : ℕ, k ≤ ctM (len j) δ s ∧
        ctSide U (γ j (s + (k:ℝ) * δ)) (SphereLib.Slepian.toSphere a.1 a.2) *
        ctSide U (γ j (s + (k:ℝ) * δ)) (SphereLib.Slepian.toSphere b.1 b.2) ≤ 0 ∧
        c2cd (len j) (s + (k:ℝ) * δ) t ≤ 3 * δ)
    ∨ (∃ k : ℕ, k < ctM (len j) δ s ∧ a ∈ ctCell U (γ j) δ s k ∧ b ∈ ctCell U (γ j) δ s k)
    ∨ (a ∈ ctSeam U (γ j) (len j) δ s ∧ b ∈ ctSeam U (γ j) (len j) δ s) := by
  have hsL : s ≤ len j := by linarith
  have ez0 : s + ((0:ℕ) : ℝ) * δ = s := by push_cast; ring
  have hupM : 0 ≤ s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ∧
      s + ((ctM (len j) δ s:ℕ) : ℝ) * δ ≤ len j :=
    wall_time hArc j δ s hδ hs hsL (ctM (len j) δ s) (Nat.le_refl _)
  have hcds3 : c2cd (len j) s t ≤ 3 * δ := by
    rcases hb with h | h
    · linarith
    · have htri := cd_tri (len j) s (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t hs hsL hupM.1 hupM.2 ht ht2
      have hsm2 : c2cd (len j) s (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) ≤
          len j - ((s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - s) := by
        show min |s - (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)|
            (len j - |s - (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)|) ≤
          len j - ((s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - s)
        refine le_trans (min_le_right _ _) ?_
        rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
      have hsm3 : c2cd (len j) s (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) ≤ 2 * δ := by
        refine le_trans hsm2 ?_
        nlinarith [hwrapb, hupM.2]
      linarith [htri, hsm3, h]
  have hcdM3 : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t ≤ 3 * δ := by
    rcases hb with h | h
    · have htri := cd_tri (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) s t hupM.1 hupM.2 hs hsL ht ht2
      have hsm2 : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) s ≤
          len j - ((s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - s) := by
        rw [cd_symm (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) s]
        show min |s - (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)|
            (len j - |s - (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ)|) ≤
          len j - ((s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) - s)
        refine le_trans (min_le_right _ _) ?_
        rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
      have hsm3 : c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) s ≤ 2 * δ := by
        refine le_trans hsm2 ?_
        nlinarith [hwrapb, hupM.2]
      linarith [htri, hsm3, h]
    · linarith
  by_cases f0 : ctSide U (γ j s) (SphereLib.Slepian.toSphere a.1 a.2) *
      ctSide U (γ j s) (SphereLib.Slepian.toSphere b.1 b.2) ≤ 0
  · refine Or.inl ⟨0, by omega, ?_⟩
    have e0 : (ctSide U (γ j (s + ((0:ℕ) : ℝ) * δ)) (SphereLib.Slepian.toSphere a.1 a.2) *
        ctSide U (γ j (s + ((0:ℕ) : ℝ) * δ)) (SphereLib.Slepian.toSphere b.1 b.2)) =
        ctSide U (γ j s) (SphereLib.Slepian.toSphere a.1 a.2) *
        ctSide U (γ j s) (SphereLib.Slepian.toSphere b.1 b.2) := by rw [ez0]
    rw [e0]
    exact ⟨f0, by rw [ez0]; exact hcds3⟩
  by_cases fM : ctSide U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))
      (SphereLib.Slepian.toSphere a.1 a.2) *
      ctSide U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))
      (SphereLib.Slepian.toSphere b.1 b.2) ≤ 0
  · refine Or.inl ⟨ctM (len j) δ s, Nat.le_refl _, ?_⟩
    exact ⟨fM, hcdM3⟩
  · have nc0 : 0 < (SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ colm (U (γ j s)) 1) *
        (SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ colm (U (γ j s)) 1) := by
      have eA : ctSide U (γ j s) (SphereLib.Slepian.toSphere a.1 a.2) =
          SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ colm (U (γ j s)) 1 := side_eq _ _ _
      have eB : ctSide U (γ j s) (SphereLib.Slepian.toSphere b.1 b.2) =
          SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ colm (U (γ j s)) 1 := side_eq _ _ _
      rw [eA, eB] at f0
      exact lt_of_not_ge f0
    have ncM : 0 < (SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ
          colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1) *
        (SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ
          colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1) := by
      have eA : ctSide U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))
          (SphereLib.Slepian.toSphere a.1 a.2) =
          SphereLib.Slepian.toSphere a.1 a.2 ⬝ᵥ
            colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1 := side_eq _ _ _
      have eB : ctSide U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))
          (SphereLib.Slepian.toSphere b.1 b.2) =
          SphereLib.Slepian.toSphere b.1 b.2 ⬝ᵥ
            colm (U (γ j (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ))) 1 := side_eq _ _ _
      rw [eA, eB] at fM
      exact lt_of_not_ge fM
    rcases hb with hb0 | hbM
    · by_cases hfarM : δ / 2 < c2cd (len j) (s + ((ctM (len j) δ s:ℕ) : ℝ) * δ) t
      · exact Or.inr (bdry_beta hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr s t hs hs2 ht ht2
          hM7 huM hwrapb hwrap0 hb0 hfarM a b hga hgb nc0 ncM)
      · exact Or.inr (bdry_alpha hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr s t hs hs2 ht ht2
          hM7 huM hwrapb hwrap0 hb0 (le_of_not_gt hfarM) a b hga hgb nc0 ncM)
    · by_cases hfar0 : δ / 2 < c2cd (len j) s t
      · exact Or.inr (bdry_gamma hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr s t hs hs2 ht ht2
          hM7 huM hwrapb hwrap0 hbM hfar0 a b hga hgb nc0 ncM)
      · exact Or.inr (bdry_alpha hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr s t hs hs2 ht ht2
          hM7 huM hwrapb hwrap0 (le_of_not_gt hfar0) hbM a b hga hgb nc0 ncM)

theorem wall_step {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ}
    {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hArc : c2ArcSystem Z P κ r n γ len) (hFrame : c2FrameOK Z U κ r) (hκ : 0 ≤ κ)
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : 12 * δ ≤ Real.pi / 6)
    (hkk : (1 + κ) * (12 * δ) ≤ 1 / 10) (hk : κ * δ ≤ 1 / 100) (hL : 8 * δ ≤ len j)
    (hδr : 5 * δ ≤ r)
    (s t : ℝ) (hs : 0 ≤ s) (hs2 : s < δ) (ht : 0 ≤ t) (ht2 : t ≤ len j)
    (a b : ℝ × ℝ)
    (hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16)
    (hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16) :
    (∃ k : ℕ, k ≤ ctM (len j) δ s ∧
        ctSide U (γ j (s + (k:ℝ) * δ)) (SphereLib.Slepian.toSphere a.1 a.2) *
        ctSide U (γ j (s + (k:ℝ) * δ)) (SphereLib.Slepian.toSphere b.1 b.2) ≤ 0 ∧
        c2cd (len j) (s + (k:ℝ) * δ) t ≤ 3 * δ)
    ∨ (∃ k : ℕ, k < ctM (len j) δ s ∧ a ∈ ctCell U (γ j) δ s k ∧ b ∈ ctCell U (γ j) δ s k)
    ∨ (a ∈ ctSeam U (γ j) (len j) δ s ∧ b ∈ ctSeam U (γ j) (len j) δ s) := by
  obtain ⟨hM7, huM, hwrapb, hwrap0, hL2M, h2L, hsL⟩ := m_bounds (len j) δ s hδ hs hs2 hL
  have ez0 : s + ((0:ℕ) : ℝ) * δ = s := by push_cast; ring
  by_cases hne : ∃ k : ℕ, k ≤ ctM (len j) δ s ∧ c2cd (len j) (s + (k:ℝ) * δ) t ≤ δ / 2
  · obtain ⟨m, hm, hne⟩ := hne
    by_cases hi : 1 ≤ m ∧ m + 1 ≤ ctM (len j) δ s
    · rcases case_near_interior hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr
        s t hs hs2 ht ht2 m hi.1 hi.2 hne a b hga hgb with hF | hC
      · exact Or.inl hF
      · exact Or.inr (Or.inl hC)
    · have hi' : m = 0 ∨ m = ctM (len j) δ s := by
        by_contra hc
        push_neg at hc
        have h1 : 1 ≤ m := by omega
        have h2 : m + 1 ≤ ctM (len j) δ s := by omega
        exact hi ⟨h1, h2⟩
      rcases hi' with hm0 | hmM
      · subst hm0
        exact case_near_boundary hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr
            s t hs hs2 ht ht2 hM7 huM hwrapb hwrap0
            (Or.inl (by rw [← ez0]; exact hne))
            a b hga hgb
      · subst hmM
        exact case_near_boundary hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr
            s t hs hs2 ht ht2 hM7 huM hwrapb hwrap0 (Or.inr hne)
            a b hga hgb
  · have hfar : ∀ k : ℕ, k ≤ ctM (len j) δ s → δ / 2 < c2cd (len j) (s + (k:ℝ) * δ) t := by
      intro k hk
      exact lt_of_not_ge (fun hh => hne ⟨k, hk, hh⟩)
    have hzz : ∀ x : ℝ, c2cd (len j) x x = 0 := by
      intro x
      show min |x - x| (len j - |x - x|) = 0
      rw [sub_self, abs_zero]
      exact min_eq_left (by linarith)
    rcases le_or_gt t s with hts | hts
    · have hts' : t < s := by
        by_contra hc
        have heq : t = s := by linarith
        have := hfar 0 (by omega)
        rw [ez0] at this
        rw [← heq, hzz] at this
        linarith
      exact Or.inr (Or.inr (case_far_wrap hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr
        s t hs hs2 ht ht2 (Or.inl hts')
        (by have := hfar (ctM (len j) δ s) (Nat.le_refl _); linarith)
        (by have := hfar 0 (by omega); rw [ez0, cd_symm (len j) s t] at this; linarith)
        a b hga hgb))
    · have hgq : (0:ℝ) ≤ (t - s) / δ := div_nonneg (by linarith) (le_of_lt hδ)
      have hgle : ((⌊(t - s) / δ⌋₊ : ℕ) : ℝ) ≤ (t - s) / δ := Nat.floor_le hgq
      have hglt : (t - s) / δ < ((⌊(t - s) / δ⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hgmul : ((⌊(t - s) / δ⌋₊ : ℕ) : ℝ) * δ ≤ t - s := by
        have := mul_le_mul_of_nonneg_right hgle (le_of_lt hδ)
        rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
      have hgM : ⌊(t - s) / δ⌋₊ ≤ ctM (len j) δ s := by
        have hq : (0:ℝ) ≤ (len j - s) / δ := div_nonneg (by linarith) (le_of_lt hδ)
        refine (Nat.le_floor_iff hq).2 ?_
        rw [le_div_iff₀ hδ]
        linarith
      have hglt' : t < s + ((⌊(t - s) / δ⌋₊ : ℕ) : ℝ) * δ + δ := by
        have h := mul_lt_mul_of_pos_right hglt hδ
        rw [div_mul_cancel₀ _ (ne_of_gt hδ)] at h
        nlinarith
      by_cases hgM1 : ⌊(t - s) / δ⌋₊ + 1 ≤ ctM (len j) δ s
      · have hgl : s + ((⌊(t - s) / δ⌋₊ : ℕ) : ℝ) * δ < t := by
          by_contra hc
          have heq : t = s + ((⌊(t - s) / δ⌋₊ : ℕ) : ℝ) * δ := by linarith
          have := hfar ⌊(t - s) / δ⌋₊ hgM
          rw [← heq, hzz] at this
          linarith
        exact Or.inr (Or.inl ⟨⌊(t - s) / δ⌋₊, by omega,
          case_far_interior hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr
            s t hs hs2 ht ht2 hfar ⌊(t - s) / δ⌋₊ hgM1 hgl
            (by nlinarith [hglt']) a b hga hgb⟩)
      · have hgM' : ⌊(t - s) / δ⌋₊ = ctM (len j) δ s := by omega
        have hgl : s + ((ctM (len j) δ s:ℕ) : ℝ) * δ < t := by
          by_contra hc
          rw [hgM'] at hgmul
          have heq : t = s + ((ctM (len j) δ s:ℕ) : ℝ) * δ := by linarith
          have := hfar (ctM (len j) δ s) (Nat.le_refl _)
          rw [← heq, hzz] at this
          linarith
        exact Or.inr (Or.inr (case_far_wrap hArc hFrame hκ j δ hδ hδ1 hsm hkk hk hL hδr
          s t hs hs2 ht ht2 (Or.inr hgl)
          (by have := hfar (ctM (len j) δ s) (Nat.le_refl _); linarith)
          (by have := hfar 0 (by omega); rw [ez0, cd_symm (len j) s t] at this; linarith)
          a b hga hgb))

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ)
      (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ →
    c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ,
      ctShiftOK n γ len δ s → ctWallOK Ω Z U κ r n γ len δ s := by
  intro Ω Z P κ r K ρ n γ len U hMeas hκ hr hρ hArc hFrame hMask hSep
  obtain ⟨η, hηpos, hηlen⟩ :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build.ctBuild_pos_lower_bound
      n len hArc.1
  refine ⟨min (min (η / 8) (r / 6)) (1 / (200 * (1 + κ))), ?_, ?_⟩
  · refine lt_min (lt_min ?_ ?_) ?_
    · nlinarith [hηpos]
    · linarith [hr]
    · refine div_pos (by norm_num) ?_
      nlinarith [hκ]
  · intro δ hδ hδτ s hs
    have hτa : δ < min (η / 8) (r / 6) := lt_of_lt_of_le hδτ (min_le_left _ _)
    have hτb' : δ < 1 / (200 * (1 + κ)) := lt_of_lt_of_le hδτ (min_le_right _ _)
    have hτ1 : δ < η / 8 := lt_of_lt_of_le hτa (min_le_left _ _)
    have hτ2 : δ < r / 6 := lt_of_lt_of_le hτa (min_le_right _ _)
    have hkpos : (0:ℝ) < 200 * (1 + κ) := by nlinarith [hκ]
    have hprod : δ * (200 * (1 + κ)) < 1 := (lt_div_iff₀ hkpos).1 hτb'
    have hδ1 : δ ≤ 1 := by nlinarith
    have hδ2 : δ ≤ 1 / 4 := by nlinarith [hprod, hκ, hδ]
    have hsm : 12 * δ ≤ Real.pi / 6 := by nlinarith [Real.two_le_pi]
    have hkk : (1 + κ) * (12 * δ) ≤ 1 / 10 := by nlinarith
    have hk' : κ * δ ≤ 1 / 100 := by nlinarith
    have hδr : 5 * δ ≤ r := by linarith
    intro a b ha hapi hb hbpi haΩ hbΩ hdist hnot
    obtain ⟨z, hz, hz1, hz2⟩ := hSep a b haΩ hbΩ
    obtain ⟨j, t, ht, ht2, heq⟩ := arc_cover hArc hz
    have hga : c2gd (SphereLib.Slepian.toSphere a.1 a.2) (γ j t) < δ / 16 := by
      have h := hz1
      rw [← heq] at h
      linarith [hdist]
    have hgb : c2gd (SphereLib.Slepian.toSphere b.1 b.2) (γ j t) < δ / 16 := by
      have h := hz2
      rw [← heq] at h
      rw [gd_symm (SphereLib.Slepian.toSphere b.1 b.2) (γ j t)]
      linarith [hdist]
    obtain ⟨h0, hsδ, _⟩ := hs j
    have hLj : 8 * δ ≤ len j := by linarith [hηlen j]
    obtain hF | hCS := wall_step hArc hFrame hκ j δ hδ hδ1 hsm hkk hk' hLj hδr
      (s j) t h0 hsδ ht ht2 a b hga hgb
    · obtain ⟨k, hk, hfp, hkcd⟩ := hF
      refine ⟨j, k, γ j t, hk, arc_inZ hArc j t ht ht2, ?_, ?_, ?_, flip_of_prod hfp⟩
      · have h := hz1
        rw [← heq] at h
        linarith [hdist]
      · exact (prox_of_cd hArc hFrame hκ j δ (s j) t hδ h0
          (by linarith [hsδ, hLj, hδ]) ht ht2 k hk hkcd (by linarith [hδr])
          (by linarith [hδ1]) (by nlinarith [hκ, hk'])).1
      · exact (prox_of_cd hArc hFrame hκ j δ (s j) t hδ h0
          (by linarith [hsδ, hLj, hδ]) ht ht2 k hk hkcd (by linarith [hδr])
          (by linarith [hδ1]) (by nlinarith [hκ, hk'])).2
    · rcases hCS with hcell | hseam
      · obtain ⟨k, hk, ha', hb'⟩ := hcell
        exact (hnot (Or.inl ⟨j, k, hk, ha', hb'⟩)).elim
      · exact (hnot (Or.inr ⟨j, hseam⟩)).elim


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_wall
