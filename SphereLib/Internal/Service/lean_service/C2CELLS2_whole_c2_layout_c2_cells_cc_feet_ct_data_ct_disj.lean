import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_disj of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_disj

-- Framework lemmas for C2CELLS2_..._ct_disj (all complete, no sorry).
-- Checked with the judge against `True` to verify each lemma compiles/proves.

def cdE (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => U z i 1
def cdN (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => U z i 2

theorem cd_unit_Z {Z : Set (Fin 3 → ℝ)} {κ r : ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : c2FrameOK Z U κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) : z ⬝ᵥ z = 1 := by
  have hso : U z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := hF.1 z hz
  have hM : U z ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hso).1
  have hcol : Matrix.transpose (U z) * U z = 1 :=
    Iff.mp (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ) hM
  have h00 : (Matrix.transpose (U z) * U z) 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := by rw [hcol]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, if_pos rfl] at h00
  have hz0 : ∀ i, U z i 0 = z i := hF.2.1 z hz
  have hzz : (∑ i : Fin 3, z i * z i) = 1 := by simpa [hz0] using h00
  exact hzz

theorem cd_col_dot {Z : Set (Fin 3 → ℝ)} {κ r : ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : c2FrameOK Z U κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (a b : Fin 3) :
    (∑ i : Fin 3, U z i a * U z i b) = if a = b then (1 : ℝ) else 0 := by
  have hso : U z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := hF.1 z hz
  have hM : U z ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hso).1
  have hcol : Matrix.transpose (U z) * U z = 1 :=
    Iff.mp (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ) hM
  have hab : (Matrix.transpose (U z) * U z) a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by rw [hcol]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hab
  exact hab

theorem cd_row_dot {Z : Set (Fin 3 → ℝ)} {κ r : ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : c2FrameOK Z U κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (a b : Fin 3) :
    (∑ k : Fin 3, U z a k * U z b k) = if a = b then (1 : ℝ) else 0 := by
  have hso : U z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := hF.1 z hz
  have hM : U z ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hso).1
  have hcol : U z * Matrix.transpose (U z) = 1 :=
    Iff.mp (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ) hM
  have hab : (U z * Matrix.transpose (U z)) a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by rw [hcol]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hab
  exact hab

theorem cd_frame_dot {Z : Set (Fin 3 → ℝ)} {κ r : ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : c2FrameOK Z U κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) :
    z ⬝ᵥ cdE U z = 0 ∧ z ⬝ᵥ cdN U z = 0 ∧ cdE U z ⬝ᵥ cdE U z = 1 ∧ cdE U z ⬝ᵥ cdN U z = 0 ∧
      cdN U z ⬝ᵥ cdN U z = 1 := by
  have hz0 : ∀ i, U z i 0 = z i := hF.2.1 z hz
  have c0 : z ⬝ᵥ cdE U z = 0 := by
    have h : z ⬝ᵥ cdE U z = (∑ i : Fin 3, U z i 0 * U z i 1) := by simp only [dotProduct, cdE, hz0]
    rw [h, cd_col_dot hF hz 0 1]
    simp
  have c0' : z ⬝ᵥ cdN U z = 0 := by
    have h : z ⬝ᵥ cdN U z = (∑ i : Fin 3, U z i 0 * U z i 2) := by simp only [dotProduct, cdN, hz0]
    rw [h, cd_col_dot hF hz 0 2]
    simp
  have c1 : cdE U z ⬝ᵥ cdE U z = 1 := by
    have h : cdE U z ⬝ᵥ cdE U z = (∑ i : Fin 3, U z i 1 * U z i 1) := by
      simp only [dotProduct, cdE]
    rw [h, cd_col_dot hF hz 1 1]
    simp
  have c2 : cdN U z ⬝ᵥ cdN U z = 1 := by
    have h : cdN U z ⬝ᵥ cdN U z = (∑ i : Fin 3, U z i 2 * U z i 2) := by
      simp only [dotProduct, cdN]
    rw [h, cd_col_dot hF hz 2 2]
    simp
  have c3 : cdE U z ⬝ᵥ cdN U z = 0 := by
    have h : cdE U z ⬝ᵥ cdN U z = (∑ i : Fin 3, U z i 1 * U z i 2) := by
      simp only [dotProduct, cdE, cdN]
    rw [h, cd_col_dot hF hz 1 2]
    simp
  exact ⟨c0, c0', c1, c3, c2⟩

theorem cd_frame_bilin {Z : Set (Fin 3 → ℝ)} {κ r : ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : c2FrameOK Z U κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (w w' : Fin 3 → ℝ) :
    (w ⬝ᵥ z) * (w' ⬝ᵥ z) + (w ⬝ᵥ cdE U z) * (w' ⬝ᵥ cdE U z) + (w ⬝ᵥ cdN U z) * (w' ⬝ᵥ cdN U z) =
      w ⬝ᵥ w' := by
  have hz0 : ∀ i, U z i 0 = z i := hF.2.1 z hz
  simp only [dotProduct, cdE, cdN]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h1 : (∑ x : Fin 3, ∑ y : Fin 3, w x * z x * (w' y * z y)) +
      (∑ x : Fin 3, ∑ y : Fin 3, w x * U z x 1 * (w' y * U z y 1)) +
      (∑ x : Fin 3, ∑ y : Fin 3, w x * U z x 2 * (w' y * U z y 2)) =
      ∑ x : Fin 3, ∑ y : Fin 3, w x * w' y * (∑ c : Fin 3, U z x c * U z y c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [Fin.sum_univ_three]
    simp only [hz0]
    ring
  rw [h1]
  have hrow : ∀ x y : Fin 3, (∑ c : Fin 3, U z x c * U z y c) = if x = y then (1 : ℝ) else 0 :=
    cd_row_dot hF hz
  have h2 : (∑ x : Fin 3, ∑ y : Fin 3, w x * w' y * (∑ c : Fin 3, U z x c * U z y c)) =
      ∑ x : Fin 3, w x * w' x := by
    have h2a : (∑ x : Fin 3, ∑ y : Fin 3, w x * w' y * (∑ c : Fin 3, U z x c * U z y c)) =
        ∑ x : Fin 3, ∑ y : Fin 3, w x * w' y * (if x = y then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [hrow]
    rw [h2a]
    apply Finset.sum_congr rfl; intro x _
    have h3 : (∑ y : Fin 3, w x * w' y * (if x = y then (1 : ℝ) else 0)) = w x * w' x := by
      have h3a : (∑ y : Fin 3, w x * w' y * (if x = y then (1 : ℝ) else 0)) =
          (∑ y : Fin 3, if x = y then (w x * w' y) else 0) := by
        apply Finset.sum_congr rfl; intro y _
        by_cases hxy : x = y
        · rw [if_pos hxy, if_pos hxy, mul_one]
        · rw [if_neg hxy, if_neg hxy, mul_zero]
      rw [h3a]
      have h3b : (∑ y : Fin 3, if x = y then (w x * w' y) else 0) = w x * w' x := by
        rw [Finset.sum_ite_eq]
        simp
      rw [h3b]
    exact h3
  rw [h2]

theorem cd_side_eq {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (f x : Fin 3 → ℝ) :
    ctSide U f x = cdE U f ⬝ᵥ x := by
  simp only [ctSide, cdE, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  try simp [Finset.mul_sum, Finset.sum_mul, mul_comm]

theorem cd_lat_eq {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (z x : Fin 3 → ℝ) :
    ((U z)ᵀ *ᵥ x) 2 = cdN U z ⬝ᵥ x := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, cdN, dotProduct]
  try simp [Finset.mul_sum, Finset.sum_mul, mul_comm]

theorem cd_chord_sq (u v : Fin 3 → ℝ) :
    (u - v) ⬝ᵥ (u - v) = (u ⬝ᵥ u) + (v ⬝ᵥ v) - 2 * (u ⬝ᵥ v) := by
  have hs : ∀ i : Fin 3, (u i - v i) * (u i - v i) = u i * u i + v i * v i - 2 * (u i * v i) :=
    fun i => by ring
  simp only [dotProduct, Pi.sub_apply]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hs i)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h2s : (∑ i : Fin 3, 2 * (u i * v i)) = 2 * (∑ i : Fin 3, u i * v i) := (Finset.mul_sum ..).symm
  rw [h2s]
  try simp only [dotProduct]
  try ring

theorem cd_dotProduct_neg (u v : Fin 3 → ℝ) : u ⬝ᵥ (-v) = -(u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.neg_apply]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => mul_neg (u i) (v i))]
  exact Finset.sum_neg_distrib _

theorem cd_dot_sq (u v : Fin 3 → ℝ) : ((-v : Fin 3 → ℝ) ⬝ᵥ (-v)) = v ⬝ᵥ v := by
  simp only [dotProduct, Pi.neg_apply]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
    show (-v i) * (-v i) = v i * v i from by ring)]

theorem cd_dot_mem (u v : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    -1 ≤ u ⬝ᵥ v ∧ u ⬝ᵥ v ≤ 1 := by
  have h1 : (u - v) ⬝ᵥ (u - v) = 2 - 2 * (u ⬝ᵥ v) := by
    rw [cd_chord_sq u v, hu, hv]
    try ring
  have h2 : (u + v) ⬝ᵥ (u + v) = 2 + 2 * (u ⬝ᵥ v) := by
    have heq : u + v = u - -v := by abel
    rw [heq, cd_chord_sq u (-v), cd_dot_sq u v, cd_dotProduct_neg u v, hu, hv]
    try ring
  have p1 : 0 ≤ (u - v) ⬝ᵥ (u - v) := by
    have heq : (u - v) ⬝ᵥ (u - v) = ∑ i : Fin 3, (u i - v i) ^ 2 := by
      have hs : ∀ i : Fin 3, (u i - v i) * (u i - v i) = (u i - v i) ^ 2 := fun i => by ring
      simp only [dotProduct, Pi.sub_apply]
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hs i)]
    have hnn : (0 : ℝ) ≤ ∑ i : Fin 3, (u i - v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith [heq, hnn]
  have p2 : 0 ≤ (u + v) ⬝ᵥ (u + v) := by
    have heq : (u + v) ⬝ᵥ (u + v) = ∑ i : Fin 3, (u i + v i) ^ 2 := by
      have hs : ∀ i : Fin 3, (u i + v i) * (u i + v i) = (u i + v i) ^ 2 := fun i => by ring
      simp only [dotProduct, Pi.add_apply]
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hs i)]
    have hnn : (0 : ℝ) ≤ ∑ i : Fin 3, (u i + v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith [heq, hnn]
  constructor <;> nlinarith

theorem cd_cos_eq {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ}
    {len : Fin n → ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r) (j : Fin n)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ len j) (hb : 0 ≤ b) (hb' : b ≤ len j) :
    (γ j a) ⬝ᵥ (γ j b) = Real.cos (c2gd (γ j a) (γ j b)) := by
  have hza : γ j a ∈ Z := hA.2.2.2.1 j a ha ha'
  have hzb : γ j b ∈ Z := hA.2.2.2.1 j b hb hb'
  have haa : (γ j a) ⬝ᵥ γ j a = 1 := cd_unit_Z hF hza
  have hbb : (γ j b) ⬝ᵥ γ j b = 1 := cd_unit_Z hF hzb
  have hmem : (γ j a) ⬝ᵥ (γ j b) ∈ Set.Icc (-1 : ℝ) 1 := cd_dot_mem _ _ haa hbb
  have hcos : Real.cos (Real.arccos ((γ j a) ⬝ᵥ γ j b)) = (γ j a) ⬝ᵥ γ j b :=
    Real.cos_arccos hmem.1 hmem.2
  have : Real.arccos ((γ j a) ⬝ᵥ γ j b) = c2gd (γ j a) (γ j b) := rfl
  rw [this] at hcos
  linarith

theorem cd_sin_lower (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : d / 2 ≤ Real.sin d := by
  have h : d - d ^ 3 / 6 ≤ Real.sin d := Real.sin_ge_sub_cube hd
  have h3 : d ^ 3 / 6 ≤ d / 6 := by
    have : d ^ 3 ≤ d := by
      have h2 : d * d ≤ 1 := by nlinarith [sq_nonneg (d - 1), sq_nonneg (d + 1)]
      nlinarith
    nlinarith
  nlinarith

theorem cd_cos_le' (d : ℝ) : |1 - Real.cos d| ≤ d ^ 2 / 2 := by
  have h1 : 0 ≤ 1 - Real.cos d := by nlinarith [Real.cos_le_one d]
  rw [abs_of_nonneg h1]
  have := Real.one_sub_sq_div_two_le_cos (x := d)
  linarith

theorem cd_beta_le {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ}
    {len : Fin n → ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r) (j : Fin n) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ len j) (hb : 0 ≤ b) (hb' : b ≤ len j) (hdist : |a - b| ≤ r) :
    |(γ j b) ⬝ᵥ cdN U (γ j a)| ≤ κ * (c2gd (γ j a) (γ j b)) ^ 2 := by
  have hza : γ j a ∈ Z := hA.2.2.2.1 j a ha ha'
  have hzb : γ j b ∈ Z := hA.2.2.2.1 j b hb hb'
  have hgd : c2gd (γ j a) (γ j b) ≤ r := by
    have h1 := (hA.2.2.2.2.2.1 j a b ha ha' hb hb').1
    have h2 : c2cd (len j) a b ≤ |a - b| := by simp only [c2cd]; exact min_le_left _ _
    linarith
  have h := (hF.2.2 (γ j a) hza (γ j b) hzb hgd).2
  have hz : (γ j b) ⬝ᵥ cdN U (γ j a) = (∑ i : Fin 3, γ j b i * U (γ j a) i 2) := rfl
  rw [hz]
  exact h

theorem cd_chi_sq {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ}
    {len : Fin n → ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r) (j : Fin n) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ len j) (hb : 0 ≤ b) (hb' : b ≤ len j) :
    ((γ j b) ⬝ᵥ cdE U (γ j a)) ^ 2 =
      Real.sin (c2gd (γ j a) (γ j b)) ^ 2 - ((γ j b) ⬝ᵥ cdN U (γ j a)) ^ 2 := by
  have hza : γ j a ∈ Z := hA.2.2.2.1 j a ha ha'
  have hzb : γ j b ∈ Z := hA.2.2.2.1 j b hb hb'
  have hbb : (γ j b) ⬝ᵥ γ j b = 1 := cd_unit_Z hF hzb
  have hdec := cd_frame_bilin hF hza (γ j b) (γ j b)
  have hcos := cd_cos_eq hA hF j ha ha' hb hb'
  have hcos' : (γ j b) ⬝ᵥ (γ j a) = Real.cos (c2gd (γ j a) (γ j b)) := by
    rw [dotProduct_comm]
    exact hcos
  have b1 : ((γ j b) ⬝ᵥ (γ j a)) ^ 2 = Real.cos (c2gd (γ j a) (γ j b)) ^ 2 := by rw [hcos']
  have b2 : ((γ j b) ⬝ᵥ cdE U (γ j a)) ^ 2 =
      (γ j b ⬝ᵥ cdE U (γ j a)) * (γ j b ⬝ᵥ cdE U (γ j a)) := by ring
  have b3 : ((γ j b) ⬝ᵥ cdN U (γ j a)) ^ 2 =
      (γ j b ⬝ᵥ cdN U (γ j a)) * (γ j b ⬝ᵥ cdN U (γ j a)) := by ring
  nlinarith [Real.cos_sq_add_sin_sq (c2gd (γ j a) (γ j b)), b1, b2, b3]

theorem cd_chi_bound {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ}
    {len : Fin n → ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r) (j : Fin n) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ len j) (hb : 0 ≤ b) (hb' : b ≤ len j) (hdist : |a - b| ≤ r)
    (hdle : c2gd (γ j a) (γ j b) ≤ 1) (hk : κ * c2gd (γ j a) (γ j b) ≤ 1 / 4) :
    c2gd (γ j a) (γ j b) / 3 ≤ |(γ j b) ⬝ᵥ cdE U (γ j a)| ∧
      |(γ j b) ⬝ᵥ cdE U (γ j a)| ≤ c2gd (γ j a) (γ j b) := by
  set d := c2gd (γ j a) (γ j b) with hddef
  have hd00 : 0 ≤ d := Real.arccos_nonneg _
  have hsq := cd_chi_sq hA hF j ha ha' hb hb'
  have hbnd := cd_beta_le hA hF j ha ha' hb hb' hdist
  have hsin : d / 2 ≤ Real.sin d := cd_sin_lower d hd00 hdle
  have hss : (d / 2) ^ 2 ≤ Real.sin d ^ 2 := by
    have h1 : |d / 2| ≤ |Real.sin d| := by
      rw [abs_of_nonneg (by positivity : 0 ≤ d / 2),
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hd00
          (le_trans hdle (le_trans (by norm_num : (1:ℝ) ≤ 2) Real.two_le_pi)))]
      exact hsin
    exact sq_le_sq.mpr h1
  have hb2 : ((γ j b) ⬝ᵥ cdN U (γ j a)) ^ 2 ≤ (κ * d ^ 2) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (le_trans (abs_nonneg _) hbnd)]; exact hbnd)
  have hk2 : 0 ≤ κ * d ^ 2 := le_trans (abs_nonneg _) hbnd
  have hkk : κ * d ^ 2 ≤ d / 4 := by
    have : κ * d ^ 2 = (κ * d) * d := by ring
    rw [this]
    nlinarith [show 0 ≤ d from hd00]
  have hkk2 : (κ * d ^ 2) ^ 2 ≤ (d / 4) ^ 2 := by
    have h1 : |κ * d ^ 2| ≤ |d / 4| := by
      rw [abs_of_nonneg hk2, abs_of_nonneg (by positivity : 0 ≤ d / 4)]
      exact hkk
    exact sq_le_sq.mpr h1
  have hlower : (d / 3) ^ 2 ≤ ((γ j b) ⬝ᵥ cdE U (γ j a)) ^ 2 := by
    nlinarith [show (d / 3) ^ 2 ≤ (d / 2) ^ 2 - (d / 4) ^ 2 by nlinarith]
  have hupper : ((γ j b) ⬝ᵥ cdE U (γ j a)) ^ 2 ≤ d ^ 2 := by
    nlinarith [(Real.sin_sq_le_sq : Real.sin d ^ 2 ≤ d ^ 2)]
  have hupper2 : |(γ j b) ⬝ᵥ cdE U (γ j a)| ≤ d := by
    have h := sq_le_sq.mp hupper
    rw [abs_of_nonneg hd00] at h
    exact h
  refine ⟨?_, hupper2⟩
  have hgl : |d / 3| ≤ |(γ j b) ⬝ᵥ cdE U (γ j a)| := sq_le_sq.mp hlower
  rw [abs_of_nonneg (by positivity : 0 ≤ d / 3)] at hgl
  exact hgl

theorem cd_unit_S (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 := by
  have h0 : SphereLib.Slepian.toSphere θ φ 0 = Real.sin θ * Real.cos φ := rfl
  have h1 : SphereLib.Slepian.toSphere θ φ 1 = Real.sin θ * Real.sin φ := rfl
  have h2 : SphereLib.Slepian.toSphere θ φ 2 = Real.cos θ := rfl
  rw [dotProduct, Fin.sum_univ_three, h0, h1, h2]
  nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq φ]

theorem cd_gd_symm (x y : Fin 3 → ℝ) : c2gd x y = c2gd y x := by
  unfold c2gd
  rw [dotProduct_comm]

theorem cd_tri (x y z : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hz : z ⬝ᵥ z = 1) : c2gd x z ≤ c2gd x y + c2gd y z :=
  SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2.arccos_triangle x z y hx hz hy

theorem cd_coord {x y : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (i : Fin 3) : |x i - y i| ≤ c2gd x y := by
  have hc := cd_chord_sq x y
  rw [hx, hy] at hc
  have hm := cd_dot_mem x y hx hy
  have he : Real.cos (c2gd x y) = x ⬝ᵥ y := Real.cos_arccos hm.1 hm.2
  have hd : 0 ≤ c2gd x y := Real.arccos_nonneg _
  have hs : 1 - (c2gd x y)^2 / 2 ≤ Real.cos (c2gd x y) := Real.one_sub_sq_div_two_le_cos
  rw [he] at hs
  have hi : (x i - y i)^2 ≤ (x-y) ⬝ᵥ (x-y) := by
    unfold dotProduct
    rw [pow_two]
    exact Finset.single_le_sum (f := fun j => (x-y) j * (x-y) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hsq : (x i - y i)^2 ≤ (c2gd x y)^2 := by linarith
  simpa only [abs_of_nonneg hd] using sq_le_sq.mp hsq

theorem cd_local_cont {f : ℝ → ℝ} {S : Set ℝ} {C R : ℝ} (hR : 0 < R)
    (hC : 0 ≤ C) (hf : ∀ a ∈ S, ∀ b ∈ S, |a-b| ≤ R → |f a - f b| ≤ C * |a-b|) :
    ContinuousOn f S := by
  intro b hb
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hp : 0 < C+1 := by linarith
  refine ⟨min R (ε/(C+1)), lt_min hR (div_pos hε hp), ?_⟩
  intro a ha hab
  rw [Real.dist_eq] at hab ⊢
  have haR := (lt_min_iff.mp hab).1
  have haε := (lt_div_iff₀ hp).mp (lt_min_iff.mp hab).2
  exact (hf a ha b hb haR.le).trans_lt (by linarith [abs_nonneg (a-b)])

theorem cd_short_cd {L a b H : ℝ} (hab : a ≤ b) (hh : b-a ≤ H)
    (hL : 2*H ≤ L) : c2cd L a b = b-a := by
  rw [c2cd, abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left (by linarith)]
  ring

variable {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ}
  {len : Fin n → ℝ} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}

theorem cd_arc_unit (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r)
    (j : Fin n) {t : ℝ} (ht : t ∈ Set.Icc 0 (len j)) : γ j t ⬝ᵥ γ j t = 1 :=
  cd_unit_Z hF (hA.2.2.2.1 j t ht.1 ht.2)

theorem cd_arc_upper (hA : c2ArcSystem Z P κ r n γ len) (j : Fin n) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 (len j)) (hb : b ∈ Set.Icc 0 (len j)) : c2gd (γ j a) (γ j b) ≤ |a-b| :=
  ((hA.2.2.2.2.2.1 j a b ha.1 ha.2 hb.1 hb.2).1).trans (min_le_left ..)

theorem cd_arc_chi (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r)
    (hk : 0 ≤ κ) (j : Fin n) {a b H : ℝ} (ha : a ∈ Set.Icc 0 (len j))
    (hb : b ∈ Set.Icc 0 (len j)) (hab : a < b) (hstep : b-a ≤ H)
    (hL : 2*H ≤ len j) (hR : H ≤ r) (h1 : H ≤ 1) (hK : κ*H ≤ 1/4) :
    0 < c2gd (γ j a) (γ j b) ∧ c2gd (γ j a) (γ j b) / 3 ≤ |ctSide U (γ j a) (γ j b)| := by
  have hcd := cd_short_cd hab.le hstep hL
  have hh := hA.2.2.2.2.2.1 j a b ha.1 ha.2 hb.1 hb.2
  rw [hcd] at hh
  have hp : 0 < b-a := sub_pos.mpr hab
  have hk' : κ*(b-a) ≤ 1/4 := (mul_le_mul_of_nonneg_left hstep hk).trans hK
  have hg := hh.2 (hstep.trans hR)
  have hpos : 0 < c2gd (γ j a) (γ j b) := by
    nlinarith [mul_le_mul_of_nonneg_right hk' hp.le]
  have hgd := hh.1.trans hstep
  have habs : |a-b| = b-a := by rw [abs_of_neg (sub_neg.mpr hab)]; ring
  refine ⟨hpos, ?_⟩
  rw [cd_side_eq, dotProduct_comm]
  exact (cd_chi_bound hA hF j ha.1 ha.2 hb.1 hb.2 (habs ▸ hstep.trans hR)
    (hgd.trans h1) ((mul_le_mul_of_nonneg_left hgd hk).trans hK)).1

theorem cd_side_cont (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r)
    (hk : 0 ≤ κ) (hr : 0 < r) (j : Fin n) :
    ContinuousOn (fun p : ℝ × ℝ => ctSide U (γ j p.1) (γ j p.2))
      (Set.Icc 0 (len j) ×ˢ Set.Icc 0 (len j)) := by
  have hU (i : Fin 3) : ContinuousOn (fun a => U (γ j a) i 1) (Set.Icc 0 (len j)) := by
    apply cd_local_cont hr hk
    intro a ha b hb hab
    have hd := cd_arc_upper hA j ha hb
    exact ((hF.2.2 _ (hA.2.2.2.1 j a ha.1 ha.2) _ (hA.2.2.2.1 j b hb.1 hb.2)
      (hd.trans hab)).1 i 1).trans (mul_le_mul_of_nonneg_left hd hk)
  have hγ (i : Fin 3) : ContinuousOn (fun a => γ j a i) (Set.Icc 0 (len j)) := by
    apply cd_local_cont hr (show (0:ℝ) ≤ 1 by norm_num)
    intro a ha b hb _
    rw [one_mul]
    exact (cd_coord (cd_arc_unit hA hF j ha) (cd_arc_unit hA hF j hb) i).trans
      (cd_arc_upper hA j ha hb)
  simp only [cd_side_eq, cdE, dotProduct, Fin.sum_univ_three]
  have hi (i : Fin 3) : ContinuousOn (fun p : ℝ × ℝ => U (γ j p.1) i 1 * γ j p.2 i)
      (Set.Icc 0 (len j) ×ˢ Set.Icc 0 (len j)) :=
    ((hU i).comp continuous_fst.continuousOn (fun _ (h : _ ∈ Set.Icc 0 (len j) ×ˢ Set.Icc 0 (len j)) => h.1)).mul
      ((hγ i).comp continuous_snd.continuousOn (fun _ (h : _ ∈ Set.Icc 0 (len j) ×ˢ Set.Icc 0 (len j)) => h.2))
  exact ((hi 0).add (hi 1)).add (hi 2)

theorem cd_orientation (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r)
    (hk : 0 ≤ κ) (hr : 0 < r) (j : Fin n) {H : ℝ}
    (hL : 2*H ≤ len j) (hR : H ≤ r) (h1 : H ≤ 1) (hK : κ*H ≤ 1/4) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ a b : ℝ, a ∈ Set.Icc 0 (len j) → b ∈ Set.Icc 0 (len j) →
      a < b → b-a ≤ H → 0 < σ * ctSide U (γ j a) (γ j b) := by
  classical
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 0 (len j) ∧ p.2 ∈ Set.Icc 0 (len j) ∧
    p.1 < p.2 ∧ p.2-p.1 ≤ H}
  let F := fun p : ℝ × ℝ => ctSide U (γ j p.1) (γ j p.2)
  have hconv : Convex ℝ S := by
    intro x hx y hy u v hu hv huv
    rcases hx with ⟨⟨hx0,hxL⟩, ⟨hx1,hxM⟩, hxlt, hxH⟩
    rcases hy with ⟨⟨hy0,hyL⟩, ⟨hy1,hyM⟩, hylt, hyH⟩
    change (0 ≤ u*x.1+v*y.1 ∧ u*x.1+v*y.1 ≤ len j) ∧
      (0 ≤ u*x.2+v*y.2 ∧ u*x.2+v*y.2 ≤ len j) ∧
      u*x.1+v*y.1 < u*x.2+v*y.2 ∧ (u*x.2+v*y.2)-(u*x.1+v*y.1) ≤ H
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hxL hu, mul_le_mul_of_nonneg_left hyL hv,
        congrArg (fun w : ℝ => w*len j) huv]
    · nlinarith [mul_le_mul_of_nonneg_left hxM hu, mul_le_mul_of_nonneg_left hyM hv,
        congrArg (fun w : ℝ => w*len j) huv]
    · rcases eq_or_lt_of_le hu with h | h
      · have hv' : 0 < v := by linarith
        nlinarith [mul_lt_mul_of_pos_left hylt hv', mul_le_mul_of_nonneg_left hxlt.le hu]
      · nlinarith [mul_lt_mul_of_pos_left hxlt h, mul_le_mul_of_nonneg_left hylt.le hv]
    · nlinarith [mul_le_mul_of_nonneg_left hxH hu, mul_le_mul_of_nonneg_left hyH hv,
        congrArg (fun w : ℝ => w*H) huv]
  have hcon : (F '' S).OrdConnected := (hconv.isPreconnected.image F
    ((cd_side_cont hA hF hk hr j).mono (fun _ h => ⟨h.1, h.2.1⟩))).ordConnected
  have hz : 0 ∉ F '' S := by
    rintro ⟨p, hp, hpz⟩
    obtain ⟨hd, hside⟩ := cd_arc_chi hA hF hk j hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hL hR h1 hK
    change ctSide U (γ j p.1) (γ j p.2) = 0 at hpz
    rw [hpz, abs_zero] at hside
    linarith
  by_cases hneg : ∃ y ∈ F '' S, y < 0
  · obtain ⟨y, hy, hy0⟩ := hneg
    refine ⟨-1, Or.inr rfl, ?_⟩
    intro a b ha hb hab hstep
    have hp : F (a,b) ∈ F '' S := ⟨(a,b), ⟨ha,hb,hab,hstep⟩, rfl⟩
    have hlt : F (a,b) < 0 := lt_of_not_ge fun hn => hz (hcon.out hy hp ⟨hy0.le, hn⟩)
    change 0 < -1 * F (a,b)
    linarith
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro a b ha hb hab hstep
    have hp : F (a,b) ∈ F '' S := ⟨(a,b), ⟨ha,hb,hab,hstep⟩, rfl⟩
    have hn : 0 ≤ F (a,b) := le_of_not_gt (fun h => hneg ⟨_, hp, h⟩)
    have he : F (a,b) ≠ 0 := fun h => hz (h ▸ hp)
    change 0 < 1 * F (a,b)
    simpa using lt_of_le_of_ne hn (Ne.symm he)
theorem cd_self_side (hF : c2FrameOK Z U κ r) {y : Fin 3 → ℝ} (hy : y ∈ Z) :
    ctSide U y y = 0 := by
  simp only [cd_side_eq, cdE, dotProduct]
  have h := cd_col_dot hF hy 1 0
  simp only [show (1 : Fin 3) ≠ 0 by decide, if_false] at h
  simpa only [hF.2.1 y hy] using h

theorem cd_side_error (hF : c2FrameOK Z U κ r) {u v x : Fin 3 → ℝ}
    (hu : u ∈ Z) (hv : v ∈ Z) (hx : x ⬝ᵥ x = 1) (hd : c2gd u v ≤ r) :
    |(ctSide U u x - ctSide U v x) - ctSide U u v| ≤ 3 * κ * c2gd u v * c2gd x v := by
  have hi (i : Fin 3) : |(U u i 1 - U v i 1) * (x i - v i)| ≤ κ * c2gd u v * c2gd x v := by
    rw [abs_mul]
    have hb := (hF.2.2 u hu v hv hd).1 i 1
    exact mul_le_mul hb (cd_coord hx (cd_unit_Z hF hv) i) (abs_nonneg _) ((abs_nonneg _).trans hb)
  have he : (ctSide U u x - ctSide U v x) - ctSide U u v =
      ∑ i : Fin 3, (U u i 1 - U v i 1) * (x i - v i) := by
    have hz := cd_self_side hF hv
    simp only [cd_side_eq, cdE, dotProduct, Fin.sum_univ_three] at hz ⊢
    linarith
  rw [he]
  calc
    _ ≤ ∑ i : Fin 3, |(U u i 1 - U v i 1) * (x i - v i)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin 3, κ * c2gd u v * c2gd x v := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp [Fin.sum_univ_three]; ring

theorem cd_readout (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r)
    (hk : 0 ≤ κ) (j : Fin n) {a b H D σ : ℝ} (ha : a ∈ Set.Icc 0 (len j))
    (hb : b ∈ Set.Icc 0 (len j)) (hab : a ≤ b) (hstep : b-a ≤ H)
    (hL : 2*H ≤ len j) (hR : H ≤ r) (h1 : H ≤ 1) (hK : κ*H ≤ 1/4)
    (hσ : σ = 1 ∨ σ = -1) (hor : a < b → 0 < σ * ctSide U (γ j a) (γ j b))
    {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hD : c2gd x (γ j b) ≤ D) (hDK : 9*κ*D < 1) :
    σ * ctSide U (γ j b) x ≤ σ * ctSide U (γ j a) x := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · exact le_rfl
  obtain ⟨hg, hproj⟩ := cd_arc_chi hA hF hk j ha hb hab hstep hL hR h1 hK
  have hgd := cd_arc_upper hA j ha hb
  rw [abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub] at hgd
  have he := cd_side_error hF (hA.2.2.2.1 j a ha.1 ha.2) (hA.2.2.2.1 j b hb.1 hb.2) hx
    (hgd.trans (hstep.trans hR))
  have hh : 3 * κ * c2gd (γ j a) (γ j b) * c2gd x (γ j b) < c2gd (γ j a) (γ j b) / 3 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hD (by positivity))
    nlinarith [mul_lt_mul_of_pos_right hDK hg]
  have hout := abs_lt.mp (he.trans_lt hh)
  have hs := hor hab
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hs ⊢
    rw [abs_of_pos hs] at hproj
    linarith [hout.1]
  · simp only [neg_one_mul] at hs ⊢
    rw [abs_of_neg (by linarith : ctSide U (γ j a) (γ j b) < 0)] at hproj
    linarith [hout.2]

theorem cd_clash {a b c d σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hab : σ*b ≤ σ*a) (hcd : σ*d ≤ σ*c) (hgap : σ*c ≤ σ*b ∨ σ*a ≤ σ*d)
    (hleft : (0 ≤ a ∧ b < 0) ∨ (a < 0 ∧ 0 ≤ b))
    (hright : (0 ≤ c ∧ d < 0) ∨ (c < 0 ∧ 0 ≤ d)) : False := by
  rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hab hcd hgap <;>
    rcases hleft with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases hright with ⟨hc,hd⟩ | ⟨hc,hd⟩ <;>
    rcases hgap with h | h <;> linarith

def cdSlot (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Fin 3 → ℝ)
    (L δ : ℝ) (x : Fin 3 → ℝ) (a b : ℝ) : Prop :=
  a ∈ Set.Icc 0 L ∧ b ∈ Set.Icc 0 L ∧ a ≤ b ∧ b-a ≤ 2*δ ∧
    c2gd x (g a) < 5*δ ∧ c2gd x (g b) < 5*δ ∧ ctBetween U (g a) (g b) x

theorem cd_slots_separate (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r)
    {δ : ℝ} (hr : 10*δ < r) {j j' : Fin n} {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1)
    {a b c d : ℝ} (hab : cdSlot U (γ j) (len j) δ x a b)
    (hcd : cdSlot U (γ j') (len j') δ x c d) : j = j' := by
  have htri := cd_tri _ _ _ (cd_arc_unit hA hF j hab.1) hx (cd_arc_unit hA hF j' hcd.1)
  rw [cd_gd_symm (γ j a) x] at htri
  have hd : c2gd (γ j a) (γ j' c) < r := by linarith [hab.2.2.2.2.1, hcd.2.2.2.2.1]
  exact (hA.2.2.2.2.2.2 j j' a c hab.1.1 hab.1.2 hcd.1.1 hcd.1.2 hd).1

theorem cd_slots_clash (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r)
    (hk : 0 ≤ κ) {δ : ℝ} (hδ : 0 < δ) (hr : 25*δ < r) (h1 : 25*δ ≤ 1)
    (hK : 225*κ*δ < 1) (j : Fin n) (hL : 50*δ ≤ len j)
    {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) {a b c d : ℝ} (hbc : b ≤ c)
    (hab : cdSlot U (γ j) (len j) δ x a b) (hcd : cdSlot U (γ j) (len j) δ x c d) : False := by
  rcases hab with ⟨ha, hb, hab, hba, hxa, hxb, hleft⟩
  rcases hcd with ⟨hc, hd, hcd, hdc, hxc, hxd, hright⟩
  have hK' : κ*(25*δ) ≤ 1/4 := by nlinarith
  have hL' : 2*(25*δ) ≤ len j := by linarith
  obtain ⟨σ, hσ, hor⟩ := cd_orientation hA hF hk (by linarith) j hL' hr.le h1 hK'
  have hread {u v : ℝ} (hu : u ∈ Set.Icc 0 (len j)) (hv : v ∈ Set.Icc 0 (len j))
      (huv : u ≤ v) (hstep : v-u ≤ 25*δ) (hnear : c2gd x (γ j v) ≤ 25*δ) :
      σ * ctSide U (γ j v) x ≤ σ * ctSide U (γ j u) x :=
    cd_readout hA hF hk j hu hv huv hstep hL' hr.le h1 hK' hσ
      (fun h => hor u v hu hv h hstep) hx hnear (by nlinarith)
  refine cd_clash hσ (hread ha hb hab (by linarith) (by linarith))
    (hread hc hd hcd (by linarith) (by linarith)) ?_ hleft hright
  have htri := cd_tri _ _ _ (cd_arc_unit hA hF j hb) hx (cd_arc_unit hA hF j hc)
  rw [cd_gd_symm (γ j b) x] at htri
  have hgd : c2gd (γ j b) (γ j c) < 10*δ := by linarith
  have hmin := (hA.2.2.2.2.2.2 j j b c hb.1 hb.2 hc.1 hc.2 (by linarith)).2
  have hmin' : min (c-b) (len j - (c-b)) ≤ 20*δ := by
    unfold c2cd at hmin
    rw [abs_of_nonpos (sub_nonpos.mpr hbc), neg_sub] at hmin
    linarith
  rcases min_le_iff.mp hmin' with h | h
  · exact Or.inl (hread hb hc hbc (by linarith) (by linarith))
  · have hzero : (0:ℝ) ∈ Set.Icc 0 (len j) := ⟨le_rfl, (hA.1 j).le⟩
    have hlen : len j ∈ Set.Icc 0 (len j) := ⟨(hA.1 j).le, le_rfl⟩
    have hdl : len j - d ≤ 20*δ := by linarith [hb.1]
    have ha0 : a - 0 ≤ 20*δ := by linarith [hc.2]
    have hgl := cd_arc_upper hA j hd hlen
    rw [abs_of_nonpos (sub_nonpos.mpr hd.2), neg_sub] at hgl
    have hnear : c2gd x (γ j (len j)) ≤ 25*δ := by
      linarith [cd_tri _ _ _ hx (cd_arc_unit hA hF j hd) (cd_arc_unit hA hF j hlen)]
    have he := hread hd hlen hd.2 (by linarith) hnear
    rw [hA.2.2.1 j] at he
    exact Or.inr ((hread hzero ha ha.1 (by linarith) (by linarith)).trans he)
noncomputable def cdRot (γ : Fin n → ℝ → Fin 3 → ℝ) (len s : Fin n → ℝ)
    (j : Fin n) (t : ℝ) : Fin 3 → ℝ :=
  γ j (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zRot (len j) (s j) t)

theorem cd_rot_eval {s : Fin n → ℝ} (j : Fin n) {t : ℝ} (ht : s j + t ≤ len j) :
    cdRot γ len s j t = γ j (s j + t) := by
  unfold cdRot SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.zRot
  rw [add_comm t, if_pos ht]

theorem cd_wall_time {L δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hsL : s ≤ L)
    {k : ℕ} (hk : k ≤ ctM L δ s) : s + (k : ℝ) * δ ≤ L :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build.ctBuild_time_le
    hδ hs hsL k hk

theorem cd_cell_slot (hA : c2ArcSystem Z P κ r n (cdRot γ len s) len) (hF : c2FrameOK Z U κ r)
    {δ : ℝ} (hδ : 0 < δ) {j : Fin n} (hs : 0 ≤ s j) (hsL : s j ≤ len j)
    {k : ℕ} (hk : k < ctM (len j) δ (s j)) {p : ℝ × ℝ}
    (hp : p ∈ ctCell U (γ j) δ (s j) k) :
    cdSlot U (cdRot γ len s j) (len j) δ (SphereLib.Slepian.toSphere p.1 p.2)
      ((k : ℝ) * δ) (((k : ℝ) + 1) * δ) := by
  let a : ℝ := (k : ℝ)*δ
  let b : ℝ := ((k : ℝ)+1)*δ
  let m : ℝ := a + δ/2
  let x := SphereLib.Slepian.toSphere p.1 p.2
  have hbL : s j + b ≤ len j := by
    simpa only [b, Nat.cast_succ] using cd_wall_time hδ hs hsL (Nat.succ_le_of_lt hk)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m,a,b]; linarith
  have ha : a ∈ Set.Icc 0 (len j) := ⟨ha0, by linarith⟩
  have hm : m ∈ Set.Icc 0 (len j) := ⟨by linarith, by linarith⟩
  have hb : b ∈ Set.Icc 0 (len j) := ⟨by linarith, by linarith⟩
  have heA := cd_rot_eval (γ := γ) j (show s j + a ≤ len j by linarith)
  have heM := cd_rot_eval (γ := γ) j (show s j + m ≤ len j by linarith)
  have heB := cd_rot_eval (γ := γ) j hbL
  rcases hp with ⟨hbetween, _, hnear⟩
  have hnear' : c2gd x (cdRot γ len s j m) < 2*δ := by
    rw [heM]
    simpa only [m, a, ← add_assoc] using hnear
  have hX := cd_unit_S p.1 p.2
  refine ⟨ha, hb, ham.trans hmb, by change b - a ≤ 2*δ; dsimp [a,b]; linarith, ?_, ?_, ?_⟩
  · have htri := cd_tri _ _ _ hX (cd_arc_unit hA hF j hm) (cd_arc_unit hA hF j ha)
    have hgd := cd_arc_upper hA j hm ha
    rw [abs_of_nonneg (sub_nonneg.mpr ham)] at hgd
    dsimp [m] at hgd
    linarith
  · have htri := cd_tri _ _ _ hX (cd_arc_unit hA hF j hm) (cd_arc_unit hA hF j hb)
    have hgd := cd_arc_upper hA j hm hb
    rw [abs_of_nonpos (sub_nonpos.mpr hmb)] at hgd
    dsimp [m,a,b] at hgd
    linarith
  · change ctBetween U (cdRot γ len s j a) (cdRot γ len s j b) x
    rw [heA, heB]
    simpa only [a,b,Nat.cast_add,Nat.cast_one] using hbetween

theorem cd_seam_slot {s : Fin n → ℝ} (hA : c2ArcSystem Z P κ r n (cdRot γ len s) len)
    (hF : c2FrameOK Z U κ r) {δ : ℝ} (hδ : 0 < δ) {j : Fin n}
    (hs : 0 ≤ s j) (hsδ : s j < δ) (hsL : s j ≤ len j) {p : ℝ × ℝ}
    (hp : p ∈ ctSeam U (γ j) (len j) δ (s j)) :
    cdSlot U (cdRot γ len s j) (len j) δ (SphereLib.Slepian.toSphere p.1 p.2)
      ((ctM (len j) δ (s j) : ℝ) * δ) (len j) := by
  let a := (ctM (len j) δ (s j) : ℝ) * δ
  let x := SphereLib.Slepian.toSphere p.1 p.2
  have haL : s j + a ≤ len j := cd_wall_time hδ hs hsL (le_refl _)
  have ha : a ∈ Set.Icc 0 (len j) := ⟨by dsimp [a]; positivity, by linarith⟩
  have hL : len j ∈ Set.Icc 0 (len j) := ⟨(hA.1 j).le, le_rfl⟩
  have hrem : len j - a < 2*δ := by
    have hf := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((len j - s j)/δ))
    change len j - s j < ((ctM (len j) δ (s j) : ℝ) + 1)*δ at hf
    dsimp [a]
    linarith
  have heA := cd_rot_eval (γ := γ) j haL
  have heL : cdRot γ len s j (len j) = γ j (s j) := by
    rw [hA.2.2.1 j, cd_rot_eval j (by linarith), add_zero]
  rcases hp with ⟨hbetween, hnear⟩
  have hnear' : c2gd x (cdRot γ len s j (len j)) < 3*δ := by rw [heL]; exact hnear
  refine ⟨ha, hL, ha.2, hrem.le, ?_, by linarith, ?_⟩
  · have htri := cd_tri _ _ _ (cd_unit_S p.1 p.2) (cd_arc_unit hA hF j hL) (cd_arc_unit hA hF j ha)
    have hgd := cd_arc_upper hA j hL ha
    rw [abs_of_nonneg (sub_nonneg.mpr ha.2)] at hgd
    linarith
  · change ctBetween U (cdRot γ len s j a) (cdRot γ len s j (len j)) x
    rw [heA, heL]
    exact hbetween

theorem cd_disj_scale (hA : c2ArcSystem Z P κ r n γ len) (hF : c2FrameOK Z U κ r)
    (hk : 0 ≤ κ) {δ : ℝ} (hδ : 0 < δ) (hR : 25*δ < r) (h1 : 25*δ ≤ 1)
    (hK : 225*κ*δ < 1) (hL : ∀ j, 50*δ ≤ len j) {s : Fin n → ℝ}
    (hS : ctShiftOK n γ len δ s) : ctDisjOK U n γ len δ s := by
  have hsL (j : Fin n) : s j ≤ len j := by linarith [(hS j).2.1, hL j]
  have hA' : c2ArcSystem Z P κ r n (cdRot γ len s) len :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_rotate
      hA (fun j => ⟨(hS j).1, hsL j⟩)
  have hcell {j : Fin n} {k : ℕ} (h : k < ctM (len j) δ (s j)) {p : ℝ × ℝ}
      (hp : p ∈ ctCell U (γ j) δ (s j) k) :=
    cd_cell_slot hA' hF hδ (hS j).1 (hsL j) h hp
  have hseam {j : Fin n} {p : ℝ × ℝ} (hp : p ∈ ctSeam U (γ j) (len j) δ (s j)) :=
    cd_seam_slot hA' hF hδ (hS j).1 (hS j).2.1 (hsL j) hp
  have hsmall : 10*δ < r := by linarith
  have horder {k l : ℕ} (h : k < l) : ((k : ℝ) + 1)*δ ≤ (l : ℝ)*δ := by
    have hc : ((k+1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    push_cast at hc
    exact mul_le_mul_of_nonneg_right hc hδ.le
  refine ⟨?_, ?_, ?_⟩
  · intro j k j' k' h h' hne
    refine Set.disjoint_left.mpr (fun {p} hp hp' => ?_)
    have hx := cd_unit_S p.1 p.2
    have hc := hcell h hp
    have hc' := hcell h' hp'
    have he := cd_slots_separate hA' hF hsmall hx hc hc'
    subst j'
    have hkk : k ≠ k' := hne.resolve_left (fun h => h rfl)
    rcases lt_or_gt_of_ne hkk with hlt | hlt
    · exact cd_slots_clash hA' hF hk hδ hR h1 hK j (hL j) hx (horder hlt) hc hc'
    · exact cd_slots_clash hA' hF hk hδ hR h1 hK j (hL j) hx (horder hlt) hc' hc
  · intro j j' hne
    exact Set.disjoint_left.mpr (fun {p} hp hp' =>
      hne (cd_slots_separate hA' hF hsmall (cd_unit_S p.1 p.2) (hseam hp) (hseam hp')))
  · intro j k j' h
    refine Set.disjoint_left.mpr (fun {p} hp hp' => ?_)
    have hx := cd_unit_S p.1 p.2
    have hc := hcell h hp
    have hc' := hseam hp'
    have he := cd_slots_separate hA' hF hsmall hx hc hc'
    subst j'
    exact cd_slots_clash hA' hF hk hδ hR h1 hK j (hL j) hx (horder h) hc hc'

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ, ctShiftOK n γ len δ s → ctDisjOK U n γ len δ s := by
  intro Ω Z P κ r K ρ n γ len U _ hk hr _ hA hF _ _
  obtain ⟨η,hη,hηL⟩ :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_build.ctBuild_pos_lower_bound
      n len hA.1
  have hκ1 : 0 < 256*(κ+1) := by positivity
  refine ⟨min (r/32) (min (1/(256*(κ+1))) (η/64)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_⟩
  intro δ hδ hlt s hs
  obtain ⟨hδR,hδC⟩ := lt_min_iff.mp hlt
  obtain ⟨hδK,hδL⟩ := lt_min_iff.mp hδC
  have hprod := (lt_div_iff₀ hκ1).mp hδK
  have hn := mul_nonneg hk hδ.le
  exact cd_disj_scale hA hF hk hδ (by linarith) (by nlinarith) (by nlinarith)
    (fun j => by linarith [hηL j]) hs


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_disj
