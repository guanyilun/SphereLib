import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_shift of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_shift

theorem ct_frame_unit {Z : Set (Fin 3 → ℝ)}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {κ r : ℝ}
    (hf : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2FrameOK Z U κ r)
    {x : Fin 3 → ℝ} (hx : x ∈ Z) : x ⬝ᵥ x = 1 := by
  have hO := (Matrix.mem_specialOrthogonalGroup_iff.mp (hf.1 x hx)).1
  have hI := (Matrix.mem_orthogonalGroup_iff' (R := ℝ) (A := U x)).mp hO
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hI
  simpa only [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, hf.2.1 x hx,
    Matrix.one_apply_eq] using h00

theorem ct_pole_coords {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) :
    |x 2| ≤ 1 ∧ (|x 2| = 1 → x 0 = 0 ∧ x 1 = 0) := by
  rw [Matrix.vec3_dotProduct] at hx
  constructor
  · exact (sq_le_one_iff_abs_le_one (a := x 2)).mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  · intro h
    have hh : (x 2) ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])⟩

theorem ct_loop_inj {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ}
    (h : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem Z P κ r n γ len)
    (hu : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r) (j : Fin n)
    {s t : ℝ} (hs : s ∈ Set.Ioo 0 (len j)) (ht : t ∈ Set.Ioo 0 (len j))
    (e : γ j s = γ j t) : s = t := by
  have hinj := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_cyclic_inj
    h hu hr (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht) e
  rcases hinj.2 with he | he
  · exact he
  · have hb : |s - t| < len j := abs_lt.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    exact (hb.ne he).elim

theorem ct_finite_interior_poles {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ}
    (h : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem Z P κ r n γ len)
    (hu : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r) (j : Fin n) :
    Set.Finite {t | t ∈ Set.Ioo 0 (len j) ∧ ¬ |γ j t 2| < 1} := by
  classical
  let bad := {t | t ∈ Set.Ioo 0 (len j) ∧ ¬ |γ j t 2| < 1}
  have hinj : Set.InjOn (fun t => γ j t 2) bad := by
    intro s hs t ht he
    have hs' := ct_pole_coords (hu _ (h.2.2.2.1 j s hs.1.1.le hs.1.2.le))
    have ht' := ct_pole_coords (hu _ (h.2.2.2.1 j t ht.1.1.le ht.1.2.le))
    have hs0 := hs'.2 (le_antisymm hs'.1 (le_of_not_gt hs.2))
    have ht0 := ht'.2 (le_antisymm ht'.1 (le_of_not_gt ht.2))
    apply ct_loop_inj h hu hr j hs.1 ht.1
    ext i
    fin_cases i
    · exact hs0.1.trans ht0.1.symm
    · exact hs0.2.trans ht0.2.symm
    · exact he
  apply Set.Finite.of_injOn (t := ({-1, 1} : Set ℝ)) ?_ hinj
    ((Set.finite_singleton (1 : ℝ)).insert (-1))
  intro t ht
  have hp := (ct_pole_coords (hu _ (h.2.2.2.1 j t ht.1.1.le ht.1.2.le))).1
  have ht' : |γ j t 2| = 1 := le_antisymm hp (le_of_not_gt ht.2)
  rcases le_total 0 (γ j t 2) with ht0 | ht0
  · exact Or.inr (by rwa [abs_of_nonneg ht0] at ht')
  · exact Or.inl (by rw [abs_of_nonpos ht0] at ht'; linarith)

theorem ct_finite_closed_poles {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ}
    (h : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem Z P κ r n γ len)
    (hu : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r) (j : Fin n) :
    Set.Finite {t | t ∈ Set.Icc 0 (len j) ∧ ¬ |γ j t 2| < 1} := by
  let inside := {t | t ∈ Set.Ioo 0 (len j) ∧ ¬ |γ j t 2| < 1}
  let ends : Set ℝ := {0} ∪ {len j}
  have hs : ({t | t ∈ Set.Icc 0 (len j) ∧ ¬ |γ j t 2| < 1} : Set ℝ) ⊆ inside ∪ ends := by
    intro t ht
    by_cases h0 : t = 0
    · exact Or.inr (Or.inl (by simp [h0]))
    by_cases hL : t = len j
    · exact Or.inr (Or.inr (by simp [hL]))
    · exact Or.inl ⟨⟨lt_of_le_of_ne ht.1.1 (Ne.symm h0), lt_of_le_of_ne ht.1.2 hL⟩, ht.2⟩
  have hf : inside.Finite := ct_finite_interior_poles h hu hr j
  have he : ends.Finite := (Set.finite_singleton (0 : ℝ)).union (Set.finite_singleton (len j))
  exact (hf.union he).subset hs

theorem ct_shift_on_loop {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} (h :
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem Z P κ r n γ len)
    (hu : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r) (j : Fin n)
    (δ : ℝ) (hδ : 0 < δ) (hδL : δ < len j) :
    ∃ s : ℝ, 0 ≤ s ∧ s < δ ∧ ∀ k : ℕ,
      k ≤ SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM (len j) δ s →
        |γ j (s + k * δ) 2| < 1 := by
  classical
  let poles := {t | t ∈ Set.Icc 0 (len j) ∧ ¬ |γ j t 2| < 1}
  have hpoles : poles.Finite := ct_finite_closed_poles h hu hr j
  let candidates : Set ℝ := (fun p : ℝ × ℕ => p.1 - (p.2 : ℝ) * δ) ''
    (poles ×ˢ Set.Iic (⌊(len j) / δ⌋₊))
  have hcandidates : candidates.Finite :=
    (hpoles.prod (Set.finite_Iic _)).image (fun p : ℝ × ℕ => p.1 - (p.2 : ℝ) * δ)
  have havoid : ((Set.Ioo (0 : ℝ) δ) \ candidates).Nonempty :=
    ((Set.Ioo_infinite hδ).sdiff hcandidates).nonempty
  obtain ⟨s, hs⟩ := havoid
  refine ⟨s, hs.1.1.le, hs.1.2, ?_⟩
  intro k hk
  by_contra hgood
  have hq : (len j - s) / δ ≤ len j / δ := by
    apply div_le_div_of_nonneg_right
    · linarith [hs.1.1]
    · exact hδ.le
  have hk' : k ≤ ⌊(len j - s) / δ⌋₊ := by
    simpa [SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM] using hk
  have hkbound : k ≤ ⌊(len j) / δ⌋₊ := hk'.trans (Nat.floor_mono hq)
  have hkcast : (k : ℝ) ≤ (⌊(len j - s) / δ⌋₊ : ℕ) := by exact_mod_cast hk'
  have hkreal : (k : ℝ) ≤ (len j - s) / δ :=
    hkcast.trans (Nat.floor_le (div_nonneg (by linarith [hδL, hs.1.2]) hδ.le))
  have hks : (k : ℝ) * δ ≤ len j - s := (le_div_iff₀ hδ).mp hkreal
  have htime : s + (k : ℝ) * δ ∈ Set.Icc 0 (len j) := by
    constructor
    · exact add_nonneg hs.1.1.le (mul_nonneg (Nat.cast_nonneg k) hδ.le)
    · linarith [hs.1.1, hks]
  have htimebad : ¬ |γ j (s + (k : ℝ) * δ) 2| < 1 := hgood
  have hmem : s ∈ candidates := by
    refine ⟨(s + (k : ℝ) * δ, k), ⟨⟨htime, htimebad⟩, hkbound⟩, ?_⟩
    simp [candidates]
  exact hs.2 hmem

theorem main (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (_hΩ : MeasurableSet Ω) (_hκ : 0 ≤ κ) (hr : 0 < r) (_hρ : 0 < ρ)
    (ha : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem Z P κ r n γ len)
    (hf : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2FrameOK Z U κ r)
    (_hm : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2MaskOK Ω Z U K ρ)
    (_hs : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Separates Ω Z) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ →
      ∃ s : Fin n → ℝ,
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctShiftOK n γ len δ s := by
  classical
  by_cases hn : n = 0
  · refine ⟨1, by norm_num, ?_⟩
    intro δ _ _
    refine ⟨fun _ => 0, ?_⟩
    intro j
    have hj : j.val < 0 := by simpa [hn] using j.isLt
    exact (Nat.not_lt_zero _ hj).elim
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
    let τ : ℝ := Finset.univ.inf' hne len
    have hτ : 0 < τ := by
      apply (Finset.lt_inf'_iff hne).2
      intro j hj
      exact ha.1 j
    have htauj (j : Fin n) : τ ≤ len j := by
      exact Finset.inf'_le len (Finset.mem_univ j)
    refine ⟨τ, hτ, ?_⟩
    intro δ hδ hδτ
    have hδlen (j : Fin n) : δ < len j := lt_of_lt_of_le hδτ (htauj j)
    have hu : ∀ x ∈ Z, x ⬝ᵥ x = 1 := fun x hx => ct_frame_unit hf hx
    choose s hs using fun j : Fin n => ct_shift_on_loop ha hu hr j δ hδ (hδlen j)
    refine ⟨s, ?_⟩
    intro j
    exact ⟨(hs j).1, (hs j).2.1, (hs j).2.2⟩


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_shift
