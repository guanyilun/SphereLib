import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
import SphereLib.Internal.Region.C2DomainCellCondition.FootCellDataDefs
import SphereLib.Internal.Region.C2DomainCellCondition.ZeroArcParametrization
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
import SphereLib.Internal.Region.C2DomainCellCondition.EmptyZeroSetCase
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly
import SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PerpendicularAngleBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
open SphereLib.Internal.Region.C2DomainCellCondition.FootCellDataDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_assemble of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.FootCellCount

theorem cc_grid_count (L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ) :
    let m := ⌊L / δ⌋₊ - 1
    (m : ℝ) ≤ L / δ ∧ L / δ < (m : ℝ) + 2 := by
  dsimp
  have h := Nat.floor_le (div_nonneg hL.le hδ.le)
  have h' := Nat.lt_floor_add_one (L / δ)
  have hsub : ⌊L / δ⌋₊ - 1 ≤ ⌊L / δ⌋₊ := Nat.sub_le ..
  have hadd : ⌊L / δ⌋₊ ≤ (⌊L / δ⌋₊ - 1) + 1 := by omega
  exact ⟨le_trans (by exact_mod_cast hsub) h, by
    have hh : (⌊L / δ⌋₊ : ℝ) ≤ ((⌊L / δ⌋₊ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hadd
    linarith⟩

theorem cc_frame_unit {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r : ℝ} (hf : c2FrameOK Z U κ r) {x : Fin 3 → ℝ} (hx : x ∈ Z) : x ⬝ᵥ x = 1 := by
  have hO := (Matrix.mem_specialOrthogonalGroup_iff.mp (hf.1 x hx)).1
  have hI := (Matrix.mem_orthogonalGroup_iff' (R := ℝ) (A := U x)).mp hO
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hI
  simpa only [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, hf.2.1 x hx,
    Matrix.one_apply_eq] using h00

theorem cc_pole_coords {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) :
    |x 2| ≤ 1 ∧ (|x 2| = 1 → x 0 = 0 ∧ x 1 = 0) := by
  rw [Matrix.vec3_dotProduct] at hx
  constructor
  · exact (sq_le_one_iff_abs_le_one (a := x 2)).mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  · intro h
    have hh : (x 2) ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])⟩

abbrev cc_cyclic :=
  @SphereLib.Internal.Region.C2DomainCellCondition.ZeroArcParametrization.z_cyclic_inj

theorem cc_loop_inj {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} (h : c2ArcSystem Z P κ r n γ len)
    (hu : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r) (j : Fin n) :
    Set.InjOn (γ j) (Set.Ioo 0 (len j)) := by
  intro s hs t ht e
  have hinj := cc_cyclic h hu hr (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht) e
  rcases hinj.2 with he | he
  · exact he
  · have hb : |s - t| < len j := abs_lt.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    exact (hb.ne he).elim

theorem cc_finite_polar_times {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} (h : c2ArcSystem Z P κ r n γ len)
    (hu : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r) (j : Fin n) :
    Set.Finite {t | t ∈ Set.Ioo 0 (len j) ∧ ¬ |γ j t 2| < 1} := by
  classical
  let bad := {t | t ∈ Set.Ioo 0 (len j) ∧ ¬ |γ j t 2| < 1}
  have hinj : Set.InjOn (fun t => γ j t 2) bad := by
    intro s hs t ht he
    have hs' := cc_pole_coords (hu _ (h.2.2.2.1 j s hs.1.1.le hs.1.2.le))
    have ht' := cc_pole_coords (hu _ (h.2.2.2.1 j t ht.1.1.le ht.1.2.le))
    have hs0 := hs'.2 (le_antisymm hs'.1 (le_of_not_gt hs.2))
    have ht0 := ht'.2 (le_antisymm ht'.1 (le_of_not_gt ht.2))
    apply cc_loop_inj h hu hr j hs.1 ht.1
    ext i
    fin_cases i
    · exact hs0.1.trans ht0.1.symm
    · exact hs0.2.trans ht0.2.symm
    · exact he
  apply Set.Finite.of_injOn (t := ({-1, 1} : Set ℝ)) ?_ hinj
    ((Set.finite_singleton (1 : ℝ)).insert (-1))
  intro t ht
  have hp := (cc_pole_coords (hu _ (h.2.2.2.1 j t ht.1.1.le ht.1.2.le))).1
  have ht' : |γ j t 2| = 1 := le_antisymm hp (le_of_not_gt ht.2)
  rcases le_total 0 (γ j t 2) with ht0 | ht0
  · exact Or.inr (by rwa [abs_of_nonneg ht0] at ht')
  · exact Or.inl (by rw [abs_of_nonpos ht0] at ht'; linarith)

theorem cc_has_nonpolar_between {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r : ℝ} (h : c2ArcSystem Z P κ r n γ len)
    (hu : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r) (j : Fin n)
    {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ len j) :
    ∃ t ∈ Set.Ioo a b, |γ j t 2| < 1 := by
  obtain ⟨t, ht, hn⟩ := ((Set.Ioo_infinite hab).sdiff (cc_finite_polar_times h hu hr j)).nonempty
  exact ⟨t, ht, not_not.mp (fun H => hn ⟨⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩, H⟩)⟩

theorem cc_mesh_sample {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r ε : ℝ} (h : c2ArcSystem Z P κ r n γ len)
    (hu : ∀ x ∈ Z, x ⬝ᵥ x = 1) (hr : 0 < r) (hε : 0 < ε)
    (j : Fin n) (k : Fin ⌈len j / ε⌉₊) :
    ∃ s ∈ Set.Ioo ((k : ℝ) * ε) (min (((k : ℝ) + 1) * ε) (len j)), |γ j s 2| < 1 := by
  have hk : (k : ℝ) < len j / ε := Nat.lt_ceil.mp k.isLt
  refine cc_has_nonpolar_between h hu hr j (lt_min ?_ ((lt_div_iff₀ hε).mp hk))
    (mul_nonneg (Nat.cast_nonneg k.val) hε.le) (min_le_right _ _)
  nlinarith

theorem cc_mesh_param {L ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ico 0 L) :
    ∃ k : Fin ⌈L / ε⌉₊, t ∈ Set.Ico ((k : ℝ) * ε) (min (((k : ℝ) + 1) * ε) L) := by
  have h := Nat.floor_le (div_nonneg ht.1 hε.le)
  have h' := Nat.lt_floor_add_one (t / ε)
  have hk := Nat.lt_ceil.mpr (h.trans_lt ((div_lt_div_iff_of_pos_right hε).mpr ht.2))
  refine ⟨⟨⌊t / ε⌋₊, hk⟩, (le_div_iff₀ hε).mp h, lt_min ((div_lt_iff₀ hε).mp h') ht.2⟩

theorem cc_mesh_count {n : ℕ} {len : Fin n → ℝ} {P ε : ℝ}
    (hL : ∀ j, 0 < len j) (hP : P = ∑ j, len j) (hε : 0 < ε) :
    ((∑ j : Fin n, ⌈len j / ε⌉₊ : ℕ) : ℝ) ≤ P / ε + n := by
  rw [Nat.cast_sum, hP, Finset.sum_div]
  have hc : (∑ _ : Fin n, (1 : ℝ)) = n := by simp
  rw [← hc, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => (Nat.ceil_lt_add_one (div_nonneg (hL j).le hε.le)).le

theorem cc_mesh_cover {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    {Z : Set (Fin 3 → ℝ)} {P κ r ε : ℝ} (h : c2ArcSystem Z P κ r n γ len)
    (hr : 0 < r) (hε : 0 < ε) (hu : ∀ x ∈ Z, x ⬝ᵥ x = 1) :
    ∃ y : (Σ j : Fin n, Fin ⌈len j / ε⌉₊) → (Fin 3 → ℝ),
      (∀ k, y k ∈ Z ∧ |y k 2| < 1) ∧ ∀ z ∈ Z, ∃ k, c2gd (y k) z ≤ ε := by
  classical
  choose s hs hnp using fun j k => cc_mesh_sample h hu hr hε j k
  have hsl : ∀ j k, 0 ≤ s j k := fun j k =>
    (mul_nonneg (Nat.cast_nonneg k.val) hε.le).trans (hs j k).1.le
  have hsr : ∀ j k, s j k ≤ len j := fun j k => (hs j k).2.le.trans (min_le_right ..)
  refine ⟨fun k => γ k.1 (s k.1 k.2), fun k => ⟨h.2.2.2.1 _ _ (hsl ..) (hsr ..), hnp ..⟩, ?_⟩
  intro z hz
  obtain ⟨j, t, ht0, htl, e⟩ := h.2.2.2.2.1 z hz
  have ht : ∃ t ∈ Set.Ico 0 (len j), γ j t = z := by
    rcases htl.lt_or_eq with hh | hh
    · exact ⟨t, ⟨ht0, hh⟩, e⟩
    · exact ⟨0, ⟨le_rfl, h.1 j⟩, (h.2.2.1 j).symm.trans (hh ▸ e)⟩
  obtain ⟨u, hu', rfl⟩ := ht
  obtain ⟨k, hk⟩ := cc_mesh_param hε hu'
  refine ⟨⟨j, k⟩, ?_⟩
  change c2gd (γ j (s j k)) (γ j u) ≤ ε
  refine ((h.2.2.2.2.2.1 j (s j k) u (hsl ..) (hsr ..) hu'.1 hu'.2.le).1.trans
    (min_le_left _ _)).trans ?_
  have ha := (hs j k).1
  have hb := (hs j k).2.trans_le (min_le_left _ _)
  have hc := hk.1
  have hd := hk.2.trans_le (min_le_left _ _)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

-- Raw mask and zero-perimeter helpers reused from the prior attempt.
-- Elimination for the empty index type Fin 0 (a definition, since a `theorem` must land in Prop).
def fin0Out {α : Sort*} (i : Fin 0) : α := absurd i.2 (Nat.not_lt_zero i.val)

-- Measurability of a rotated reference cell (in the library), restated for convenience.
theorem rotCell_meas (δ s : ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) :
    MeasurableSet (SphereLib.Slepian.rotCell δ s V) :=
  SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas (U := V) δ s

-- The north and south reference halves are disjoint (the north has
-- `0 < arcsin x₂`, the south `0 < -arcsin x₂`), hence so are their rotations.
theorem rotCell_NS_disj (δ : ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) :
    Disjoint (SphereLib.Slepian.rotCell δ 1 V) (SphereLib.Slepian.rotCell δ (-1) V) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  set w : Fin 3 → ℝ := Matrix.mulVec V.transpose (SphereLib.Slepian.toSphere p.1 p.2)
  have e1 : w ∈ SphereLib.Slepian.refCell δ 1 := hp1
  have e2 : w ∈ SphereLib.Slepian.refCell δ (-1) := hp2
  unfold SphereLib.Slepian.refCell at e1 e2
  simp only [Set.mem_ofPred_eq] at e1 e2
  have h1 : (0:ℝ) < Real.arcsin (w 2) := by
    have t := e1.2.2.1
    simpa using t
  have h2 : Real.arcsin (w 2) < (0:ℝ) := by
    have t := e2.2.2.1
    have t' : (0:ℝ) < -Real.arcsin (w 2) := by simpa using t
    linarith
  linarith

-- For disjoint halves, the north mask difference is `(Ω ∩ S) ∪ (N \ Ω)`.
theorem symm_common_north (Ω N S : Set (ℝ × ℝ)) (h : Disjoint N S) :
    symmDiff (Ω ∩ (N ∪ S)) N = (Ω ∩ S) ∪ (N \ Ω) := by
  have hNS : ∀ x, x ∈ N → x ∉ S := fun x hxN => Set.disjoint_left.mp h hxN
  ext x
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
  constructor
  · intro hx
    rcases hx with ⟨⟨hΩ, hNS'⟩, hxN⟩ | ⟨hxN, hnot⟩
    · rcases hNS' with hxN' | hxS
      · exact absurd hxN' hxN
      · exact Or.inl ⟨hΩ, hxS⟩
    · exact Or.inr ⟨hxN, fun hΩ => hnot ⟨hΩ, Or.inl hxN⟩⟩
  · intro hx
    rcases hx with ⟨hΩ, hxS⟩ | ⟨hxN, hnotΩ⟩
    · exact Or.inl ⟨⟨hΩ, Or.inr hxS⟩, fun hxN => hNS x hxN hxS⟩
    · exact Or.inr ⟨hxN, fun hboth => hnotΩ hboth.1⟩

-- Under `Disjoint N S`, the south mask symmetric difference is the same common union.
theorem symm_common_south (Ω N S : Set (ℝ × ℝ)) (h : Disjoint N S) :
    symmDiff (Ωᶜ ∩ (N ∪ S)) S = (Ω ∩ S) ∪ (N \ Ω) := by
  have hNS : ∀ x, x ∈ N → x ∉ S := fun x hxN => Set.disjoint_left.mp h hxN
  ext x
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
  constructor
  · intro hx
    rcases hx with ⟨⟨hnotΩ, hNS'⟩, hxS⟩ | ⟨hxS, hnot⟩
    · rcases hNS' with hxN | hxS'
      · exact Or.inr ⟨hxN, hnotΩ⟩
      · exact absurd hxS' hxS
    · refine Or.inl ⟨?_, hxS⟩
      by_contra hneg
      exact hnot ⟨hneg, Or.inr hxS⟩
  · intro hx
    rcases hx with ⟨hΩ, hxS⟩ | ⟨hxN, hnotΩ⟩
    · exact Or.inr ⟨hxS, fun hboth => hboth.1 hΩ⟩
    · exact Or.inl ⟨⟨hnotΩ, Or.inl hxN⟩, fun hxS => hNS x hxN hxS⟩

-- The mask clause of `c2FeetLayout` for a RAW cell `N ∪ S` at a point `z` of `Z` with frame `U z`:
-- the sum of the two symmetric differences is exactly twice the single symmetric difference
-- controlled by `c2MaskOK`, i.e. `2 * K * δ ^ 3`.
theorem mask_raw_cell (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (K ρ : ℝ)
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hmask : c2MaskOK Ω Z U K ρ) (z : Fin 3 → ℝ) (hz : z ∈ Z) (δ : ℝ)
    (hδ0 : 0 < δ) (hδρ : δ < ρ) :
    SphereLib.Slepian.regionArea
        (symmDiff (Ω ∩ (SphereLib.Slepian.rotCell δ 1 (U z) ∪
            SphereLib.Slepian.rotCell δ (-1) (U z)))
          (SphereLib.Slepian.rotCell δ 1 (U z))) +
      SphereLib.Slepian.regionArea
        (symmDiff (Ωᶜ ∩ (SphereLib.Slepian.rotCell δ 1 (U z) ∪
            SphereLib.Slepian.rotCell δ (-1) (U z)))
          (SphereLib.Slepian.rotCell δ (-1) (U z))) ≤ 2 * K * δ ^ 3 := by
  have hdisj : Disjoint (SphereLib.Slepian.rotCell δ 1 (U z))
      (SphereLib.Slepian.rotCell δ (-1) (U z)) :=
    rotCell_NS_disj δ (U z)
  have hA : symmDiff (Ω ∩ (SphereLib.Slepian.rotCell δ 1 (U z) ∪
      SphereLib.Slepian.rotCell δ (-1) (U z)))
        (SphereLib.Slepian.rotCell δ 1 (U z))
      = symmDiff (Ωᶜ ∩ (SphereLib.Slepian.rotCell δ 1 (U z) ∪
          SphereLib.Slepian.rotCell δ (-1) (U z)))
        (SphereLib.Slepian.rotCell δ (-1) (U z)) := by
    rw [symm_common_north Ω _ _ hdisj, symm_common_south Ω _ _ hdisj]
  have h1 : SphereLib.Slepian.regionArea
        (symmDiff (Ω ∩ (SphereLib.Slepian.rotCell δ 1 (U z) ∪
            SphereLib.Slepian.rotCell δ (-1) (U z)))
          (SphereLib.Slepian.rotCell δ 1 (U z))) ≤ K * δ ^ 3 :=
    hmask z hz δ hδ0 hδρ
  rw [← hA]
  have h2 : SphereLib.Slepian.regionArea
        (symmDiff (Ω ∩ (SphereLib.Slepian.rotCell δ 1 (U z) ∪
            SphereLib.Slepian.rotCell δ (-1) (U z)))
          (SphereLib.Slepian.rotCell δ 1 (U z))) +
      SphereLib.Slepian.regionArea
        (symmDiff (Ω ∩ (SphereLib.Slepian.rotCell δ 1 (U z) ∪
            SphereLib.Slepian.rotCell δ (-1) (U z)))
          (SphereLib.Slepian.rotCell δ 1 (U z)))
      = 2 * SphereLib.Slepian.regionArea
          (symmDiff (Ω ∩ (SphereLib.Slepian.rotCell δ 1 (U z) ∪
            SphereLib.Slepian.rotCell δ (-1) (U z)))
            (SphereLib.Slepian.rotCell δ 1 (U z))) := by ring
  rw [h2]
  nlinarith [h1]

-- The degenerate case: P = 0 forces (via the already-checked leaf cc_zero) that Omega is empty or
-- everything, and the empty layout (no cells, no exceptions, no feet) is a valid `c2FeetLayout`.
theorem degenerate_layout (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hmeas : MeasurableSet Ω) (hκ : 0 ≤ κ) (hr : 0 < r) (hρ : 0 < ρ)
    (harcs : c2ArcSystem Z P κ r n γ len) (hfr : c2FrameOK Z U κ r)
    (hmask : c2MaskOK Ω Z U K ρ) (hsep : c2Separates Ω Z)
    (hP : P = 0) :
    ∃ κ' : ℝ, 0 ≤ κ' ∧ c2FeetLayout Ω P κ' := by
  have htriv : (∀ p : ℝ × ℝ, p ∈ Ω) ∨ (∀ p : ℝ × ℝ, p ∉ Ω) :=
    SphereLib.Internal.Region.C2DomainCellCondition.EmptyZeroSetCase.main
      Ω Z P κ r K ρ n γ len U hmeas hκ hr hρ harcs hfr hmask hsep hP
  refine ⟨(0:ℝ), le_refl 0, ?_⟩
  refine ⟨(1:ℝ), (1:ℝ), by norm_num, ?_⟩
  intro δ hδ0 _hδτ
  refine ⟨0, 0, (fun i => fin0Out i), (fun i => fin0Out i), (fun i => fin0Out i), 0,
    (fun i => fin0Out i), ?_⟩
  have hcast : ((0:ℕ) : ℝ) = 0 := by norm_num
  constructor
  · intro i; exact fin0Out i
  constructor
  · intro i; exact fin0Out i
  constructor
  · intro i _j hne; exact fin0Out i
  constructor
  · intro i _j hne; exact fin0Out i
  constructor
  · intro i _j; exact fin0Out i
  constructor
  · intro i; exact fin0Out i
  constructor
  · rw [hcast, hP]; simp
  constructor
  · rw [hcast]; norm_num
  constructor
  · intro i; exact fin0Out i
  constructor
  · intro i; exact fin0Out i
  constructor
  · rw [hcast]
    exact div_nonneg (by norm_num) (le_of_lt hδ0)
  constructor
  · intro k; exact fin0Out k
  · intro θ φ θ' φ' _ _ _ _ hp hq _hdist _hheld
    rcases htriv with hall | hnone
    · exact absurd (hall (θ', φ')) hq
    · exact absurd hp (hnone (θ, φ))

theorem cc_gd_triangle {x y z : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hz : z ⬝ᵥ z = 1) : c2gd x z ≤ c2gd x y + c2gd y z :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle x z y hx hz hy

theorem cc_crossing_net {Ω : Set (ℝ × ℝ)} {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ}
    {len : Fin n → ℝ} {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {P κ r ε : ℝ} (ha : c2ArcSystem Z P κ r n γ len) (hf : c2FrameOK Z U κ r)
    (hs : c2Separates Ω Z) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (N : ℕ) (p : Fin N → ℝ × ℝ), (N : ℝ) ≤ P / ε + n ∧
      (∀ k, 0 < (p k).1 ∧ (p k).1 < Real.pi) ∧
      ∀ (a b : ℝ × ℝ), a ∈ Ω → b ∉ Ω → ε / 2 ≤ SphereLib.Slepian.sphereDist a.1 a.2 b.1 b.2 →
        ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 a.1 a.2 ≤
          3 * SphereLib.Slepian.sphereDist a.1 a.2 b.1 b.2 := by
  have hu : ∀ x ∈ Z, x ⬝ᵥ x = 1 := fun _ hx => cc_frame_unit hf hx
  obtain ⟨y, hy, hycov⟩ := cc_mesh_cover ha hr hε hu
  let N : ℕ := ∑ j : Fin n, ⌈len j / ε⌉₊
  let e : (Σ j : Fin n, Fin ⌈len j / ε⌉₊) ≃ Fin N := finSigmaFinEquiv
  let p := fun k : Fin N => SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.myP
    (y ∘ e.symm) k
  refine ⟨N, p, cc_mesh_count ha.1 ha.2.1 hε, ?_, ?_⟩
  · intro k
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.arccos_mem _ (hy (e.symm k)).2
  · intro a b haΩ hbΩ hd
    obtain ⟨z, hz, haz, _⟩ := hs a b haΩ hbΩ
    obtain ⟨k, hk⟩ := hycov z hz
    refine ⟨e k, ?_⟩
    rw [SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.sphereDist_eq_arccos_dot]
    dsimp [p, SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.myP, Function.comp_def]
    simp only [Equiv.symm_apply_apply]
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.rt_dot _ _ (hu _ (hy k).1) (hy k).2]
    change c2gd (y k) (SphereLib.Slepian.toSphere a.1 a.2) ≤ _
    have hz' : c2gd z (SphereLib.Slepian.toSphere a.1 a.2) ≤
        SphereLib.Slepian.sphereDist a.1 a.2 b.1 b.2 := by
      rwa [c2gd, dotProduct_comm, ← c2gd]
    have ht := cc_gd_triangle (hu _ (hy k).1) (hu _ hz)
      (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.toSphere_norm a.1 a.2)
    have htotal := ht.trans (add_le_add hk hz')
    linarith

theorem cc_rot_preserves_dot {V : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ y) = x ⬝ᵥ y := by
  have ho := (Matrix.mem_specialOrthogonalGroup_iff.mp hV).1
  have hI := (Matrix.mem_orthogonalGroup_iff (R := ℝ) (A := V)).mp ho
  calc
    _ = (V *ᵥ (Vᵀ *ᵥ x)) ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = _ := by rw [Matrix.mulVec_mulVec, hI, Matrix.one_mulVec]

abbrev cc_chord_le :=
  @SphereLib.Internal.Region.C2DomainCellCondition.ZeroArcParametrization.z_chord_le

theorem cc_coord_delta {x y : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (i : Fin 3) : |x i - y i| ≤ c2gd x y := by
  have h := cc_chord_le hx hy
  rw [dist_eq_norm] at h
  apply le_trans _ h
  exact PiLp.norm_apply_le (p := 2)
    (WithLp.toLp 2 x - WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3)) i

theorem cc_angle_of_coords {x : Fin 3 → ℝ} {s : ℝ} (hu : x ⬝ᵥ x = 1)
    (hx0 : 0 ≤ x 0) (h1 : |x 1| ≤ s) (h2 : |x 2| ≤ s) (hs : s ≤ 1 / 2) :
    Real.arccos (x 0) ≤ 2 * s := by
  have hs0 := (abs_nonneg _).trans h1
  have q1 : (x 1) ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hs0])
  have q2 : (x 2) ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hs0])
  rw [Matrix.vec3_dotProduct] at hu
  have hx : Real.sqrt (1 - 2 * s ^ 2) ≤ x 0 :=
    (Real.sqrt_le_left hx0).mpr (by nlinarith)
  calc
    _ ≤ Real.arccos (Real.sqrt (1 - 2 * s ^ 2)) := Real.arccos_le_arccos hx
    _ ≤ Real.arccos (Real.cos (2 * s)) := Real.arccos_le_arccos
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PerpendicularAngleBound.cos_le_sqrt_one_sub s hs0 hs)
    _ = 2 * s := Real.arccos_cos (by linarith) (by linarith [Real.two_le_pi])

theorem cc_coord0_pos {x : Fin 3 → ℝ} (h : Real.arccos (x 0) ≤ 1) : 0 ≤ x 0 := by
  by_contra! hn
  have ha := Real.arccos_le_arccos hn.le
  have he : Real.arccos (0 : ℝ) = Real.pi / 2 := Real.arccos_zero
  linarith [Real.pi_gt_three]

theorem cc_wall_scalar {x y d : ℝ} (hxy : (0 ≤ x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ y))
    (hd : |x - y| ≤ d) : |x| ≤ d := by
  rcases hxy with h | h
  · rw [abs_of_nonneg h.1]
    linarith [(abs_le.mp hd).2, h.2]
  · rw [abs_of_nonpos h.1]
    linarith [(abs_le.mp hd).1, h.2]

theorem cc_wall_core {x y w : Fin 3 → ℝ} {d a κ : ℝ}
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hw : w ⬝ᵥ w = 1)
    (hxy : c2gd x y ≤ d) (hxw : c2gd x w ≤ d) (hd : d ≤ 1 / 4)
    (h0 : 0 ≤ x 0) (hw0 : 0 ≤ w 0) (ha : Real.arccos (w 0) = a)
    (hs : (0 ≤ x 1 ∧ y 1 ≤ 0) ∨ (x 1 ≤ 0 ∧ 0 ≤ y 1))
    (hb : |w 2| ≤ κ * a ^ 2) (hsmall : κ * a ≤ 1 / 8) :
    Real.arccos (x 0) ≤ 3 * d := by
  have hd0 : 0 ≤ d := (Real.arccos_nonneg _).trans hxy
  have ha0 : 0 ≤ a := ha ▸ Real.arccos_nonneg _
  have ht : |x 1| ≤ d := cc_wall_scalar hs ((cc_coord_delta hx hy 1).trans hxy)
  have ht' : |w 1| ≤ 2 * d := by
    have H := abs_sub_abs_le_abs_sub (w 1) (x 1)
    have hdif := (cc_coord_delta hx hw 1).trans hxw
    rw [abs_sub_comm] at hdif
    linarith
  have hba : |w 2| ≤ a / 8 := by
    have h := mul_le_mul_of_nonneg_right hsmall ha0
    calc _ ≤ κ * a ^ 2 := hb
      _ ≤ a / 8 := by nlinarith only [h]
  have ha4 : a ≤ 4 * d := by
    by_contra! hn
    have ht2 : |w 1| ≤ a / 2 := by linarith
    -- Use a bound below `a/2` for both transverse coordinates.
    have hmax : a ≤ 2 * max (2 * d) |w 2| := by
      by_cases hlarge : 1 / 2 < max (2 * d) |w 2|
      · have hwlarge : 1 / 2 < |w 2| := (lt_max_iff.mp hlarge).resolve_left (by linarith)
        have hap := Real.arccos_le_pi (w 0)
        rw [ha] at hap
        linarith [Real.pi_lt_four]
      · rw [← ha]
        exact cc_angle_of_coords hw hw0 (ht'.trans (le_max_left ..))
          (le_max_right ..) (le_of_not_gt hlarge)
    rcases le_total (2 * d) |w 2| with hh | hh
    · rw [max_eq_right hh] at hmax
      linarith
    · rw [max_eq_left hh] at hmax
      linarith
  have hx2 : |x 2| ≤ 3 * d / 2 := by
    have H := abs_sub_abs_le_abs_sub (x 2) (w 2)
    have h := (cc_coord_delta hx hw 2).trans hxw
    linarith
  have ht2 : |x 1| ≤ 3 * d / 2 := by linarith
  have he := cc_angle_of_coords hx h0 ht2 hx2 (by linarith : 3 * d / 2 ≤ 1 / 2)
  linarith

theorem cc_wall {Z : Set (Fin 3 → ℝ)} {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {κ r d : ℝ} (hf : c2FrameOK Z U κ r) {f z x y : Fin 3 → ℝ}
    (hfZ : f ∈ Z) (hzZ : z ∈ Z) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hxy : c2gd x y ≤ d) (hxz : c2gd x z ≤ d) (hd : d ≤ 1 / 4)
    (hclose : c2gd f z ≤ min r (3 / 4)) (hκclose : κ * c2gd f z ≤ 1 / 8)
    (hs : let u := ((U f)ᵀ *ᵥ x) 1; let v := ((U f)ᵀ *ᵥ y) 1
      (0 ≤ u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ v)) : c2gd f x ≤ 3 * d := by
  let R := fun w => (U f)ᵀ *ᵥ w
  have hdot := cc_rot_preserves_dot (hf.1 f hfZ)
  have hgd (u v : Fin 3 → ℝ) : c2gd (R u) (R v) = c2gd u v := by
    exact congrArg Real.arccos (hdot u v)
  have h0 (w : Fin 3 → ℝ) : (R w) 0 = f ⬝ᵥ w := by
    simp only [R, Matrix.mulVec, Matrix.transpose_apply, hf.2.1 f hfZ]
  have ha0 (w : Fin 3 → ℝ) : Real.arccos ((R w) 0) = c2gd f w := by rw [h0]; rfl
  have hx0 : 0 ≤ (R x) 0 := by
    apply cc_coord0_pos
    rw [ha0]
    have ht := cc_gd_triangle (cc_frame_unit hf hfZ) (cc_frame_unit hf hzZ) hx
    have he : c2gd z x = c2gd x z := congrArg Real.arccos (dotProduct_comm z x)
    rw [he] at ht
    linarith [hclose.trans (min_le_right _ _)]
  have hz0 : 0 ≤ (R z) 0 := cc_coord0_pos (by
    rw [ha0]
    linarith [hclose.trans (min_le_right _ _)])
  have hb := (hf.2.2 f hfZ z hzZ (hclose.trans (min_le_left _ _))).2
  have hbn : |(R z) 2| ≤ κ * c2gd f z ^ 2 := by
    simpa [R, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm] using hb
  rw [← ha0 x]
  exact cc_wall_core ((hdot x x).trans hx) ((hdot y y).trans hy)
    ((hdot z z).trans (cc_frame_unit hf hzZ)) ((hgd x y).trans_le hxy)
    ((hgd x z).trans_le hxz) hd hx0 hz0 (ha0 z) hs hbn hκclose

theorem cc_total_grid_count {n : ℕ} {len : Fin n → ℝ} {P δ : ℝ}
    (hL : ∀ j, 0 < len j) (hP : P = ∑ j, len j) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let m : Fin n → ℕ := fun j => ⌊len j / δ⌋₊ - 1
    |((∑ j, m j : ℕ) : ℝ) - P / δ| ≤ 2 * n ∧
      ((∑ j, (m j + 1) : ℕ) : ℝ) ≤ (P + n) / δ := by
  dsimp
  let m : Fin n → ℕ := fun j => ⌊len j / δ⌋₊ - 1
  have hcount (j : Fin n) := cc_grid_count (len j) δ (hL j) hδ
  have hC : (∑ _ : Fin n, (2 : ℝ)) = 2 * n := by simp [mul_comm]
  have hC' : (∑ _ : Fin n, (1 : ℝ)) = n := by simp
  have hlo : (∑ j, (m j : ℝ)) ≤ P / δ := by
    rw [hP, Finset.sum_div]
    exact Finset.sum_le_sum (fun j _ => (hcount j).1)
  have hhi : P / δ ≤ (∑ j, (m j : ℝ)) + 2 * n := by
    rw [hP, Finset.sum_div, ← hC, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => (hcount j).2.le)
  change |((∑ j, m j : ℕ) : ℝ) - P / δ| ≤ 2 * n ∧
      ((∑ j, (m j + 1) : ℕ) : ℝ) ≤ (P + n) / δ
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, hC']
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith
  · rw [add_div]
    have hn : (n : ℝ) ≤ n / δ := (le_div_iff₀ hδ).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact add_le_add hlo hn

theorem cc_mask_stable_one {Ω A B N : Set (ℝ × ℝ)}
    (hΩ : MeasurableSet Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hN : MeasurableSet N) :
    SphereLib.Slepian.regionArea (symmDiff (Ω ∩ B) N) ≤
      SphereLib.Slepian.regionArea (symmDiff (Ω ∩ A) N) +
        SphereLib.Slepian.regionArea (symmDiff A B) := by
  have h : symmDiff (Ω ∩ B) N ⊆ symmDiff (Ω ∩ A) N ∪ symmDiff A B := by
    intro x
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union]
    tauto
  have h₀ := (hΩ.inter hB).symmDiff hN
  have h₁ := (hΩ.inter hA).symmDiff hN
  have h₂ := hA.symmDiff hB
  have H := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.regionArea_mono h h₀ (h₁.union h₂)
  exact H.trans (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.regionArea_union_le _ _ h₁ h₂)

theorem cc_regular_mask {Ω : Set (ℝ × ℝ)} {Z : Set (Fin 3 → ℝ)}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {K ρ δ E : ℝ}
    (hΩ : MeasurableSet Ω) (hmask : c2MaskOK Ω Z U K ρ) {z : Fin 3 → ℝ} (hz : z ∈ Z)
    (hδ : 0 < δ) (hδρ : δ < ρ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (hE : SphereLib.Slepian.regionArea (symmDiff
      (SphereLib.Slepian.rotCell δ 1 (U z) ∪ SphereLib.Slepian.rotCell δ (-1) (U z)) B) ≤ E) :
    SphereLib.Slepian.regionArea (symmDiff (Ω ∩ B) (SphereLib.Slepian.rotCell δ 1 (U z))) +
      SphereLib.Slepian.regionArea (symmDiff (Ωᶜ ∩ B) (SphereLib.Slepian.rotCell δ (-1) (U z))) ≤
        2 * K * δ ^ 3 + 2 * E := by
  have hn := rotCell_meas δ 1 (U z)
  have hs := rotCell_meas δ (-1) (U z)
  have h₁ := cc_mask_stable_one hΩ (hn.union hs) hB hn
  have h₂ := cc_mask_stable_one hΩ.compl (hn.union hs) hB hs
  have h₃ := mask_raw_cell Ω Z K ρ U hmask z hz δ hδ hδρ
  linarith

-- Geometric data for one scale.  The final field is an exact wall property, not an area inequality.
def ccScaleData (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ))
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (P κ r C B δ : ℝ) : Prop :=
  ∃ (m e N : ℕ) (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ))
      (z : Fin m → Fin 3 → ℝ) (f : Fin N → Fin 3 → ℝ),
    (∀ i, MeasurableSet (cell i)) ∧ (∀ j, MeasurableSet (exc j)) ∧
    Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧
    Pairwise (fun i j => Disjoint (exc i) (exc j)) ∧ (∀ i j, Disjoint (cell i) (exc j)) ∧
    (∀ i, z i ∈ Z) ∧ |(m : ℝ) - P / δ| ≤ C ∧ (e : ℝ) ≤ C ∧
    (∀ j, SphereLib.Slepian.regionArea (exc j) ≤ C * δ ^ 2) ∧
    (∀ i, SphereLib.Slepian.regionArea (symmDiff
      (SphereLib.Slepian.rotCell δ 1 (U (z i)) ∪ SphereLib.Slepian.rotCell δ (-1) (U (z i)))
      (cell i)) ≤ B * δ ^ 3) ∧
    (N : ℝ) ≤ C / δ ∧ (∀ k, f k ∈ Z ∧ |f k 2| < 1) ∧
    (∀ a b : ℝ × ℝ, 0 ≤ a.1 → a.1 ≤ Real.pi → 0 ≤ b.1 → b.1 ≤ Real.pi → a ∈ Ω → b ∉ Ω →
      SphereLib.Slepian.sphereDist a.1 a.2 b.1 b.2 < δ / 2 →
      ¬ ((∃ i, a ∈ cell i ∧ b ∈ cell i) ∨ (∃ j, a ∈ exc j ∧ b ∈ exc j)) →
      ∃ (k : Fin N) (w : Fin 3 → ℝ), w ∈ Z ∧
        c2gd (SphereLib.Slepian.toSphere a.1 a.2) w ≤ SphereLib.Slepian.sphereDist a.1 a.2 b.1 b.2 ∧
        c2gd (f k) w ≤ min r (3 / 4) ∧ κ * c2gd (f k) w ≤ 1 / 8 ∧
        (let u := ((U (f k))ᵀ *ᵥ SphereLib.Slepian.toSphere a.1 a.2) 1
         let v := ((U (f k))ᵀ *ᵥ SphereLib.Slepian.toSphere b.1 b.2) 1
         (0 ≤ u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ v)))

theorem cc_assemble_of_scaleData {Ω : Set (ℝ × ℝ)} {Z : Set (Fin 3 → ℝ)}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {P κ r K ρ τ C B : ℝ}
    (hΩ : MeasurableSet Ω) (hf : c2FrameOK Z U κ r) (hm : c2MaskOK Ω Z U K ρ)
    (hρ : 0 < ρ) (hτ : 0 < τ)
    (hdata : ∀ δ, 0 < δ → δ < τ → ccScaleData Ω Z U P κ r C B δ) : c2FeetLayout Ω P 1 := by
  refine ⟨min τ (min ρ (1 / 2)), max C (2 * K + 2 * B), by positivity, ?_⟩
  intro δ hδ hδτ
  have hδρ := hδτ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ2 := hδτ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨m,e,N,cell,exc,z,f,hcm,hem,hcd,hed,hced,hz,hmc,hec,hea,herr,hn,hfZ,hwall⟩ :=
    hdata δ hδ (hδτ.trans_le (min_le_left _ _))
  let p := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.myP f
  refine ⟨m, e, cell, U ∘ z, exc, N, p, hcm, hem, hcd, hed, hced, fun i => hf.1 _ (hz i),
    hmc.trans (le_max_left ..), hec.trans (le_max_left ..), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hea i).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  · intro i
    have H := cc_regular_mask hΩ hm (hz i) hδ hδρ (hcm i) (herr i)
    have heq : 2 * K * δ ^ 3 + 2 * (B * δ ^ 3) = (2 * K + 2 * B) * δ ^ 3 := by ring
    rw [heq] at H
    simpa only [mul_one, Function.comp_apply] using
      H.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · exact hn.trans (div_le_div_of_nonneg_right (le_max_left ..) hδ.le)
  · intro k
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.arccos_mem _ (hfZ k).2
  · intro θ φ θ' φ' hθ hθπ hθ' hθπ' ha hb hd hsplit
    obtain ⟨k,w,hw,hxw,hfw,hκfw,hs⟩ := hwall (θ,φ) (θ',φ') hθ hθπ hθ' hθπ' ha hb hd hsplit
    refine ⟨k, ?_⟩
    have hxy : c2gd (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') =
        SphereLib.Slepian.sphereDist θ φ θ' φ' :=
      (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.sphereDist_eq_arccos_dot ..).symm
    have H := cc_wall hf (hfZ k).1 hw
      (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.toSphere_norm θ φ)
      (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.toSphere_norm θ' φ') hxy.le hxw
      (by linarith : SphereLib.Slepian.sphereDist θ φ θ' φ' ≤ 1 / 4) hfw hκfw hs
    rw [SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.sphereDist_eq_arccos_dot]
    dsimp [p, SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.myP]
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.rt_dot _ _
      (cc_frame_unit hf (hfZ k).1) (hfZ k).2]
    exact H

theorem cc_assemble_of_tinyScaleData {Ω : Set (ℝ × ℝ)} {Z : Set (Fin 3 → ℝ)}
    {U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {P κ r K ρ τ C B : ℝ}
    (hΩ : MeasurableSet Ω) (hf : c2FrameOK Z U κ r) (hm : c2MaskOK Ω Z U K ρ)
    {n : ℕ} {γ : Fin n → ℝ → Fin 3 → ℝ} {len : Fin n → ℝ}
    (harc : c2ArcSystem Z P κ r n γ len) (hsep : c2Separates Ω Z)
    (hr : 0 < r) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hdata : ∀ δ, 0 < δ → δ < τ → ccTinyScaleData Ω Z U P κ r C B δ) : c2FeetLayout Ω P 1 := by
  let C' := max C (max (2 * K + 2 * B) (C + 8 * P + n))
  have hC : C ≤ C' := le_max_left ..
  have hB : 2 * K + 2 * B ≤ C' := (le_max_left ..).trans (le_max_right ..)
  have hN : C + 8 * P + n ≤ C' := (le_max_right ..).trans (le_max_right ..)
  refine ⟨min τ (min ρ (1 / 2)), C', by positivity, ?_⟩
  intro δ hδ hδτ
  have hδρ := hδτ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ2 := hδτ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨m,e,N,cell,exc,z,f,hcm,hem,hcd,hed,hced,hz,hmc,hec,hea,herr,hn,hfZ,hwall⟩ :=
    hdata δ hδ (hδτ.trans_le (min_le_left _ _))
  let p := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.myP f
  obtain ⟨M, q, hM, hq, hpays⟩ := cc_crossing_net harc hf hsep hr (by positivity : 0 < δ / 8)
  let pq : Fin (N + M) → ℝ × ℝ := Fin.addCases p q
  refine ⟨m, e, cell, U ∘ z, exc, N + M, pq, hcm, hem, hcd, hed, hced,
    fun i => hf.1 _ (hz i), hmc.trans hC, hec.trans hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hea i).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  · intro i
    have H := cc_regular_mask hΩ hm (hz i) hδ hδρ (hcm i) (herr i)
    have heq : 2 * K * δ ^ 3 + 2 * (B * δ ^ 3) = (2 * K + 2 * B) * δ ^ 3 := by ring
    rw [heq] at H
    simpa only [mul_one, Function.comp_apply] using
      H.trans (mul_le_mul_of_nonneg_right hB (by positivity))
  · rw [Nat.cast_add]
    have hM' : (M : ℝ) ≤ (8 * P + n) / δ := by
      have hδ1 : δ ≤ 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have hn' : (n : ℝ) ≤ n / δ := (le_div_iff₀ hδ).mpr (by simpa using hmul)
      have heq : P / (δ / 8) = (8 * P) / δ := by ring
      rw [heq] at hM
      rw [add_div]
      exact hM.trans (add_le_add (le_refl _) hn')
    have hsum := add_le_add hn hM'
    rw [← add_div] at hsum
    have hc : C + (8 * P + (n : ℝ)) ≤ C' := by simpa only [add_assoc] using hN
    exact hsum.trans (div_le_div_of_nonneg_right hc hδ.le)
  · refine Fin.addCases (fun k => ?_) (fun k => ?_)
    · have hh : pq (Fin.castAdd M k) = p k := by simp [pq]
      rw [hh]
      exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.arccos_mem _ (hfZ k).2
    · simpa [pq] using hq k
  · intro θ φ θ' φ' hθ hθπ hθ' hθπ' ha hb hd hsplit
    by_cases hsmall : SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 16
    · obtain ⟨k,w,hw,hxw,hfw,hκfw,hs⟩ :=
        hwall (θ,φ) (θ',φ') hθ hθπ hθ' hθπ' ha hb hsmall hsplit
      refine ⟨Fin.castAdd M k, ?_⟩
      have hh : pq (Fin.castAdd M k) = p k := by simp [pq]
      rw [hh]
      have hxy : c2gd (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') =
          SphereLib.Slepian.sphereDist θ φ θ' φ' :=
        (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.sphereDist_eq_arccos_dot ..).symm
      have H := cc_wall hf (hfZ k).1 hw
        (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.toSphere_norm θ φ)
        (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.toSphere_norm θ' φ') hxy.le hxw
        (by linarith : SphereLib.Slepian.sphereDist θ φ θ' φ' ≤ 1 / 4) hfw hκfw hs
      rw [SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.sphereDist_eq_arccos_dot]
      dsimp [p, SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.myP]
      rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly.rt_dot _ _
        (cc_frame_unit hf (hfZ k).1) (hfZ k).2]
      exact H
    · have hlarge : δ / 8 / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := by
        linarith [le_of_not_gt hsmall]
      obtain ⟨k, hk⟩ := hpays (θ, φ) (θ', φ') ha hb hlarge
      exact ⟨Fin.natAdd N k, by simpa [pq] using hk⟩


theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
      (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
    MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∀ τ C B : ℝ, 0 < τ → (∀ δ : ℝ, 0 < δ → δ < τ → ccTinyScaleData Ω Z U P κ r C B δ) → c2FeetLayout Ω P 1 := by
  intro Ω Z P κ r K ρ n γ len U hΩ hκ hr hρ hA hF hM hS τ C B hτ hd
  exact cc_assemble_of_tinyScaleData hΩ hF hM hA hS hr hρ hτ hd


end SphereLib.Internal.Region.C2DomainCellCondition.FootCellCount
