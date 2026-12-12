import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.C2DomainCrossingBound
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs

/-! leaf PGCELLS_whole_pn_layout_pn_feet_pf_sep of blueprint PGCELLS_whole_pn_layout_pn_feet -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointSeparation

theorem pfsep_chord_arccos (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.chord x y ≤
      Real.arccos (x ⬝ᵥ y) := by
  apply (sq_le_sq₀ (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.chord_nonneg x y) (Real.arccos_nonneg _)).mp
  rw [SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.chord_sq,
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_sub_self, hx, hy]
  have h := abs_le.mp (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_abs_le_one x y hx hy)
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.arccos (x ⬝ᵥ y))
  rw [Real.cos_arccos h.1 h.2] at hc
  linarith

-- A one-sided estimate: y may be zero, including at the common vertex.
theorem pfsep_quadratic (d x y : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (d * (2 - d) * x) ^ 2 ≤ (x - y) ^ 2 + 4 * (d * x) * (d * y) := by
  let b := d * (2 - d)
  let c := 1 - 2 * d ^ 2
  have hb : 0 ≤ b := mul_nonneg hd (by linarith)
  have hb1 : b ≤ 1 := by dsimp [b]; nlinarith only [sq_nonneg (1 - d)]
  have hB : b ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hb zero_le_one).mpr hb1
  change (b * x) ^ 2 ≤ _
  by_cases hc : 0 ≤ c
  · have hd8 : d ≤ 4 / 5 := by
      dsimp [c] at hc
      by_contra! h
      have hh := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hd).mpr h
      nlinarith only [hc, hh]
    have hbc : 0 ≤ 1 - (b ^ 2 + c ^ 2) := by
      have hr : 1 - (b ^ 2 + c ^ 2) = d ^ 3 * (4 - 5 * d) := by dsimp [b, c]; ring
      rw [hr]
      exact mul_nonneg (pow_nonneg hd _) (by linarith)
    have hh := mul_nonneg hbc (sq_nonneg x)
    have hc2 : (x - y) ^ 2 + 4 * (d * x) * (d * y) - (b * x) ^ 2 =
        (y - c * x) ^ 2 + (1 - (b ^ 2 + c ^ 2)) * x ^ 2 := by dsimp [c]; ring
    linarith only [hc2, hh, sq_nonneg (y - c * x)]
  · have hh := mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg x)
    have hxy := mul_nonneg (mul_nonneg (neg_nonneg.mpr (le_of_not_ge hc)) hx) hy
    have hc2 : (x - y) ^ 2 + 4 * (d * x) * (d * y) - (b * x) ^ 2 =
        y ^ 2 - 2 * (c * x) * y + (1 - b ^ 2) * x ^ 2 := by dsimp [c]; ring
    nlinarith only [hc2, hh, hxy, sq_nonneg y]

theorem pfsep_coefficient (A d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (hA : 7 / 4 + 1 / d ≤ A) : (3 / 2 : ℝ) < A * (d * (2 - d)) := by
  have hAd : 7 / 4 * d + 1 ≤ A * d := by
    have h := mul_le_mul_of_nonneg_right hA hd.le
    rw [add_mul, one_div, inv_mul_cancel₀ hd.ne'] at h
    exact h
  have hh := mul_le_mul_of_nonneg_right hAd (show 0 ≤ 2 - d by linarith)
  have hp : 0 ≤ d * (5 / 2 - 7 / 4 * d) := mul_nonneg hd.le (by linarith)
  nlinarith only [hh, hp]

abbrev PSVec := Fin 3 → ℝ
abbrev PSIdx (n : ℕ) := Fin (n + 3)
abbrev psStep (n : ℕ) := finRotate (n + 3)
noncomputable abbrev psN := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm
noncomputable abbrev psT := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng
noncomputable abbrev psL := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen
noncomputable abbrev psPt := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt
noncomputable abbrev psK := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK
noncomputable abbrev psChord := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.chord
noncomputable abbrev psBack {n : ℕ} (v : PSIdx n → PSVec) :=
  SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.back v
abbrev psUnit {n : ℕ} (v : PSIdx n → PSVec) := ∀ i, v i ⬝ᵥ v i = 1
abbrev psGood {n : ℕ} (v : PSIdx n → PSVec) :=
  ∀ i, -1 < v i ⬝ᵥ v (psStep n i) ∧ v i ⬝ᵥ v (psStep n i) < 1
abbrev psFar {n : ℕ} (v : PSIdx n → PSVec) :=
  SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.farCones v
abbrev psNear {n : ℕ} (v : PSIdx n → PSVec) :=
  SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.nearCones v
noncomputable abbrev psD (x : ℝ) :=
  SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.turnSin x

theorem pfsep_chord_comm (x y : PSVec) : psChord x y = psChord y x := dist_comm _ _

theorem pfsep_turn_chord (b u w : PSVec) (hb : b ⬝ᵥ b = 1) (hu : u ⬝ᵥ u = 1)
    (hw : w ⬝ᵥ w = 1) (hub : u ⬝ᵥ b = 0) (hwb : w ⬝ᵥ b = 0)
    (d r t : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hd2 : 2 * d ^ 2 = 1 - u ⬝ᵥ w)
    (hr : 0 ≤ Real.sin r) (ht : 0 ≤ Real.sin t) :
    d * (2 - d) * Real.sin r ≤
      psChord (Real.cos r • b + Real.sin r • u) (Real.cos t • b + Real.sin t • w) := by
  apply (sq_le_sq₀ (mul_nonneg (mul_nonneg hd (by linarith)) hr)
    (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.chord_nonneg _ _)).mp
  rw [SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.chord_turn
    b u w hb hu hw hub hwb d r t hd2]
  linarith only [pfsep_quadratic d (Real.sin r) (Real.sin t) hd hd1 hr ht,
    sq_nonneg (Real.cos r - Real.cos t)]

theorem pfsep_turn_data {n : ℕ} {v : PSIdx n → PSVec} (hu : psUnit v) (he : psGood v)
    (hn : psNear v) (i : PSIdx n) :
    let d := psD (psN n v i ⬝ᵥ psN n v (psStep n i))
    0 < d ∧ d ≤ 1 ∧ 7 / 4 + 1 / d ≤ psK n v - 1 / 4 ∧
      2 * d ^ 2 = 1 - psBack v i ⬝ᵥ psT n v (psStep n i) := by
  let j := psStep n i
  let X := psN n v i ⬝ᵥ psN n v j
  obtain ⟨hU, _, hUV⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.turn_vectors hu he i
  obtain ⟨hM, _, hV, _, _⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he j
  have hN := (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he i).1
  have hX : X ≤ 1 := le_of_abs_le
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_abs_le_one _ _ hN hM)
  have hlX : -1 < X := by
    have hv := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_ne_one hU hV
      (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.turn_distinct hu he i (hn i))
    rw [hUV] at hv
    change -X < 1 at hv
    linarith
  have htrim := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.trim_turn v i
  change 2 + 1 / psD X ≤ psK n v at htrim
  refine ⟨SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.turnSin_pos hlX,
    Real.sin_le_one _, by linarith only [htrim], ?_⟩
  rw [hUV]
  simpa only [sub_neg_eq_add] using
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.turnSin_sq hlX.le hX

theorem pfsep_sine_margin (A b L : ℝ) (hA : 0 < A) (hb : 0 < b)
    (hAb : (3 / 2 : ℝ) < A * b) (hL : L < Real.pi) :
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ r, A * δ ≤ r → r ≤ L →
      3 * δ / 2 < b * Real.sin r := by
  let c := b / (3 / 2)
  have hc : 0 < c := div_pos hb (by norm_num)
  have hAc : 1 < A * c := by dsimp [c]; linarith only [hAb]
  obtain ⟨τ, hτ, h⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.near_pair_numeric
      A c L L hA hc hAc hL hL
  refine ⟨τ, hτ, fun δ hδ hδτ r hr hrL => ?_⟩
  have hm := (h δ hδ hδτ r r hr hrL hr hrL).1
  dsimp [c] at hm
  linarith only [hm]

theorem pfsep_turn_chord_either (b u w : PSVec) (hb : b ⬝ᵥ b = 1) (hu : u ⬝ᵥ u = 1)
    (hw : w ⬝ᵥ w = 1) (hub : u ⬝ᵥ b = 0) (hwb : w ⬝ᵥ b = 0)
    (d r t δ : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hd2 : 2 * d ^ 2 = 1 - u ⬝ᵥ w)
    (hr : 0 ≤ Real.sin r) (ht : 0 ≤ Real.sin t)
    (hm : 3 * δ / 2 < d * (2 - d) * Real.sin r ∨ 3 * δ / 2 < d * (2 - d) * Real.sin t) :
    3 * δ / 2 < psChord (Real.cos r • b + Real.sin r • u) (Real.cos t • b + Real.sin t • w) := by
  rcases hm with hm | hm
  · exact hm.trans_le (pfsep_turn_chord b u w hb hu hw hub hwb d r t hd hd1 hd2 hr ht)
  · rw [pfsep_chord_comm]
    exact hm.trans_le (pfsep_turn_chord b w u hb hw hu hwb hub d t r hd hd1
      (by rwa [dotProduct_comm w u]) ht hr)

theorem pfsep_adjacent {n : ℕ} {v : PSIdx n → PSVec} (hu : psUnit v) (he : psGood v)
    (hn : psNear v) (i : PSIdx n) :
    let j := psStep n i
    let A := psK n v - 1 / 4
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ s t,
      0 ≤ s → s ≤ psL n v i → 0 ≤ t → t ≤ psL n v j →
      (A * δ ≤ psL n v i - s ∨ A * δ ≤ t) →
      3 * δ / 2 < psChord (psPt n v i s) (psPt n v j t) := by
  let j := psStep n i
  let A := psK n v - 1 / 4
  let d := psD (psN n v i ⬝ᵥ psN n v j)
  obtain ⟨hd, hd1, hAd, hd2⟩ := pfsep_turn_data hu he hn i
  change 0 < d at hd
  change d ≤ 1 at hd1
  change 7 / 4 + 1 / d ≤ A at hAd
  change 2 * d ^ 2 = 1 - psBack v i ⬝ᵥ psT n v j at hd2
  have hA : 0 < A := by linarith only [hAd, one_div_pos.mpr hd]
  have hb : 0 < d * (2 - d) := mul_pos hd (by linarith only [hd1])
  have hAb := pfsep_coefficient A d hd hd1 hAd
  have hi := (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_length he i).2
  have hj := (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_length he j).2
  obtain ⟨τ, hτ, hm⟩ := pfsep_sine_margin A (d * (2 - d)) (max (psL n v i) (psL n v j))
    hA hb hAb (max_lt hi hj)
  refine ⟨τ, hτ, fun δ hδ hδτ s t hs hsL ht htL htrim => ?_⟩
  let r := psL n v i - s
  have hr : 0 ≤ r := sub_nonneg.mpr hsL
  have hrL : r ≤ psL n v i := sub_le_self _ hs
  have hsinr := Real.sin_nonneg_of_nonneg_of_le_pi hr (hrL.trans hi.le)
  have hsint := Real.sin_nonneg_of_nonneg_of_le_pi ht (htL.trans hj.le)
  have hpt : psPt n v i s = Real.cos r • v j + Real.sin r • psBack v i := by
    have e := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.backward_point hu he i r
    change psPt n v i (psL n v i - r) = _ at e
    rwa [show psL n v i - r = s by dsimp [r]; ring] at e
  obtain ⟨hU, hUb, _⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.turn_vectors hu he i
  obtain ⟨_, _, hV, hVb, _⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he j
  change 3 * δ / 2 < psChord (psPt n v i s) (Real.cos t • v j + Real.sin t • psT n v j)
  rw [hpt]
  apply pfsep_turn_chord_either (v j) (psBack v i) (psT n v j) (hu j) hU hV hUb hVb
    d r t δ hd.le hd1 hd2 hsinr hsint
  exact htrim.imp (fun h => hm δ hδ hδτ r h (hrL.trans (le_max_left _ _)))
    (fun h => hm δ hδ hδτ t h (htL.trans (le_max_right _ _)))

theorem pfsep_arc_pair {n : ℕ} {v : PSIdx n → PSVec} (hu : psUnit v) (he : psGood v)
    (hf : psFar v) (hn : psNear v) (i j : PSIdx n) :
    ∃ τ > 0, i ≠ j → ∀ δ, 0 < δ → δ < τ → ∀ r t,
      (psK n v - 1 / 4) * δ ≤ r → (psK n v - 1 / 4) * δ ≤ psL n v i - r →
      0 ≤ t → t ≤ psL n v j → 3 * δ / 2 < psChord (psPt n v i r) (psPt n v j t) := by
  have hK := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgK_ge_two n v
  have hA : 0 ≤ psK n v - 1 / 4 := by linarith only [hK]
  by_cases hij : i = j
  · exact ⟨1, zero_lt_one, fun h => (h hij).elim⟩
  by_cases hnext : j = psStep n i
  · subst j
    obtain ⟨τ, hτ, h⟩ := pfsep_adjacent hu he hn i
    refine ⟨τ, hτ, fun _ δ hδ hδτ r t hr hr' ht htL => ?_⟩
    have h0 := mul_nonneg hA hδ.le
    exact h δ hδ hδτ r t (h0.trans hr) (by linarith only [hr', h0]) ht htL (Or.inl hr')
  by_cases hprev : i = psStep n j
  · subst i
    obtain ⟨τ, hτ, h⟩ := pfsep_adjacent hu he hn j
    refine ⟨τ, hτ, fun _ δ hδ hδτ r t hr hr' ht htL => ?_⟩
    have h0 := mul_nonneg hA hδ.le
    rw [pfsep_chord_comm]
    exact h δ hδ hδτ t r ht htL (h0.trans hr) (by linarith only [hr', h0]) (Or.inr hr)
  · obtain ⟨τ, hτ, h⟩ :=
      SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.far_edges hu he i j
        (hf i j hij hnext hprev)
    refine ⟨τ, hτ, fun _ δ hδ hδτ r t hr hr' ht htL => ?_⟩
    have h0 := mul_nonneg hA hδ.le
    exact (by linarith only [hδτ, hδ] : 3 * δ / 2 < 2 * τ).trans_le
      (h r t (h0.trans hr) (by linarith only [hr', h0]) ht htL)

theorem pfsep_from_cones {n : ℕ} {v : PSIdx n → PSVec} (hu : psUnit v) (he : psGood v)
    (hf : psFar v) (hn : psNear v) : pfSep n v := by
  classical
  choose τ hτ h using fun p : PSIdx n × PSIdx n => pfsep_arc_pair hu he hf hn p.1 p.2
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  refine ⟨τ m, hτ m, ?_⟩
  intro δ hδ hδτ σ hσ i k hk θ φ hc j hij t ht htL
  obtain ⟨r, hr, hr', hfoot⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.cell_foot
      hu he hδ hσ hk hc
  have hgap := h (i, j) (Ne.symm hij) δ hδ (hδτ.trans_le (hm (i, j) (Finset.mem_univ _))) r t hr hr' ht htL
  let x := SphereLib.Slepian.toSphere θ φ
  have htri := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.chord_triangle
    (psPt n v i r) x (psPt n v j t)
  have hcell : psChord (psPt n v i r) x < δ := hfoot
  have hclose : δ / 2 < psChord (psPt n v j t) x := by linarith only [hgap, htri, hcell]
  exact hclose.trans_le (pfsep_chord_arccos _ _
    (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.pt_data hu he j t).1
    (SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ φ))

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
    let nx : Fin (n + 3) → Fin (n + 3) := finRotate (n + 3)
    let cone : Fin (n + 3) → Set (Fin 3 → ℝ) := fun i =>
      {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v i + t • v (nx i)}
    (∀ i, v i ⬝ᵥ v i = 1) → (∀ i, -1 < v i ⬝ᵥ v (nx i) ∧ v i ⬝ᵥ v (nx i) < 1) →
    (∀ i j, i ≠ j → j ≠ nx i → i ≠ nx j → cone i ∩ cone j = {0}) →
    (∀ i, cone i ∩ cone (nx i) = {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • v (nx i)}) →
    (∀ i, Matrix.det ![q, v i, v (nx i)] ≠ 0) →
    let crosses : (Fin 3 → ℝ) → Fin (n + 3) → Prop := fun x i =>
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) + b • v i + c • v (nx i)
    let Ω : Set (ℝ × ℝ) := {p | Odd (Nat.card {i // crosses (SphereLib.Slepian.toSphere p.1 p.2) i})}
    let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (nx i))
    pfSep n v := by
  intro n v q nx cone hu he hf hn _ crosses Ω P
  exact pfsep_from_cones hu he hf hn


end SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointSeparation
