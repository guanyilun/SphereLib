import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
import SphereLib.Internal.Region.C2DomainCrossingBound
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs

/-! leaf PGCELLS_whole_pn_layout_pn_feet_pf_cross of blueprint PGCELLS_whole_pn_layout_pn_feet -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.BoundaryCrossingFootpoint

noncomputable abbrev PGP := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt
noncomputable abbrev PGL := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen
noncomputable abbrev PGT := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng

theorem dot_self_pos_of_ne {p : Fin 3 → ℝ} (hp : p ≠ 0) : 0 < p ⬝ᵥ p := by
  have hsum : p ⬝ᵥ p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  by_contra! h
  rw [hsum] at h
  have a0 : p 0 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  have a1 : p 1 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)]
  have a2 : p 2 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  apply hp
  funext j
  fin_cases j
  · exact sq_eq_zero_iff.mp (le_antisymm a0 (sq_nonneg _))
  · exact sq_eq_zero_iff.mp (le_antisymm a1 (sq_nonneg _))
  · exact sq_eq_zero_iff.mp (le_antisymm a2 (sq_nonneg _))

theorem sqrt_mul_nonneg (M b : ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b) :
    Real.sqrt M * b = Real.sqrt (M * b ^ 2) := by
  rw [Real.sqrt_mul hM, Real.sqrt_sq hb]

theorem sqrt_mul_le {M b R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hb : 0 ≤ b)
    (h : M * b ^ 2 ≤ R ^ 2) : Real.sqrt M * b ≤ R := by
  rw [sqrt_mul_nonneg M b hM hb]
  exact Real.sqrt_le_iff.mpr ⟨hR, h⟩

theorem sqrt_mul_le_neg {M b R : ℝ} (hM : 0 ≤ M) (hR : R ≤ 0) (hb : b ≤ 0)
    (h : R ^ 2 ≤ M * b ^ 2) : Real.sqrt M * b ≤ R := by
  have hz : Real.sqrt M * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hb
  have hz2 : (Real.sqrt M * b) ^ 2 = M * b ^ 2 := by rw [mul_pow, Real.sq_sqrt hM]
  have hle : R ^ 2 ≤ (Real.sqrt M * b) ^ 2 := by nlinarith [hz2]
  have := sq_le_sq.mp hle
  rw [abs_of_nonpos hR, abs_of_nonpos hz] at this
  linarith

theorem chord_dot_real (u t b : ℝ) (hu : 0 ≤ u) (ht : 0 ≤ t) (hbpow : b ^ 2 ≤ 1) :
    Real.sqrt (u * u + t * t + 2 * u * t * b) * b ≤ u + t * b := by
  set M : ℝ := u * u + t * t + 2 * u * t * b with hMdef
  have h1 : 0 ≤ 1 - b ^ 2 := by nlinarith [hbpow]
  have hM : 0 ≤ M := by
    rw [hMdef]
    have id : u * u + t * t + 2 * u * t * b = (u + t * b) ^ 2 + t ^ 2 * (1 - b ^ 2) := by ring
    rw [id]; nlinarith [sq_nonneg (u + t * b), mul_nonneg (sq_nonneg t) h1]
  have key : (u + t * b) ^ 2 - b ^ 2 * M = (1 - b ^ 2) * u * (u + 2 * t * b) := by
    rw [hMdef]; ring
  by_cases hb0 : 0 ≤ b
  · have hR : 0 ≤ u + t * b := add_nonneg hu (mul_nonneg ht hb0)
    have h2 : 0 ≤ u + 2 * t * b := by nlinarith [hu, hb0]
    have hnn : 0 ≤ (1 - b ^ 2) * u * (u + 2 * t * b) := mul_nonneg (mul_nonneg h1 hu) h2
    have hsq : M * b ^ 2 ≤ (u + t * b) ^ 2 := by nlinarith [key, hnn]
    exact sqrt_mul_le hM hR hb0 hsq
  · push_neg at hb0
    by_cases hR : 0 ≤ u + t * b
    · have : Real.sqrt M * b ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (le_of_lt hb0)
      exact this.trans hR
    · push_neg at hR
      have h2 : u + 2 * t * b ≤ 0 := by nlinarith [hu, hb0]
      have hpp : (1 - b ^ 2) * u * (u + 2 * t * b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 hu) h2
      have hsq : (u + t * b) ^ 2 ≤ M * b ^ 2 := by nlinarith [key, hpp]
      exact sqrt_mul_le_neg hM (le_of_lt hR) (le_of_lt hb0) hsq

theorem chord_dot (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (((1 - t) • x + t • y) ⬝ᵥ ((1 - t) • x + t • y)) * (x ⬝ᵥ y)
      ≤ ((1 - t) • x + t • y) ⬝ᵥ x := by
  have hpx : ((1 - t) • x + t • y) ⬝ᵥ x = (1 - t) + t * (x ⬝ᵥ y) := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hx, dotProduct_comm y x]
    ring
  have hpp : ((1 - t) • x + t • y) ⬝ᵥ ((1 - t) • x + t • y)
      = (1 - t) * (1 - t) + t * t + 2 * (1 - t) * t * (x ⬝ᵥ y) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hx, hy, dotProduct_comm y x]
    ring
  have hbpow : (x ⬝ᵥ y) ^ 2 ≤ 1 := by
    have h1 : |x ⬝ᵥ y| ≤ 1 :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_abs_le_one x y hx hy
    nlinarith [abs_le.mp h1]
  rw [hpx, hpp]
  exact chord_dot_real (1 - t) t (x ⬝ᵥ y) (by linarith) ht hbpow

-- wedge point normalized lies on the pgPt arc, arclength in [0, pgLen]
theorem wedge_arc {n : ℕ} {v : Fin (n + 3) → Fin 3 → ℝ}
    (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (i : Fin (n + 3)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : Fin 3 → ℝ) (hp : p = a • v i + b • v (finRotate (n + 3) i)) (hp0 : p ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ PGL n v i ∧ PGP n v i s = (Real.sqrt (p ⬝ᵥ p))⁻¹ • p := by
  classical
  set L : ℝ := PGL n v i with hLdef
  set C : ℝ := v i ⬝ᵥ v (finRotate (n + 3) i) with hCdef
  have hLen : 0 < L ∧ L < Real.pi := by
    rw [hLdef]; exact SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_length he i
  have hCcos : Real.cos L = C := by
    rw [hLdef, hCdef]; exact Real.cos_arccos (he i).1.le (he i).2.le
  have hSpos : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hLen.1 hLen.2
  set S : ℝ := Real.sin L with hSdef
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    rw [show C = Real.cos L from hCcos.symm, show S = Real.sin L from hSdef,
      Real.cos_sq_add_sin_sq]
  obtain ⟨_, _, hTT, hTV, _⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he i
  have hVV : v i ⬝ᵥ v i = 1 := hu i
  have hVT : v i ⬝ᵥ PGT n v i = 0 := by rw [dotProduct_comm]; exact hTV
  have hend : PGP n v i L = v (finRotate (n + 3) i) := by
    rw [hLdef]; exact SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_end hu he i
  have hveq : v (finRotate (n + 3) i) = C • v i + S • PGT n v i := by
    rw [← hend]
    change Real.cos L • v i + Real.sin L • PGT n v i = C • v i + S • PGT n v i
    rw [hCcos, ← hSdef]
  have hpe : p = (a + b * C) • v i + (b * S) • PGT n v i := by
    rw [hp, hveq]; module
  have hpn2 : p ⬝ᵥ p = (a + b * C) ^ 2 + (b * S) ^ 2 := by
    rw [hpe]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hVV, hTV, hVT, hTT, mul_zero, add_zero, zero_add, mul_one]
    ring
  have hSb : 0 ≤ b * S := mul_nonneg hb hSpos.le
  have hppos : 0 < p ⬝ᵥ p := dot_self_pos_of_ne hp0
  set N : ℝ := Real.sqrt (p ⬝ᵥ p) with hNdef
  have hNpos : 0 < N := by rw [hNdef]; exact Real.sqrt_pos.mpr hppos
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have hNs : N ^ 2 = p ⬝ᵥ p := by rw [hNdef]; exact Real.sq_sqrt (le_of_lt hppos)
  have hAabs : |a + b * C| ≤ N := by
    have h : Real.sqrt ((a + b * C) ^ 2) ≤ Real.sqrt (p ⬝ᵥ p) := by
      apply Real.sqrt_le_sqrt; rw [hpn2]; nlinarith [sq_nonneg (b * S)]
    rw [Real.sqrt_sq_eq_abs, ← hNdef] at h; exact h
  have hXmem : (a + b * C) / N ∈ Set.Icc (-1 : ℝ) 1 := by
    have habs : |(a + b * C) / N| ≤ 1 := by
      rw [abs_div, abs_of_pos hNpos]
      exact div_le_one_of_le₀ hAabs (le_of_lt hNpos)
    rw [Set.mem_Icc]; exact abs_le.mp habs
  set X : ℝ := (a + b * C) / N with hXdef
  set s : ℝ := Real.arccos X with hsdef
  have hcos : Real.cos s = X := by rw [hsdef]; exact Real.cos_arccos hXmem.1 hXmem.2
  have hsin : Real.sin s = (b * S) / N := by
    rw [hsdef, Real.sin_arccos]
    have hN2 : N ^ 2 = p ⬝ᵥ p := hNs
    have key1 : N ^ 2 - (a + b * C) ^ 2 = (b * S) ^ 2 := by rw [hN2, hpn2]; ring
    have hX2 : X ^ 2 = (a + b * C) ^ 2 / N ^ 2 := by rw [hXdef, div_pow]
    have h1 : 1 - X ^ 2 = ((b * S) / N) ^ 2 := by
      have hN20 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN0
      calc 1 - X ^ 2 = 1 - (a + b * C) ^ 2 / N ^ 2 := by rw [hX2]
        _ = N ^ 2 / N ^ 2 - (a + b * C) ^ 2 / N ^ 2 := by rw [div_self hN20]
        _ = (N ^ 2 - (a + b * C) ^ 2) / N ^ 2 := (sub_div _ _ _).symm
        _ = (b * S) ^ 2 / N ^ 2 := by rw [key1]
        _ = ((b * S) / N) ^ 2 := by rw [div_pow]
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg hSb (le_of_lt hNpos))]
  refine ⟨s, Real.arccos_nonneg _, ?_, ?_⟩
  · have hCX : C ≤ X := by
      have hC2 : C ^ 2 ≤ 1 := by nlinarith [hCS, sq_nonneg S]
      have hsq := chord_dot_real a b C ha hb hC2
      have hsp : Real.sqrt (a * a + b * b + 2 * a * b * C) = N := by
        rw [hNdef]; congr 1; rw [hpn2]; nlinarith [hCS]
      rw [hsp] at hsq
      rw [hXdef, le_div_iff₀ hNpos]; nlinarith
    exact Real.arccos_le_arccos hCX
  · have hdef : PGP n v i s = Real.cos s • v i + Real.sin s • PGT n v i := rfl
    have hg : N • PGP n v i s = p := by
      rw [hdef, hcos, hsin, smul_add, smul_smul, smul_smul, hXdef]
      have m1 : N * ((a + b * C) / N) = a + b * C := by field_simp [hN0]
      have m2 : N * (b * S / N) = b * S := by field_simp [hN0]
      rw [m1, m2, hpe]
    have step : (N : ℝ)⁻¹ • (N • PGP n v i s) = PGP n v i s := by
      rw [smul_smul (N : ℝ)⁻¹ N (PGP n v i s), inv_mul_cancel₀ hN0, one_smul]
    have hfin : PGP n v i s = (N : ℝ)⁻¹ • p :=
      step.symm.trans (congrArg (fun z : Fin 3 → ℝ => (N : ℝ)⁻¹ • z) hg)
    exact hfin

abbrev PGFace := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgFace

abbrev PGOdd {ι : Type*} (e : Equiv.Perm ι) (v : ι → Fin 3 → ℝ)
    (q x : Fin 3 → ℝ) : Prop :=
  Odd (Nat.card {i // SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgCrosses
    q (v i) (v (e i)) x})

-- The existential chord parameter ranges over a compact interval.
theorem closed_chord_targets (x : Fin 3 → ℝ) (C : Set (Fin 3 → ℝ)) (hC : IsClosed C) :
    IsClosed {z : Fin 3 → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, (1-t) • x + t • z ∈ C} := by
  let S := Set.Icc (0 : ℝ) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (p : (Fin 3 → ℝ) × S) := (1-(p.2 : ℝ)) • x + (p.2 : ℝ) • p.1
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he : {z : Fin 3 → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, (1-t) • x + t • z ∈ C} =
      Prod.fst '' (f ⁻¹' C) := by
    ext z
    constructor
    · rintro ⟨t, ht, hm⟩
      exact ⟨(z, ⟨t, ht⟩), hm, rfl⟩
    · rintro ⟨⟨z', t⟩, hm, rfl⟩
      exact ⟨t, t.property, hm⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hC.preimage hf)

theorem det_last_cont (q w : Fin 3 → ℝ) :
    Continuous (fun z : Fin 3 → ℝ => Matrix.det ![q,w,z]) := by
  simp_rw [SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic q w]
  exact SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_first_cont q w

theorem eventually_even_off_faces {ι : Type*} [Fintype ι] [Nonempty ι] (e : Equiv.Perm ι)
    (v : ι → Fin 3 → ℝ) (q y : Fin 3 → ℝ)
    (hd : ∀ i, Matrix.det ![q,v i,v (e i)] ≠ 0)
    (hqy : ∀ i, Matrix.det ![q,v i,y] ≠ 0)
    (hy : ∀ i, y ∉ PGFace (v i) (v (e i))) (hEven : ¬ PGOdd e v q y) :
    ∀ᶠ z in nhds y, (∀ i, Matrix.det ![q,v i,z] ≠ 0) ∧ ¬ PGOdd e v q z := by
  classical
  have hq : ¬ ∃ a : ℝ, 0 ≤ a ∧ y = a • (-q) := by
    rintro ⟨a, _, ha⟩
    let i : ι := Classical.choice inferInstance
    have hrep : y = (-a) • q + (0 : ℝ) • v i + (0 : ℝ) • v (e i) := by
      simpa [neg_smul, smul_neg] using ha
    apply hqy i
    simpa using (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_of_rep
      q (v i) (v (e i)) y (-a) 0 0 hrep).2.2
  obtain ⟨k, hk⟩ := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_eventually_parity
    e v q y hd hy hq
  have hnk : ¬ Odd k := fun h => hEven (((mem_of_mem_nhds hk) hqy).mpr h)
  have hplanes : ∀ᶠ z in nhds y, ∀ i, Matrix.det ![q,v i,z] ≠ 0 :=
    Filter.eventually_all.2 (fun i => (det_last_cont q (v i)).continuousAt.eventually_ne (hqy i))
  filter_upwards [hk, hplanes] with z hz hplanes'
  exact ⟨hplanes', fun h => hnk ((hz hplanes').mp h)⟩

-- A perturbation only enters the affine chord lemma; normalization is not needed here.
theorem pg_path_hit_off_planes {ι : Type*} [Fintype ι] [Nonempty ι] (e : Equiv.Perm ι)
    (v : ι → Fin 3 → ℝ) (q x y : Fin 3 → ℝ)
    (hd : ∀ i, Matrix.det ![q,v i,v (e i)] ≠ 0)
    (hqx : ∀ i, Matrix.det ![q,v i,x] ≠ 0)
    (hqy : ∀ i, Matrix.det ![q,v i,y] ≠ 0)
    (hOdd : PGOdd e v q x) (hEven : ¬ PGOdd e v q y) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ i, (1-t) • x + t • y ∈ PGFace (v i) (v (e i)) := by
  classical
  by_cases hy : ∀ i, y ∉ PGFace (v i) (v (e i))
  swap
  · push_neg at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, i, by simpa using hi⟩
  by_cases hxy : Matrix.det ![q,x,y] ≠ 0
  · exact SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_path_hit
      e v q x y hd hqx hqy hxy hOdd hEven
  push_neg at hxy
  let C := ⋃ i, PGFace (v i) (v (e i))
  have hC : IsClosed C := isClosed_iUnion_of_finite (fun i =>
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_face_closed q (v i) (v (e i)) (hd i))
  let A := {z : Fin 3 → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, (1-t) • x + t • z ∈ C}
  have hA : IsClosed A := closed_chord_targets x C hC
  let i₀ : ι := Classical.choice inferInstance
  let f (r : ℝ) := y + r • v i₀
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : f 0 = y := by simp [f]
  let L := nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)
  have hl : Filter.NeBot L := inferInstance
  have htend : Filter.Tendsto f L (nhds y) := h0 ▸ hf.continuousAt.continuousWithinAt
  have hr : ∀ᶠ r in L, r ≠ 0 := self_mem_nhdsWithin
  have hnear := htend.eventually (eventually_even_off_faces e v q y hd hqy hy hEven)
  have hmem : ∀ᶠ r in L, f r ∈ A := by
    filter_upwards [hnear, hr] with r hz hr'
    have hdet : Matrix.det ![q,x,f r] ≠ 0 := by
      change Matrix.det ![q,x,y + r • v i₀] ≠ 0
      rw [← one_smul ℝ y, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_last_affine,
        hxy, mul_zero, zero_add, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_swap_last]
      exact mul_ne_zero hr' (neg_ne_zero.mpr (hqx i₀))
    obtain ⟨t, ht, i, hi⟩ := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_path_hit
      e v q x (f r) hd hqx hz.1 hdet hOdd hz.2
    exact ⟨t, ht, Set.mem_iUnion.mpr ⟨i, hi⟩⟩
  obtain ⟨t, ht, hc⟩ := hA.mem_of_tendsto htend hmem
  exact ⟨t, ht, Set.mem_iUnion.mp hc⟩

theorem crossing_distance {n : ℕ} {v : Fin (n + 3) → Fin 3 → ℝ} {q : Fin 3 → ℝ}
    (hu : ∀ i, v i ⬝ᵥ v i = 1)
    (he : ∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1)
    (hd : ∀ i, Matrix.det ![q, v i, v (finRotate (n + 3) i)] ≠ 0)
    (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hqx : ∀ j, Matrix.det ![q, v j, x] ≠ 0) (hqy : ∀ j, Matrix.det ![q, v j, y] ≠ 0)
    (hodd : Odd (Nat.card {i // SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgCrosses q (v i) (v (finRotate (n + 3) i)) x}))
    (heven : ¬ Odd (Nat.card {i // SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgCrosses q (v i) (v (finRotate (n + 3) i)) y})) :
    ∃ i s, 0 ≤ s ∧ s ≤ PGL n v i ∧ Real.arccos (PGP n v i s ⬝ᵥ x) ≤ Real.arccos (x ⬝ᵥ y) := by
  classical
  by_cases hc : x ⬝ᵥ y = -1
  · refine ⟨0, 0, le_refl 0,
      (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_length he 0).1.le, ?_⟩
    rw [hc, Real.arccos_neg_one]
    exact Real.arccos_le_pi _
  · have h1 : |x ⬝ᵥ y| ≤ 1 :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_abs_le_one x y hx hy
    have hcn : -1 < x ⬝ᵥ y := lt_of_le_of_ne (abs_le.mp h1).1 (Ne.symm hc)
    obtain ⟨t, htt, i, hi⟩ :=
      pg_path_hit_off_planes (finRotate (n + 3)) v q x y hd hqx hqy hodd heven
    obtain ⟨a, b, ha, hb, hp⟩ := hi
    set p : Fin 3 → ℝ := (1 - t) • x + t • y with hpdef
    have hp' : p = a • v i + b • v (finRotate (n + 3) i) := hp
    have hpp2 : p ⬝ᵥ p = (1 - t) * (1 - t) + t * t + 2 * (1 - t) * t * (x ⬝ᵥ y) := by
      rw [hpdef]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hx, hy, dotProduct_comm y x]
      ring
    have hppos2 : 0 < p ⬝ᵥ p := by
      rw [hpp2]
      have h1 : 0 ≤ 1 + x ⬝ᵥ y := by linarith [hcn]
      have h2 : 0 ≤ (1 - t) * t := mul_nonneg (by linarith [htt.2]) htt.1
      by_cases hts : t = 1 / 2
      · rw [hts]; nlinarith [hcn]
      · have hsq : 0 < (1 - 2 * t) ^ 2 := sq_pos_of_ne_zero (by
          intro hh; apply hts; linarith)
        have h3 : 0 ≤ (1 - t) * t * (1 + x ⬝ᵥ y) := mul_nonneg h2 h1
        have idq : (1 - t) * (1 - t) + t * t + 2 * (1 - t) * t * (x ⬝ᵥ y)
            = (1 - 2 * t) ^ 2 + 2 * ((1 - t) * t * (1 + x ⬝ᵥ y)) := by ring
        rw [idq]; nlinarith [hsq, h3]
    have hp0 : p ≠ 0 := by
      intro hz
      rw [hz] at hppos2
      simp at hppos2
    obtain ⟨s, hs0, hsL, hsp⟩ := wedge_arc hu he i a b ha hb p hp' hp0
    have hcd : Real.sqrt (p ⬝ᵥ p) * (x ⬝ᵥ y) ≤ p ⬝ᵥ x := by
      rw [hpdef]; exact chord_dot x y hx hy t htt.1 htt.2
    have hppos : 0 < Real.sqrt (p ⬝ᵥ p) := Real.sqrt_pos.mpr (dot_self_pos_of_ne hp0)
    have hdot : x ⬝ᵥ y ≤ PGP n v i s ⬝ᵥ x := by
      rw [hsp, smul_dotProduct]
      have hmul := mul_le_mul_of_nonneg_left hcd (inv_nonneg.mpr (le_of_lt hppos))
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hppos), one_mul] at hmul
      exact hmul
    exact ⟨i, s, hs0, hsL, Real.arccos_le_arccos hdot⟩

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
    SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointDefs.pfCrossG n v q Ω := by
  intro n v q nx cone hu he _ _ hd crosses Ω P
  intro θ φ θ' φ' hqx hqy hmem hnmem
  rw [SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot]
  exact crossing_distance hu he hd _ _
    (SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ φ)
    (SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ' φ') hqx hqy hmem hnmem


end SphereLib.Internal.Region.PolygonVertexCellCondition.BoundaryCrossingFootpoint
