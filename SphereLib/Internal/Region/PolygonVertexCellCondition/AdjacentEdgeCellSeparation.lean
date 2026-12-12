import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates
import SphereLib.Internal.Region.C2DomainCrossingBound
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.CellDisjointnessDefs

/-! leaf PGCELLS_whole_pn_layout_pn_disj_pd_cross of blueprint PGCELLS_whole_pn_layout_pn_disj -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation

abbrev Vec := Fin 3 → ℝ
abbrev Idx (n : ℕ) := Fin (n + 3)
abbrev step (n : ℕ) := finRotate (n + 3)
noncomputable abbrev normal := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm
noncomputable abbrev tangent := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng
noncomputable abbrev leng := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen
noncomputable abbrev pt := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt
noncomputable abbrev frame := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame
noncomputable abbrev trim := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK
noncomputable abbrev count := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount
noncomputable abbrev start := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgStart
noncomputable abbrev cell := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell
abbrev shift := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgShift
abbrev isFrame := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plFrame
noncomputable abbrev sphere (p : ℝ × ℝ) := SphereLib.Slepian.toSphere p.1 p.2
abbrev unitVerts {n : ℕ} (v : Idx n → Vec) := ∀ i, v i ⬝ᵥ v i = 1
abbrev goodEdges {n : ℕ} (v : Idx n → Vec) :=
  ∀ i, -1 < v i ⬝ᵥ v (step n i) ∧ v i ⬝ᵥ v (step n i) < 1
def edgeCone {n : ℕ} (v : Idx n → Vec) (i : Idx n) : Set Vec :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v i + t • v (step n i)}
abbrev liftVec (x : Vec) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
noncomputable def chord (x y : Vec) : ℝ := dist (liftVec x) (liftVec y)

theorem chord_sq (x y : Vec) : chord x y ^ 2 = (x - y) ⬝ᵥ (x - y) := by
  rw [chord, dist_eq_norm, ← WithLp.toLp_sub, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

theorem chord_nonneg (x y : Vec) : 0 ≤ chord x y := dist_nonneg

theorem chord_ne (x y : Vec) (h : x ≠ y) : 0 < chord x y :=
  dist_pos.mpr (fun he => h (congrArg (WithLp.ofLp (p := 2)) he))

theorem chord_triangle (x y z : Vec) : chord x z ≤ chord x y + chord z y :=
  (dist_triangle (liftVec x) (liftVec y) (liftVec z)).trans_eq
    (congrArg (fun r : ℝ => chord x y + r) (dist_comm (liftVec y) (liftVec z)))

theorem chord_lat (u w : Vec) (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1)
    (huw : u ⬝ᵥ w = 0) (h : ℝ) :
    chord u (Real.cos h • u + Real.sin h • w) ≤ |h| := by
  apply (sq_le_sq₀ (chord_nonneg _ _) (abs_nonneg _)).mp
  rw [chord_sq, SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_sub_self, sq_abs]
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm, huw]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hu, hw, huw, hwu, mul_zero, mul_one, zero_add, add_zero]
  nlinarith [Real.cos_sq_add_sin_sq h, Real.one_sub_sq_div_two_le_cos (x := h)]

theorem frame_data {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (i : Idx n) : normal n v i ⬝ᵥ normal n v i = 1 ∧ normal n v i ⬝ᵥ v i = 0 ∧
    tangent n v i ⬝ᵥ tangent n v i = 1 ∧ tangent n v i ⬝ᵥ v i = 0 ∧
    tangent n v i ⬝ᵥ normal n v i = 0 := by
  apply SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_nrm_tng
    (v i) (v (step n i)) (normal n v i) (hu i) _ rfl
  exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_cross_self_pos
    _ _ (hu i) (hu (step n i)) (he i).1 (he i).2

theorem edge_frame {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v) :
    isFrame n v := by
  intro i c
  obtain ⟨hn, hna, ht, hta, htn⟩ := frame_data hu he i
  exact SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_frame_SO3
    ![Real.cos c • v i + Real.sin c • tangent n v i,
      -Real.sin c • v i + Real.cos c • tangent n v i, normal n v i]
    (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_diag _ _ _ c (hu i) ht hn hta hna htn)
    (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_off _ _ _ c (hu i) ht hn hta hna htn)
    (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_det _ _ _ c (hu i) ht hn hta hna htn rfl)

theorem pt_data {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (i : Idx n) (s : ℝ) : pt n v i s ⬝ᵥ pt n v i s = 1 ∧ pt n v i s ⬝ᵥ normal n v i = 0 := by
  obtain ⟨_, hna, ht, hta, htn⟩ := frame_data hu he i
  have hat : v i ⬝ᵥ tangent n v i = 0 := by rw [dotProduct_comm, hta]
  have han : v i ⬝ᵥ normal n v i = 0 := by rw [dotProduct_comm, hna]
  change (Real.cos s • v i + Real.sin s • tangent n v i) ⬝ᵥ
    (Real.cos s • v i + Real.sin s • tangent n v i) = 1 ∧
    (Real.cos s • v i + Real.sin s • tangent n v i) ⬝ᵥ normal n v i = 0
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hu, ht, hta, hat, han, htn, mul_zero, mul_one, zero_add, add_zero, and_true]
  nlinarith [Real.cos_sq_add_sin_sq s]

theorem pt_add {n : ℕ} (v : Idx n → Vec) (i : Idx n) (s t : ℝ) :
    pt n v i (s + t) = Real.cos t • pt n v i s +
      Real.sin t • (-Real.sin s • v i + Real.cos s • tangent n v i) :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.pt_add n v i s t

theorem cell_coords {n : ℕ} {v : Idx n → Vec} (hf : isFrame n v)
    {δ R : ℝ} {σ : Idx n → ℝ} {i : Idx n} {k : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ cell n v δ R σ i k) :
    ∃ s h : ℝ, |s - (start n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 ∧ |h| < δ ∧
      sphere p = Real.cos h • pt n v i s + Real.sin h • normal n v i := by
  let c := start n v δ R σ i + ((k : ℝ) + 1 / 2) * δ
  let y := (frame n v i c).transpose *ᵥ sphere p
  let t := Real.arctan (y 1 / y 0)
  let h := Real.arcsin (y 2)
  change 0 < y 0 ∧ -(δ / 2) ≤ t ∧ t < δ / 2 ∧ |h| < δ at hp
  obtain ⟨hy0, hlo, hhi, hh⟩ := hp
  have hnorm : y ⬝ᵥ y = 1 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.fc_norm n v i c hf _
      (SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm p.1 p.2)
  have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three, pow_two] using hnorm
  obtain ⟨h0, h1, h2⟩ := SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.cell_trig
    (y 0) (y 1) (y 2) t h hy0 hsq rfl rfl
  refine ⟨c + t, h, ?_, hh, ?_⟩
  · change |c + t - c| ≤ δ / 2
    rw [add_sub_cancel_left]
    exact abs_le.mpr ⟨hlo, hhi.le⟩
  · have hrep : sphere p = y 0 • pt n v i c +
        y 1 • (-Real.sin c • v i + Real.cos c • tangent n v i) + y 2 • normal n v i :=
      SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.fc_exp n v i c hf _
    rw [hrep, h0, h1, h2, pt_add v i c t]
    simp only [smul_add, smul_smul, mul_assoc]

theorem cell_trim {n : ℕ} {v : Idx n → Vec} {δ : ℝ} {σ : Idx n → ℝ}
    {i : Idx n} {k : ℕ} {s : ℝ} (hδ : 0 < δ) (hσ : shift n δ σ)
    (hk : k < count n v δ (trim n v * δ) i)
    (hs : |s - (start n v δ (trim n v * δ) σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2) :
    (trim n v - 1 / 4) * δ ≤ s ∧ (trim n v - 1 / 4) * δ ≤ leng n v i - s := by
  let C := count n v δ (trim n v * δ) i
  let a := (leng n v i - 2 * (trim n v * δ)) / δ
  have hc : C = ⌊a⌋₊ := rfl
  have ha : 0 ≤ a := by
    by_contra! h
    have hz := Nat.floor_eq_zero.mpr (show a < 1 by linarith)
    change k < C at hk
    omega
  have hC : (C : ℝ) * δ ≤ leng n v i - 2 * (trim n v * δ) := by
    apply (le_div_iff₀ hδ).mp
    rw [hc]
    exact Nat.floor_le ha
  have hk' : (k : ℝ) + 1 ≤ (C : ℝ) := by exact_mod_cast hk
  have h1 := mul_le_mul_of_nonneg_right hk' hδ.le
  have h0 : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hst : start n v δ (trim n v * δ) σ i = (leng n v i - (C : ℝ) * δ) / 2 + σ i := rfl
  rw [hst] at hs
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  constructor <;> linarith [(hσ i).1, (hσ i).2]

theorem cell_foot {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    {δ : ℝ} {σ : Idx n → ℝ} {i : Idx n} {k : ℕ} {p : ℝ × ℝ}
    (hδ : 0 < δ) (hσ : shift n δ σ) (hk : k < count n v δ (trim n v * δ) i)
    (hp : p ∈ cell n v δ (trim n v * δ) σ i k) :
    ∃ s : ℝ, (trim n v - 1 / 4) * δ ≤ s ∧ (trim n v - 1 / 4) * δ ≤ leng n v i - s ∧
      chord (pt n v i s) (sphere p) < δ := by
  obtain ⟨s, h, hs, hh, hx⟩ := cell_coords (edge_frame hu he) hp
  obtain ⟨hl, hr⟩ := cell_trim hδ hσ hk hs
  obtain ⟨hpt, hpn⟩ := pt_data hu he i s
  refine ⟨s, hl, hr, ?_⟩
  rw [hx]
  exact (chord_lat _ _ hpt (frame_data hu he i).1 hpn h).trans_lt hh
theorem edge_length {n : ℕ} {v : Idx n → Vec} (he : goodEdges v) (i : Idx n) :
    0 < leng n v i ∧ leng n v i < Real.pi :=
  ⟨Real.arccos_pos.mpr (he i).2, Real.arccos_lt_pi.mpr (he i).1⟩

theorem edge_end {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (i : Idx n) : pt n v i (leng n v i) = v (step n i) := by
  let a := v i
  let b := v (step n i)
  let L := leng n v i
  have hc : Real.cos L = a ⬝ᵥ b := Real.cos_arccos (he i).1.le (he i).2.le
  have hs : Real.sin L = Real.sqrt (1 - (a ⬝ᵥ b) ^ 2) := Real.sin_arccos _
  have hp := Real.sin_pos_of_pos_of_lt_pi (edge_length he i).1 (edge_length he i).2
  change 0 < Real.sin L at hp
  have hsq : crossProduct a b ⬝ᵥ crossProduct a b = 1 - (a ⬝ᵥ b) ^ 2 := by
    rw [cross_dot_cross, show a ⬝ᵥ a = 1 from hu i, show b ⬝ᵥ b = 1 from hu (step n i),
      dotProduct_comm b a]
    ring
  have hT : tangent n v i = (Real.sin L)⁻¹ • (b - (a ⬝ᵥ b) • a) := by
    change crossProduct ((Real.sqrt (crossProduct a b ⬝ᵥ crossProduct a b))⁻¹ • crossProduct a b) a = _
    rw [SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_cross_smul_left,
      cross_cross_eq_smul_sub_smul, hsq, ← hs, show a ⬝ᵥ a = 1 from hu i, one_smul,
      dotProduct_comm b a]
  change Real.cos L • a + Real.sin L • tangent n v i = b
  rw [hc, hT, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_sub_cancel]

theorem pt_in_cone {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (i : Idx n) {s : ℝ} (hs : 0 ≤ s) (hsL : s ≤ leng n v i) : pt n v i s ∈ edgeCone v i := by
  let L := leng n v i
  have hL := edge_length he i
  have hsin : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL.1 hL.2
  have h1 : 0 ≤ Real.sin (L - s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [hL.2])
  have h2 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs (hsL.trans hL.2.le)
  refine ⟨Real.sin (L-s) / Real.sin L, Real.sin s / Real.sin L,
    div_nonneg h1 hsin.le, div_nonneg h2 hsin.le, ?_⟩
  have hb : v (step n i) = Real.cos L • v i + Real.sin L • tangent n v i :=
    (edge_end hu he i).symm
  have hA : Real.sin (L-s) / Real.sin L + Real.sin s / Real.sin L * Real.cos L = Real.cos s := by
    rw [Real.sin_sub]
    field_simp
    <;> ring
  have hB : Real.sin s / Real.sin L * Real.sin L = Real.sin s := div_mul_cancel₀ _ hsin.ne'
  rw [hb, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hA, hB]
  rfl

theorem pt_cont {n : ℕ} (v : Idx n → Vec) (i : Idx n) :
    Continuous (pt n v i) := by
  change Continuous (fun s : ℝ => Real.cos s • v i + Real.sin s • tangent n v i)
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

theorem far_edges {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (i j : Idx n) (hcones : edgeCone v i ∩ edgeCone v j = {0}) :
    ∃ τ > 0, ∀ s t, 0 ≤ s → s ≤ leng n v i → 0 ≤ t → t ≤ leng n v j →
      2 * τ ≤ chord (pt n v i s) (pt n v j t) := by
  let D := Set.Icc 0 (leng n v i) ×ˢ Set.Icc 0 (leng n v j)
  let f := fun p : ℝ × ℝ => chord (pt n v i p.1) (pt n v j p.2)
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hD' : D.Nonempty := ⟨(0, 0), ⟨le_rfl, (edge_length he i).1.le⟩, ⟨le_rfl, (edge_length he j).1.le⟩⟩
  have hLift : Continuous (liftVec : Vec → EuclideanSpace ℝ (Fin 3)) := PiLp.continuous_toLp 2 _
  have hf : Continuous f := ((hLift.comp (pt_cont v i)).comp continuous_fst).dist
    ((hLift.comp (pt_cont v j)).comp continuous_snd)
  obtain ⟨m, hm, hmin⟩ := hD.exists_isMinOn hD' hf.continuousOn
  have hp : 0 < f m := by
    apply chord_ne
    intro h
    have hmem : pt n v i m.1 ∈ edgeCone v i ∩ edgeCone v j :=
      ⟨pt_in_cone hu he i hm.1.1 hm.1.2, h.symm ▸ pt_in_cone hu he j hm.2.1 hm.2.2⟩
    rw [hcones, Set.mem_singleton_iff] at hmem
    have hh := (pt_data hu he i m.1).1
    rw [hmem, zero_dotProduct] at hh
    norm_num at hh
  refine ⟨f m / 2, by linarith, fun s t hs hsL ht htL => ?_⟩
  have hh : f m ≤ f (s, t) := hmin (show (s, t) ∈ D from ⟨⟨hs, hsL⟩, ⟨ht, htL⟩⟩)
  change _ ≤ f (s, t)
  linarith

theorem backward_point {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (i : Idx n) (s : ℝ) : pt n v i (leng n v i - s) = Real.cos s • v (step n i) +
      Real.sin s • (-crossProduct (normal n v i) (v (step n i))) := by
  let a := v i
  let b := v (step n i)
  let N := normal n v i
  let T := tangent n v i
  let L := leng n v i
  have hend : pt n v i L = b := edge_end hu he i
  have hb : b = Real.cos L • a + Real.sin L • T := hend.symm
  have hNN : N ⬝ᵥ N = 1 := (frame_data hu he i).1
  have haN : a ⬝ᵥ N = 0 := by rw [dotProduct_comm]; exact (frame_data hu he i).2.1
  have hNT : crossProduct N T = -a := by
    change crossProduct N (crossProduct N a) = -a
    rw [(cross_anticomm (crossProduct N a) N).symm, cross_cross_eq_smul_sub_smul, hNN, haN]
    simp
  have hNb : crossProduct N b = -Real.sin L • a + Real.cos L • T := by
    rw [hb, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
      show crossProduct N a = T from rfl, hNT, smul_neg, ← neg_smul, add_comm]
  rw [sub_eq_add_neg, pt_add v i L (-s), hend, Real.cos_neg, Real.sin_neg, hNb, neg_smul, smul_neg]
noncomputable abbrev back {n : ℕ} (v : Idx n → Vec) (i : Idx n) :=
  -crossProduct (normal n v i) (v (step n i))

theorem turn_vectors {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (i : Idx n) :
    back v i ⬝ᵥ back v i = 1 ∧ back v i ⬝ᵥ v (step n i) = 0 ∧
    back v i ⬝ᵥ tangent n v (step n i) = -(normal n v i ⬝ᵥ normal n v (step n i)) := by
  let j := step n i
  let b := v j
  let N := normal n v i
  let M := normal n v j
  have hN : N ⬝ᵥ N = 1 := (frame_data hu he i).1
  have hb : b ⬝ᵥ b = 1 := hu j
  have hbN : b ⬝ᵥ N = 0 := by
    change v (step n i) ⬝ᵥ normal n v i = 0
    rw [← edge_end hu he i]
    exact (pt_data hu he i (leng n v i)).2
  have hNb : N ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbN]
  have hMb : M ⬝ᵥ b = 0 := (frame_data hu he j).2.1
  change (-crossProduct N b) ⬝ᵥ (-crossProduct N b) = 1 ∧
    (-crossProduct N b) ⬝ᵥ b = 0 ∧
    (-crossProduct N b) ⬝ᵥ crossProduct M b = -(N ⬝ᵥ M)
  simp only [neg_dotProduct, dotProduct_neg, cross_dot_cross, hN, hb, hbN, hNb, hMb,
    show crossProduct N b ⬝ᵥ b = 0 by rw [dotProduct_comm, dot_cross_self],
    neg_neg, neg_zero, mul_zero, zero_mul, mul_one, sub_zero, one_mul, and_self, and_true]

theorem turn_distinct {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (i : Idx n) (hcones : edgeCone v i ∩ edgeCone v (step n i) =
      {x | ∃ a : ℝ, 0 ≤ a ∧ x = a • v (step n i)}) :
    back v i ≠ tangent n v (step n i) := by
  let j := step n i
  let s := min (leng n v i) (leng n v j) / 2
  have hs : 0 < s := by dsimp [s]; positivity [(edge_length he i).1, (edge_length he j).1]
  have hsi : s ≤ leng n v i := by
    dsimp [s] at hs ⊢
    linarith [min_le_left (leng n v i) (leng n v j)]
  have hsj : s ≤ leng n v j := by
    dsimp [s] at hs ⊢
    linarith [min_le_right (leng n v i) (leng n v j)]
  intro hsame
  have e : pt n v i (leng n v i - s) = pt n v j s := by
    rw [backward_point hu he i]
    change Real.cos s • v j + Real.sin s • back v i =
      Real.cos s • v j + Real.sin s • tangent n v j
    rw [hsame]
  have hmem : pt n v j s ∈ edgeCone v i ∩ edgeCone v j :=
    ⟨e ▸ pt_in_cone hu he i (sub_nonneg.mpr hsi) (by linarith), pt_in_cone hu he j hs.le hsj⟩
  rw [hcones] at hmem
  obtain ⟨a, _, ha⟩ := hmem
  have ht := (frame_data hu he j).2.2.1
  have htb := (frame_data hu he j).2.2.2.1
  have hb : v j ⬝ᵥ tangent n v j = 0 := by rw [dotProduct_comm, htb]
  have h := congrArg (fun x : Vec => x ⬝ᵥ tangent n v j) ha
  change (Real.cos s • v j + Real.sin s • tangent n v j) ⬝ᵥ tangent n v j =
    (a • v j) ⬝ᵥ tangent n v j at h
  simp [add_dotProduct, smul_dotProduct, smul_eq_mul, ht, hb] at h
  exact (Real.sin_pos_of_pos_of_lt_pi hs (hsj.trans_lt (edge_length he j).2)).ne' h

noncomputable def turnSin (x : ℝ) := Real.sin ((Real.pi - Real.arccos x) / 2)

theorem turnSin_nonneg (x : ℝ) : 0 ≤ turnSin x :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.arccos_le_pi x])
    (by linarith [Real.arccos_nonneg x, Real.pi_pos])

theorem turnSin_pos {x : ℝ} (hx : -1 < x) : 0 < turnSin x :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.arccos_lt_pi.mpr hx])
    (by linarith [Real.arccos_nonneg x, Real.pi_pos])

theorem turnSin_sq {x : ℝ} (hl : -1 ≤ x) (hr : x ≤ 1) : 2 * turnSin x ^ 2 = 1 + x := by
  have h := Real.cos_two_mul_eq_one_sub ((Real.pi - Real.arccos x) / 2)
  rw [show 2 * ((Real.pi - Real.arccos x) / 2) = Real.pi - Real.arccos x by ring,
    Real.cos_pi_sub, Real.cos_arccos hl hr] at h
  unfold turnSin
  linarith

theorem trim_turn {n : ℕ} (v : Idx n → Vec) (i : Idx n) :
    2 + 1 / turnSin (normal n v i ⬝ᵥ normal n v (step n i)) ≤ trim n v := by
  let f := fun j : Idx n => 1 / turnSin (normal n v ((step n).symm j) ⬝ᵥ normal n v j)
  have h : f (step n i) ≤ ∑ j, f j := Finset.single_le_sum
    (fun j _ => show 0 ≤ f j from one_div_nonneg.mpr (turnSin_nonneg _)) (Finset.mem_univ _)
  have hf : f (step n i) = 1 / turnSin (normal n v i ⬝ᵥ normal n v (step n i)) := by
    dsimp only [f]
    rw [Equiv.symm_apply_apply]
  rw [hf] at h
  change 2 + _ ≤ 2 + ∑ j, f j
  linarith

theorem chord_turn (b u w : Vec) (hb : b ⬝ᵥ b = 1) (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1)
    (hub : u ⬝ᵥ b = 0) (hwb : w ⬝ᵥ b = 0) (d s t : ℝ) (hd : 2 * d ^ 2 = 1 - u ⬝ᵥ w) :
    chord (Real.cos s • b + Real.sin s • u) (Real.cos t • b + Real.sin t • w) ^ 2 =
      (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 +
        4 * (d * Real.sin s) * (d * Real.sin t) := by
  have hbu : b ⬝ᵥ u = 0 := by rw [dotProduct_comm, hub]
  have hbw : b ⬝ᵥ w = 0 := by rw [dotProduct_comm, hwb]
  have hdot : u ⬝ᵥ w = 1 - 2 * d ^ 2 := by linarith
  rw [chord_sq, SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_sub_self]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hb, hu, hw, hub, hwb, hbu, hbw, hdot, mul_zero, mul_one, zero_add, add_zero]
  ring

theorem small_sin (A d : ℝ) (hA : 0 < A) (hd : 0 < d) (hc : 1 < A * d) :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε → δ < d * Real.sin (A * δ) := by
  let b := Real.sqrt (6 * (A * d - 1) / (A * d))
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity [sub_pos.mpr hc])
  have hbsq : b ^ 2 = 6 * (A * d - 1) / (A * d) :=
    Real.sq_sqrt (by positivity [sub_pos.mpr hc])
  refine ⟨b / A, div_pos hb hA, fun δ hδ hδε => ?_⟩
  have hx : 0 < A * δ := mul_pos hA hδ
  have hxb : A * δ < b := by
    rw [mul_comm]
    exact (lt_div_iff₀ hA).mp hδε
  have hsq : (A * δ) ^ 2 < b ^ 2 := (sq_lt_sq₀ hx.le hb.le).mpr hxb
  rw [hbsq] at hsq
  have h1 := (lt_div_iff₀ (mul_pos hA hd)).mp hsq
  have h2 : 1 < A * d * (1 - (A * δ) ^ 2 / 6) := by linarith only [h1]
  calc
    δ = δ * 1 := (mul_one _).symm
    _ < δ * (A * d * (1 - (A * δ) ^ 2 / 6)) := mul_lt_mul_of_pos_left h2 hδ
    _ = d * (A * δ - (A * δ) ^ 3 / 6) := by ring
    _ ≤ d * Real.sin (A * δ) := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hx.le) hd.le

theorem sin_at_least {r L s : ℝ} (hr : 0 ≤ r) (hrπ : r ≤ Real.pi / 2)
    (hrL : r ≤ Real.pi - L) (hrs : r ≤ s) (hsL : s ≤ L) : Real.sin r ≤ Real.sin s := by
  by_cases h : s ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hrs
  · rw [← Real.sin_pi_sub s]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_pos]

theorem near_pair_numeric (A d L₁ L₂ : ℝ) (hA : 0 < A) (hd : 0 < d)
    (hAd : 1 < A * d) (hL₁ : L₁ < Real.pi) (hL₂ : L₂ < Real.pi) :
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ s t, A * δ ≤ s → s ≤ L₁ → A * δ ≤ t → t ≤ L₂ →
      δ < d * Real.sin s ∧ δ < d * Real.sin t := by
  obtain ⟨ε, hε, hsin⟩ := small_sin A d hA hd hAd
  let B := min (Real.pi / 2) (min (Real.pi - L₁) (Real.pi - L₂))
  have hB : 0 < B := lt_min (by positivity) (lt_min (sub_pos.mpr hL₁) (sub_pos.mpr hL₂))
  refine ⟨min ε (B / A), lt_min hε (div_pos hB hA), ?_⟩
  intro δ hδ hτ s t hs hsL ht htL
  have hr : A * δ ≤ B := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hA).mp ((lt_min_iff.mp hτ).2)).le
  have hh := hsin δ hδ (lt_min_iff.mp hτ).1
  have hb := (le_min_iff.mp hr).1
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (le_min_iff.mp hr).2
  exact ⟨hh.trans_le (mul_le_mul_of_nonneg_left (sin_at_least (by positivity) hb h₁ hs hsL) hd.le),
    hh.trans_le (mul_le_mul_of_nonneg_left (sin_at_least (by positivity) hb h₂ ht htL) hd.le)⟩

theorem near_edges {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (i : Idx n) (hadj : edgeCone v i ∩ edgeCone v (step n i) =
      {x | ∃ a : ℝ, 0 ≤ a ∧ x = a • v (step n i)}) :
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ s t,
      (trim n v - 1 / 4) * δ ≤ leng n v i - s → 0 ≤ s →
      (trim n v - 1 / 4) * δ ≤ t → t ≤ leng n v (step n i) →
      2 * δ ≤ chord (pt n v i s) (pt n v (step n i) t) := by
  let j := step n i
  let A := trim n v - 1 / 4
  let X := normal n v i ⬝ᵥ normal n v j
  let d := turnSin X
  obtain ⟨hU, hUb, hUV⟩ := turn_vectors hu he i
  obtain ⟨hM, _, hV, hVb, _⟩ := frame_data hu he j
  have hN := (frame_data hu he i).1
  have hX : X ≤ 1 := le_of_abs_le
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_abs_le_one _ _ hN hM)
  have hlX : -1 < X := by
    have hv := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_ne_one hU hV
      (turn_distinct hu he i hadj)
    rw [hUV] at hv
    change -X < 1 at hv
    linarith
  have hd : 0 < d := turnSin_pos hlX
  have htrim : 2 + 1 / d ≤ trim n v := trim_turn v i
  have hA : 0 < A := by dsimp [A]; linarith [one_div_pos.mpr hd]
  have hAd : 1 < A * d := by
    apply (div_lt_iff₀ hd).mp
    dsimp [A]
    linarith only [htrim]
  obtain ⟨τ, hτ, hsin⟩ := near_pair_numeric A d (leng n v i) (leng n v j) hA hd hAd
    (edge_length he i).2 (edge_length he j).2
  refine ⟨τ, hτ, fun δ hδ hδτ s t hs hs0 ht htL => ?_⟩
  let r := leng n v i - s
  obtain ⟨hds, hdt⟩ := hsin δ hδ hδτ r t hs (by dsimp [r]; linarith) ht htL
  have hprod : δ * δ < (d * Real.sin r) * (d * Real.sin t) := by
    exact (mul_lt_mul_of_pos_left hdt hδ).trans
      (mul_lt_mul_of_pos_right hds (hδ.trans hdt))
  have hpt : pt n v i s = Real.cos r • v j + Real.sin r • back v i := by
    have ee := backward_point hu he i r
    rwa [show leng n v i - r = s by dsimp [r]; ring] at ee
  have hd2 : 2 * d ^ 2 = 1 - back v i ⬝ᵥ tangent n v j := by
    rw [hUV]
    simpa only [sub_neg_eq_add] using turnSin_sq hlX.le hX
  apply (sq_le_sq₀ (by positivity) (chord_nonneg _ _)).mp
  rw [hpt]
  change (2 * δ) ^ 2 ≤ chord (Real.cos r • v j + Real.sin r • back v i)
    (Real.cos t • v j + Real.sin t • tangent n v j) ^ 2
  rw [chord_turn _ _ _ (hu j) hU hV hUb hVb d r t hd2]
  nlinarith only [hprod, sq_nonneg (Real.cos r - Real.cos t),
    sq_nonneg (Real.sin r - Real.sin t)]

abbrev farCones {n : ℕ} (v : Idx n → Vec) :=
  ∀ i j, i ≠ j → j ≠ step n i → i ≠ step n j → edgeCone v i ∩ edgeCone v j = {0}

abbrev nearCones {n : ℕ} (v : Idx n → Vec) :=
  ∀ i, edgeCone v i ∩ edgeCone v (step n i) = {x | ∃ a : ℝ, 0 ≤ a ∧ x = a • v (step n i)}

theorem pair_sep {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (hfar : farCones v) (hnear : nearCones v) (i j : Idx n) :
    ∃ τ > 0, i ≠ j → ∀ δ, 0 < δ → δ < τ → ∀ s t,
      (trim n v - 1 / 4) * δ ≤ s → (trim n v - 1 / 4) * δ ≤ leng n v i - s →
      (trim n v - 1 / 4) * δ ≤ t → (trim n v - 1 / 4) * δ ≤ leng n v j - t →
      2 * δ ≤ chord (pt n v i s) (pt n v j t) := by
  have hK : 2 ≤ trim n v := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgK_ge_two n v
  have hA : 0 ≤ trim n v - 1 / 4 := by linarith
  by_cases hij : i = j
  · exact ⟨1, zero_lt_one, fun h => (h hij).elim⟩
  by_cases hnext : j = step n i
  · subst j
    obtain ⟨τ, hτ, h⟩ := near_edges hu he i (hnear i)
    refine ⟨τ, hτ, fun _ δ hd hδτ s t hs hs' ht ht' => ?_⟩
    have hr := mul_nonneg hA hd.le
    exact h δ hd hδτ s t hs' (hr.trans hs) ht (by linarith)
  by_cases hprev : i = step n j
  · subst i
    obtain ⟨τ, hτ, h⟩ := near_edges hu he j (hnear j)
    refine ⟨τ, hτ, fun _ δ hd hδτ s t hs hs' ht ht' => ?_⟩
    have hr := mul_nonneg hA hd.le
    have hh := h δ hd hδτ t s ht' (hr.trans ht) hs (by linarith)
    unfold chord at hh ⊢
    rwa [dist_comm] at hh
  · obtain ⟨τ, hτ, h⟩ := far_edges hu he i j (hfar i j hij hnext hprev)
    refine ⟨τ, hτ, fun _ δ hd hδτ s t hs hs' ht ht' => ?_⟩
    have hr := mul_nonneg hA hd.le
    exact (by linarith : 2 * δ ≤ 2 * τ).trans
      (h s t (hr.trans hs) (by linarith) (hr.trans ht) (by linarith))

theorem pair_cells {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (hfar : farCones v) (hnear : nearCones v) (i j : Idx n) :
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ σ, shift n δ σ → ∀ k l,
      k < count n v δ (trim n v * δ) i → l < count n v δ (trim n v * δ) j → i ≠ j →
      Disjoint (cell n v δ (trim n v * δ) σ i k) (cell n v δ (trim n v * δ) σ j l) := by
  obtain ⟨τ, hτ, h⟩ := pair_sep hu he hfar hnear i j
  refine ⟨τ, hτ, fun δ hδ hδτ σ hσ k l hk hl hij => Set.disjoint_left.mpr ?_⟩
  intro p hpi hpj
  obtain ⟨s, hs, hs', hsi⟩ := cell_foot hu he hδ hσ hk hpi
  obtain ⟨t, ht, ht', htj⟩ := cell_foot hu he hδ hσ hl hpj
  have h1 := h hij δ hδ hδτ s t hs hs' ht ht'
  have h2 := chord_triangle (pt n v i s) (sphere p) (pt n v j t)
  linarith

theorem uniform_cells {n : ℕ} {v : Idx n → Vec} (hu : unitVerts v) (he : goodEdges v)
    (hfar : farCones v) (hnear : nearCones v) : pdCross n v := by
  classical
  choose τ hτ h using fun p : Idx n × Idx n => pair_cells hu he hfar hnear p.1 p.2
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  refine ⟨τ m, hτ m, fun δ hδ hδτ σ hσ i k j l hk hl hij => ?_⟩
  exact h (i, j) δ hδ (hδτ.trans_le (hm (i, j) (Finset.mem_univ _))) σ hσ k l hk hl hij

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
    pdCross n v := by
  intro n v q nx cone hu he hfar hnear _ crosses Ω P
  exact uniform_cells hu he hfar hnear


end SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation
