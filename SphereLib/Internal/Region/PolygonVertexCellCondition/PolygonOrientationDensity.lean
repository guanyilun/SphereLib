import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
import SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointSeparation
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs

/-! leaf PGCELLS_whole_pn_layout_pn_orient of blueprint PGCELLS_whole_pn_layout -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonOrientationDensity

abbrev OV := Fin 3 → ℝ
abbrev OI (n : ℕ) := Fin (n+3)
abbrev oe (n : ℕ) := finRotate (n+3)
abbrev oface := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgFace
abbrev ocross := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgCrosses
abbrev odet (a b x : OV) := Matrix.det ![a,b,x]
def ogood {ι : Type*} (v : ι → OV) (q : OV) : Set OV := {x | ∀ i, odet q (v i) x ≠ 0}
def opar {ι : Type*} (e : Equiv.Perm ι) (v : ι → OV) (q x : OV) : Prop :=
  Odd (Nat.card {i // ocross q (v i) (v (e i)) x})

theorem oaff (a b x y : OV) (s t : ℝ) :
    odet a b (s • x + t • y) = s * odet a b x + t * odet a b y :=
  SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_last_affine a b x y s t

theorem ocont (a b : OV) : Continuous (odet a b) := by
  convert SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_first_cont a b using 1
  ext x
  exact SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic a b x

theorem osmul (a b x : OV) (t : ℝ) : odet a b (t • x) = t * odet a b x := by
  simpa only [zero_smul, zero_add, zero_mul] using oaff a b x x 0 t

theorem odup (q v : OV) : odet q v v = 0 :=
  Matrix.det_zero_of_row_eq (i := (1 : Fin 3)) (j := 2) (by decide) rfl

theorem odupq (q v : OV) : odet q v q = 0 := by
  rw [odet, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic]
  exact Matrix.det_zero_of_row_eq (i := (0 : Fin 3)) (j := 1) (by decide) rfl

theorem odense_one (a b u : OV) (hu : odet a b u ≠ 0) : Dense {x | odet a b x ≠ 0} := by
  intro x
  by_cases hx : odet a b x = 0
  · have hc : Continuous (fun t : ℝ => (1 : ℝ) • x + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hm : Set.MapsTo (fun t : ℝ => (1 : ℝ) • x + t • u) ({0}ᶜ : Set ℝ)
        {x | odet a b x ≠ 0} := by
      intro t ht
      change odet a b ((1 : ℝ) • x + t • u) ≠ 0
      rw [oaff, hx, mul_zero, zero_add]
      exact mul_ne_zero ht hu
    have hn := hm.closure hc ((dense_compl_singleton (0 : ℝ)) 0)
    simpa only [one_smul, zero_smul, add_zero] using hn
  · exact subset_closure hx

theorem odense {ι : Type*} [Finite ι] (e : Equiv.Perm ι) (v : ι → OV) (q : OV)
    (hd : ∀ i, odet q (v i) (v (e i)) ≠ 0) : Dense (ogood v q) := by
  simp only [ogood, Set.setOf_forall]
  exact dense_iInter_of_isOpen (fun i => (isClosed_eq (ocont q (v i)) continuous_const).isOpen_compl)
    (fun i => odense_one q (v i) (v (e i)) (hd i))

theorem oconst {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (v : ι → OV) (q : OV)
    (hd : ∀ i, odet q (v i) (v (e i)) ≠ 0) {S : Set OV}
    (hc : IsPreconnected S) (hf : ∀ x ∈ S, ∀ i, x ∉ oface (v i) (v (e i)))
    (ha : ∀ x ∈ S, ¬ ∃ a : ℝ, 0 ≤ a ∧ x = a • (-q))
    {x y : OV} (hx : x ∈ S) (hy : y ∈ S) (hxg : x ∈ ogood v q) (hyg : y ∈ ogood v q) :
    opar e v q x ↔ opar e v q y := by
  refine SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_preconnected_parity
    (odense e v q hd) hc (opar e v q) ?_ hx hy hxg hyg
  intro z hz
  obtain ⟨k,hk⟩ := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_eventually_parity
    e v q z hd (hf z hz) (ha z hz)
  by_cases h : Odd k
  · exact Or.inl (hk.mono fun w hw hg => (hw hg).mpr h)
  · exact Or.inr (hk.mono fun w hw hg hn => h ((hw hg).mp hn))

noncomputable abbrev obit := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgBit

def ointeriorEdge (a b : OV) : Set OV :=
  {x | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • a + t • b}

theorem oedge_dets {q a b x : OV} {s t : ℝ} (hx : x = s • a + t • b) :
    odet a b x = 0 ∧ odet q x b = s * odet q a b ∧ odet q a x = t * odet q a b := by
  have h := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_of_rep q a b x 0 s t
    (by simpa only [zero_smul, zero_add] using hx)
  have hh := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic a b x
  exact ⟨hh.trans (by simpa using h.1), h.2⟩

theorem oedge_cross_near {q a b x : OV} (hd : odet q a b ≠ 0) (hx : x ∈ ointeriorEdge a b) :
    ∀ᶠ y in nhds x, ocross q a b y ↔ odet q a b * odet a b y < 0 := by
  obtain ⟨s,t,hs,ht,hr⟩ := hx
  obtain ⟨_,h1,h2⟩ := oedge_dets (q := q) hr
  have ev1 : ∀ᶠ y in nhds x, 0 < odet q a b * odet q y b := by
    apply continuous_const.continuousAt.eventually_lt
      (continuous_const.mul
        (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_mid_cont q b)).continuousAt
    change 0 < odet q a b * odet q x b
    rw [h1]
    nlinarith [mul_pos hs (sq_pos_of_ne_zero hd)]
  have ev2 : ∀ᶠ y in nhds x, 0 < odet q a b * odet q a y := by
    apply continuous_const.continuousAt.eventually_lt (continuous_const.mul (ocont q a)).continuousAt
    change 0 < odet q a b * odet q a x
    rw [h2]
    nlinarith [mul_pos ht (sq_pos_of_ne_zero hd)]
  filter_upwards [ev1, ev2] with y h1 h2
  unfold ocross odet at *
  rw [SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_crosses_iff q a b y hd,
    ← SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic a b y]
  exact ⟨And.left, fun h => ⟨h,h1,h2⟩⟩

theorem omarker_pair {q a x : OV} (h : x ∈ oface (-q) a) : odet q a x = 0 := by
  obtain ⟨s,t,_,_,rfl⟩ := h
  rw [smul_neg, ← neg_smul, oaff, odupq, odup]
  ring

theorem oflip_near {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (v : ι → OV) (q : OV) (i : ι)
    (hd : ∀ j, odet q (v j) (v (e j)) ≠ 0) {x : OV}
    (hx : x ∈ ointeriorEdge (v i) (v (e i)))
    (hf : ∀ j, j ≠ i → x ∉ oface (v j) (v (e j))) :
    ∃ k : ℕ, ∀ᶠ y in nhds x, y ∈ ogood v q →
      (opar e v q y ↔ Odd (k + obit (odet q (v i) (v (e i)) * odet (v i) (v (e i)) y < 0))) := by
  classical
  let A (j : ι) := x ∈ oface (-q) (v j)
  let f (y : OV) (j : ι) := obit (ocross q (v j) (v (e j)) y)
  let term (y : OV) (j : ι) :=
    if A j then f y (e.symm j) + f y j else if A (e j) then 0 else f y j
  let k (j : ι) := if j = i then 0 else if A j then
    obit (0 < odet q (v (e.symm j)) (v j) * odet q (v j) (v (e j)))
    else if A (e j) then 0 else f x j
  have H : odet q (v i) x ≠ 0 ∧ odet q (v (e i)) x ≠ 0 := by
    obtain ⟨s,t,hs,ht,hr⟩ := hx
    have h := oedge_dets (q := q) hr
    constructor
    · rw [h.2.2]; exact mul_ne_zero ht.ne' (hd i)
    · have hswap := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_swap_last q (v (e i)) x
      change odet q x (v (e i)) = -odet q (v (e i)) x at hswap
      rw [← neg_ne_zero, ← hswap, h.2.1]
      exact mul_ne_zero hs.ne' (hd i)
  have hai : ¬ A i := fun h => H.1 (omarker_pair h)
  have hain : ¬ A (e i) := fun h => H.2 (omarker_pair h)
  have hq : ¬ ∃ a : ℝ, 0 ≤ a ∧ x = a • (-q) := by
    rintro ⟨a,ha,hr⟩
    exact hai ⟨a,0,ha,le_rfl,by simpa using hr⟩
  have hA (j : ι) : A j → ¬ A (e j) :=
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_not_adjacent_spokes (hd j) hq
  have ev (j : ι) : ∀ᶠ y in nhds x, y ∈ ogood v q →
      term y j % 2 = (k j + if j = i then
        obit (odet q (v i) (v (e i)) * odet (v i) (v (e i)) y < 0) else 0) % 2 := by
    by_cases hj : j = i
    · subst j
      filter_upwards [oedge_cross_near (hd i) hx] with y hy _
      simp only [term, hai, hain, k, ↓reduceIte, f, hy, zero_add]
    · by_cases haj : A j
      · have hvj : ¬ ∃ b : ℝ, 0 ≤ b ∧ x = b • v j := by
          rintro ⟨b,hb,hr⟩
          exact hf j hj ⟨b,0,hb,le_rfl,by simpa using hr⟩
        obtain ⟨a,b,ha,hb,hr⟩ :=
          SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_spoke_interior haj hq hvj
        have hd' : odet q (v (e.symm j)) (v j) ≠ 0 := by simpa using hd (e.symm j)
        have hh := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_spoke_pair
          q (v (e.symm j)) (v j) (v (e j)) a b ha hb hd' (hd j)
        rw [← hr] at hh
        filter_upwards [hh] with y hy hg
        have hh' := hy (hg j)
        have hh'' : Odd (term y j) ↔ Odd (k j) := by
          simp only [k, hj, if_false, haj, if_true,
            SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_odd_bit]
          simpa only [term, ite_eq_left haj, f, obit, ocross, odet, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgBit, Equiv.apply_symm_apply] using hh'
        rw [Nat.odd_iff, Nat.odd_iff] at hh''
        simp only [hj, ↓reduceIte, add_zero]
        omega
      · by_cases han : A (e j)
        · exact Filter.Eventually.of_forall (fun y _ => by simp [term,k,hj,haj,han])
        · have hh : x ∉ frontier {z | ocross q (v j) (v (e j)) z} := by
            rw [SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_frontier_faces _ _ _ (hd j)]
            exact fun h => h.elim (hf j hj) (fun h' => h'.elim haj han)
          filter_upwards [SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_eventually_bit _ hh]
            with y hy _
          have hbit : f y j = f x j := hy
          simp [term,k,hj,haj,han,hbit]
  refine ⟨∑ j, k j, ?_⟩
  filter_upwards [Filter.eventually_all.2 ev] with y hy hg
  let b := obit (odet q (v i) (v (e i)) * odet (v i) (v (e i)) y < 0)
  let g (j : ι) := k j + if j = i then b else 0
  have hs : (∑ j, term y j) % 2 = (∑ j, g j) % 2 := by
    rw [Finset.sum_nat_mod _ 2 (term y), Finset.sum_nat_mod _ 2 g]
    exact congrArg (· % 2) (Finset.sum_congr rfl (fun j _ => hy j hg))
  have hg' : (∑ j, g j) = (∑ j, k j) + b := by
    simp [g, Finset.sum_add_distrib]
  rw [hg'] at hs
  unfold opar
  rw [SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgBit_card, Nat.odd_iff, Nat.odd_iff,
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_sum_group e A hA (f y)]
  exact Iff.of_eq (congrArg (· = 1) hs)
def oside (a b : OV) (s : ℝ) : Set OV := {y | 0 < s * odet a b y}

theorem oside_open (a b : OV) (s : ℝ) : IsOpen (oside a b s) :=
  isOpen_lt continuous_const (continuous_const.mul (ocont a b))

theorem oside_convex (a b : OV) (s : ℝ) : Convex ℝ (oside a b s) := by
  intro x hx y hy A B hA hB hAB
  change 0 < s * odet a b x at hx
  change 0 < s * odet a b y at hy
  change 0 < s * odet a b (A • x + B • y)
  rw [oaff, mul_add]
  ring_nf
  rcases hA.eq_or_lt with ha | ha
  · have hb : B = 1 := by linarith
    simpa [← ha, hb, mul_comm] using hy
  · have h1 := mul_pos ha hx
    have h2 := mul_nonneg hB hy.le
    linarith only [h1, h2]

theorem oside_closure {a b x u : OV} {s : ℝ} (hx : odet a b x = 0)
    (hu : u ∈ oside a b s) : x ∈ closure (oside a b s) := by
  have hc : Continuous (fun t : ℝ => (1 : ℝ) • x + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hm : Set.MapsTo (fun t : ℝ => (1 : ℝ) • x + t • u) (Set.Ioi 0) (oside a b s) := by
    intro t ht
    change 0 < s * odet a b ((1 : ℝ) • x + t • u)
    change 0 < s * odet a b u at hu
    rw [oaff, hx, mul_zero, zero_add, mul_left_comm]
    exact mul_pos ht hu
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by simp [closure_Ioi]
  simpa only [one_smul, zero_smul, add_zero] using hm.closure hc h0

theorem ochoose_sign {a b q : OV} {s : ℝ} (hd : odet q a b ≠ 0) (hs : s ≠ 0) :
    ∃ u, u ∈ oside a b s := by
  let t := (s * odet q a b)⁻¹
  refine ⟨t • q, ?_⟩
  have h := (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic a b q).symm
  change odet q a b = odet a b q at h
  change 0 < s * odet a b (t • q)
  rw [osmul, ← h, mul_left_comm, inv_mul_cancel₀ (mul_ne_zero hs hd)]
  exact zero_lt_one

theorem oexists_generic {U H G : Set OV} (hU : IsOpen U) (hH : IsOpen H) (hG : Dense G)
    {x : OV} (hx : x ∈ U) (hc : x ∈ closure H) : ∃ y ∈ U, y ∈ H ∧ y ∈ G := by
  obtain ⟨z,hzU,hzH⟩ := (mem_closure_iff_nhds.1 hc) U (hU.mem_nhds hx)
  obtain ⟨y,hyG,hy⟩ := hG.inter_nhds_nonempty ((hU.inter hH).mem_nhds ⟨hzU,hzH⟩)
  exact ⟨y,hy.1,hy.2,hyG⟩

def ogerm (G : Set OV) (P : OV → Prop) (a b x : OV) (s : ℝ) (p : Prop) : Prop :=
  ∀ᶠ y in nhds x, y ∈ G → y ∈ oside a b s → (P y ↔ p)

theorem ogerm_unique {G : Set OV} {P : OV → Prop} {a b x : OV} {s : ℝ} {p r : Prop}
    (hG : Dense G) (hc : x ∈ closure (oside a b s))
    (hp : ogerm G P a b x s p) (hr : ogerm G P a b x s r) : p ↔ r := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (hp.and hr)
  obtain ⟨y,hy,hyH,hyG⟩ := oexists_generic ho (oside_open a b s) hG hx hc
  exact ((hU hy).1 hyG hyH).symm.trans ((hU hy).2 hyG hyH)

theorem obit_flip (k : ℕ) : Odd (k + 1) ↔ ¬ Odd k := by
  simp only [Nat.odd_iff]
  omega

theorem oedge_germ_exists {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (v : ι → OV) (q : OV) (i : ι)
    (hd : ∀ j, odet q (v j) (v (e j)) ≠ 0) {x : OV}
    (hx : x ∈ ointeriorEdge (v i) (v (e i)))
    (hf : ∀ j, j ≠ i → x ∉ oface (v j) (v (e j))) :
    ∃ p : Prop, ogerm (ogood v q) (opar e v q) (v i) (v (e i)) x 1 p ∧
      ogerm (ogood v q) (opar e v q) (v i) (v (e i)) x (-1) (¬ p) := by
  classical
  obtain ⟨k,hk⟩ := oflip_near e v q i hd hx hf
  rcases lt_or_gt_of_ne (hd i) with hD | hD
  · refine ⟨¬ Odd k, ?_, ?_⟩ <;> unfold ogerm <;>
      filter_upwards [hk] with y hy hg hs
    · have h : 0 < odet (v i) (v (e i)) y := by simpa [oside] using hs
      simpa [obit, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgBit,
        mul_neg_of_neg_of_pos hD h, obit_flip] using hy hg
    · have h : odet (v i) (v (e i)) y < 0 := by simpa [oside] using hs
      simpa [obit, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgBit,
        not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hD.le h.le)] using hy hg
  · refine ⟨Odd k, ?_, ?_⟩ <;> unfold ogerm <;>
      filter_upwards [hk] with y hy hg hs
    · have h : 0 < odet (v i) (v (e i)) y := by simpa [oside] using hs
      simpa [obit, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgBit,
        not_lt_of_ge (mul_nonneg hD.le h.le)] using hy hg
    · have h : odet (v i) (v (e i)) y < 0 := by simpa [oside] using hs
      simpa [obit, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgBit,
        mul_neg_of_pos_of_neg hD h, obit_flip] using hy hg

theorem ointeriorEdge_convex (a b : OV) : Convex ℝ (ointeriorEdge a b) := by
  intro x hx y hy A B hA hB hAB
  obtain ⟨s,t,hs,ht,rfl⟩ := hx
  obtain ⟨u,w,hu,hw,rfl⟩ := hy
  have H (l r : ℝ) (hl : 0 < l) (hr : 0 < r) : 0 < A*l+B*r := by
    by_cases h : A = 0
    · have h' : B = 1 := by linarith
      simpa [h,h'] using hr
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hA (Ne.symm h)) hl) (mul_nonneg hB hr.le)
  refine ⟨A*s+B*u,A*t+B*w,H s u hs hu,H t w ht hw,?_⟩
  simp only [smul_add, add_smul, smul_smul]
  abel

theorem ogerm_edge_uniform {G : Set OV} {P : OV → Prop} {a b : OV}
    (hG : Dense G) (u : OV) (hu : u ∈ oside a b 1)
    (he : ∀ x ∈ ointeriorEdge a b, ∃ p, ogerm G P a b x 1 p ∧ ogerm G P a b x (-1) (¬p)) :
    ∃ p, ∀ x ∈ ointeriorEdge a b, ogerm G P a b x 1 p ∧ ogerm G P a b x (-1) (¬p) := by
  let A (x : OV) := ogerm G P a b x 1 True
  have hcl (x : OV) (hx : x ∈ ointeriorEdge a b) : x ∈ closure (oside a b 1) := by
    obtain ⟨s,t,_,_,hr⟩ := hx
    exact oside_closure (oedge_dets (q := a) hr).1 hu
  have hop (p : Prop) : IsOpen {x | ogerm G P a b x 1 p} := isOpen_setOf_eventually_nhds
  let x₀ := (1 : ℝ) • a + (1 : ℝ) • b
  have hx₀ : x₀ ∈ ointeriorEdge a b := ⟨1,1,zero_lt_one,zero_lt_one,rfl⟩
  let U := {x | ogerm G P a b x 1 True}
  let V := {x | ogerm G P a b x 1 False}
  have hcover : ointeriorEdge a b ⊆ U ∪ V := by
    intro x hx
    obtain ⟨p,hp,_⟩ := he x hx
    by_cases h : p
    · exact Or.inl (hp.mono (fun y hy hg hs => (hy hg hs).trans (iff_of_true h trivial)))
    · exact Or.inr (hp.mono (fun y hy hg hs => (hy hg hs).trans (iff_of_false h id)))
  have hdis (x : OV) (hx : x ∈ ointeriorEdge a b) (hu' : x ∈ U) (hv' : x ∈ V) : False :=
    (ogerm_unique hG (hcl x hx) hu' hv').1 trivial
  have hconst (x : OV) (hx : x ∈ ointeriorEdge a b) : A x₀ ↔ A x := by
    have hnot (z w : OV) (hz : z ∈ ointeriorEdge a b) (hw : w ∈ ointeriorEdge a b)
        (hzu : z ∈ U) (hwu : w ∉ U) : False := by
      have hwv := (hcover hw).resolve_left hwu
      obtain ⟨y,hy,hyu,hyv⟩ := (ointeriorEdge_convex a b).isPreconnected
        U V (hop True) (hop False) hcover ⟨z,hz,hzu⟩ ⟨w,hw,hwv⟩
      exact hdis y hy hyu hyv
    exact ⟨fun h => by_contra (hnot x₀ x hx₀ hx h),
      fun h => by_contra (hnot x x₀ hx hx₀ h)⟩
  refine ⟨A x₀, fun x hx => ?_⟩
  obtain ⟨p,hp,hm⟩ := he x hx
  have hiff : A x ↔ p := by
    constructor
    · intro h
      exact (ogerm_unique hG (hcl x hx) hp h).2 trivial
    · intro ht
      exact hp.mono (fun y hy hg hs => (hy hg hs).trans (iff_of_true ht trivial))
  have hh := (hconst x hx).trans hiff
  exact ⟨hp.mono (fun y hy hg hs => (hy hg hs).trans hh.symm),
    hm.mono (fun y hy hg hs => (hy hg hs).trans (not_congr hh.symm))⟩
abbrev ounit := @SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.unitVerts
abbrev oedge := @SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.goodEdges
abbrev ofar := @SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.farCones
abbrev onear := @SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.nearCones
noncomputable abbrev onormal := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm
abbrev Ocone {n : ℕ} (v : OI n → OV) (i : OI n) := oface (v i) (v (oe n i))

theorem onext_ne (n : ℕ) (i : OI n) : oe n i ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  simp only [oe, finRotate_apply, Fin.val_add, Fin.val_one] at hh
  change (i.val + 1) % (n+3) = i.val at hh
  have hi := i.isLt
  by_cases hlt : i.val + 1 < n+3
  · rw [Nat.mod_eq_of_lt hlt] at hh
    omega
  · have heq : i.val + 1 = n+3 := by omega
    rw [heq, Nat.mod_self] at hh
    omega

theorem oface_a (a b : OV) : a ∈ oface a b :=
  ⟨1,0,zero_le_one,le_rfl,by simp⟩

theorem oface_b (a b : OV) : b ∈ oface a b :=
  ⟨0,1,le_rfl,zero_le_one,by simp⟩

theorem ointerior_other {n : ℕ} {v : OI n → OV} {q : OV} (hf : ofar v) (hn : onear v)
    (hd : ∀ i, odet q (v i) (v (oe n i)) ≠ 0) (i j : OI n) (hij : j ≠ i)
    {x : OV} (hx : x ∈ ointeriorEdge (v i) (v (oe n i))) : x ∉ Ocone v j := by
  obtain ⟨s,t,hs,ht,hr⟩ := hx
  have hc : x ∈ Ocone v i := ⟨s,t,hs.le,ht.le,hr⟩
  obtain ⟨_,h1,h2⟩ := oedge_dets (q := q) hr
  intro hj
  by_cases h : j = oe n i
  · subst j
    have hh : x ∈ Ocone v i ∩ Ocone v (oe n i) := ⟨hc,hj⟩
    change x ∈ SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v i ∩
      SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v (oe n i) at hh
    obtain ⟨r,_,he⟩ := (hn i ▸ hh)
    change x = r • v (oe n i) at he
    have hs0 := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_swap_last q (v (oe n i)) x
    change odet q x (v (oe n i)) = -odet q (v (oe n i)) x at hs0
    rw [hs0, he, osmul, odup, mul_zero, neg_zero] at h1
    exact mul_ne_zero hs.ne' (hd i) h1.symm
  by_cases h' : i = oe n j
  · have hh : x ∈ Ocone v j ∩ Ocone v (oe n j) := ⟨hj,h' ▸ hc⟩
    change x ∈ SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v j ∩
      SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v (oe n j) at hh
    obtain ⟨r,_,he⟩ := (hn j ▸ hh)
    change x = r • v (oe n j) at he
    rw [← h'] at he
    rw [he, osmul, odup, mul_zero] at h2
    exact mul_ne_zero ht.ne' (hd i) h2.symm
  · have hh : x ∈ Ocone v i ∩ Ocone v j := ⟨hc,hj⟩
    change x ∈ SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v i ∩
      SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v j at hh
    have hz : x ∈ ({0} : Set OV) := (hf i j hij.symm h h' ▸ hh)
    change x = 0 at hz
    rw [hz, ← zero_smul ℝ (v i), osmul, zero_mul] at h2
    exact mul_ne_zero ht.ne' (hd i) h2.symm

theorem overtex_other {n : ℕ} {v : OI n → OV} {q : OV} (hf : ofar v) (hn : onear v)
    (hd : ∀ i, odet q (v i) (v (oe n i)) ≠ 0) (i k : OI n)
    (hk : k ≠ i) (hk' : k ≠ oe n i) : v (oe n i) ∉ Ocone v k := by
  let b := v (oe n i)
  have hb : b ∈ Ocone v i := oface_b ..
  intro hkface
  by_cases h : i = oe n k
  · have hh : b ∈ Ocone v k ∩ Ocone v (oe n k) := ⟨hkface,h ▸ hb⟩
    change b ∈ SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v k ∩
      SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v (oe n k) at hh
    obtain ⟨a,_,ha⟩ := (hn k ▸ hh)
    have hzero : odet q (v i) b = 0 := by rw [ha, ← h, osmul, odup, mul_zero]
    exact hd i hzero
  · have hh : b ∈ Ocone v i ∩ Ocone v k := ⟨hb,hkface⟩
    change b ∈ SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v i ∩
      SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edgeCone v k at hh
    have hz : b ∈ ({0} : Set OV) := (hf i k hk.symm hk' h ▸ hh)
    change b = 0 at hz
    have hzero : odet q (v i) b = 0 := by rw [hz, ← zero_smul ℝ (v i), osmul, zero_mul]
    exact hd i hzero

theorem oall_germs {n : ℕ} {v : OI n → OV} {q : OV} (hf : ofar v) (hn : onear v)
    (hd : ∀ i, odet q (v i) (v (oe n i)) ≠ 0) :
    ∃ p : OI n → Prop, ∀ i, ∀ x ∈ ointeriorEdge (v i) (v (oe n i)),
        ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x 1 (p i) ∧
        ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x (-1) (¬p i) := by
  have H (i : OI n) := ochoose_sign (s := 1) (hd i) one_ne_zero
  choose u hu using H
  exact Classical.axiomOfChoice fun i => ogerm_edge_uniform (odense (oe n) v q hd) (u i) (hu i)
    (fun x hx => oedge_germ_exists (oe n) v q i hd hx
      (fun j hj => ointerior_other hf hn hd i j hj hx))

theorem onormal_det {n : ℕ} {v : OI n → OV} (hu : ounit v) (he : oedge v) (i : OI n) (x : OV) :
    ∃ d : ℝ, 0 < d ∧ odet (v i) (v (oe n i)) x = d * (onormal n v i ⬝ᵥ x) := by
  let a := v i
  let b := v (oe n i)
  let d := Real.sqrt (crossProduct a b ⬝ᵥ crossProduct a b)
  have hp : 0 < d := Real.sqrt_pos.mpr
    (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_cross_self_pos
      a b (hu i) (hu (oe n i)) (he i).1 (he i).2)
  refine ⟨d,hp,?_⟩
  change odet a b x = d * ((d⁻¹ • crossProduct a b) ⬝ᵥ x)
  rw [odet, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic a b x,
    ← triple_product_eq_det, dotProduct_comm, smul_dotProduct, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hp.ne', one_mul]

theorem onormal_common {n : ℕ} {v : OI n → OV} (hu : ounit v) (he : oedge v)
    (hn : onear v) (i : OI n) :
    ∃ u, u ∈ oside (v i) (v (oe n i)) 1 ∧ u ∈ oside (v (oe n i)) (v (oe n (oe n i))) 1 := by
  let j := oe n i
  let N := onormal n v i
  let M := onormal n v j
  have hN : N ⬝ᵥ N = 1 :=
    (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he i).1
  have hM : M ⬝ᵥ M = 1 :=
    (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he j).1
  obtain ⟨hU, _, hUV⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.turn_vectors hu he i
  obtain ⟨_, _, hV, _, _⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he j
  have hh := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_ne_one hU hV
    (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.turn_distinct hu he i (hn i))
  rw [hUV] at hh
  change -(N ⬝ᵥ M) < 1 at hh
  refine ⟨N + M, ?_, ?_⟩
  · obtain ⟨d,hd,hr⟩ := onormal_det hu he i (N+M)
    change 0 < 1 * odet (v i) (v j) (N+M)
    rw [one_mul, hr]
    apply mul_pos hd
    change 0 < N ⬝ᵥ (N+M)
    rw [dotProduct_add, hN]
    linarith
  · obtain ⟨d,hd,hr⟩ := onormal_det hu he j (N+M)
    change 0 < 1 * odet (v j) (v (oe n j)) (N+M)
    rw [one_mul, hr]
    apply mul_pos hd
    change 0 < M ⬝ᵥ (N+M)
    rw [dotProduct_add, hM, dotProduct_comm M N]
    linarith
theorem oclosure_pair {a b c x u : OV} {s : ℝ}
    (hx : 0 ≤ s * odet a b x) (hx' : 0 ≤ s * odet b c x)
    (hu : u ∈ oside a b s ∩ oside b c s) : x ∈ closure (oside a b s ∩ oside b c s) := by
  have hc : Continuous (fun t : ℝ => (1 : ℝ) • x + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hh (a b : OV) (h : 0 ≤ s * odet a b x) (h' : u ∈ oside a b s) {t : ℝ}
      (ht : 0 < t) : (1 : ℝ) • x + t • u ∈ oside a b s := by
    change 0 < s * odet a b u at h'
    change 0 < s * odet a b ((1 : ℝ) • x + t • u)
    rw [oaff, one_mul, mul_add, mul_left_comm s t]
    exact add_pos_of_nonneg_of_pos h (mul_pos ht h')
  have hm : Set.MapsTo (fun t : ℝ => (1 : ℝ) • x + t • u)
      (Set.Ioi 0) (oside a b s ∩ oside b c s) :=
    fun _ ht => ⟨hh a b hx hu.1 ht, hh b c hx' hu.2 ht⟩
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by simp [closure_Ioi]
  simpa only [one_smul, zero_smul, add_zero] using hm.closure hc h0

theorem oevent_ahead (a b : OV) {U : Set OV} (hU : IsOpen U) (hb : b ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r • a + b ∈ U := by
  have hc : Continuous (fun r : ℝ => r • a + b) :=
    (continuous_id.smul continuous_const).add continuous_const
  have hn : (fun r : ℝ => r • a + b) ⁻¹' U ∈ nhds 0 :=
    (hU.preimage hc).mem_nhds (by simpa using hb)
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by simp [closure_Ioi]
  obtain ⟨t,ht,ht'⟩ := (mem_closure_iff_nhds.1 h0) _ hn
  exact ⟨t,ht',ht⟩

theorem oface_plane {a b x : OV} (h : x ∈ oface a b) : odet a b x = 0 := by
  obtain ⟨s,t,_,_,hr⟩ := h
  exact (oedge_dets (q := a) hr).1

theorem overtex_ball {n : ℕ} {v : OI n → OV} {q : OV} (hf : ofar v) (hn : onear v)
    (hd : ∀ j, odet q (v j) (v (oe n j)) ≠ 0) (i : OI n) :
    ∃ U : Set OV, IsOpen U ∧ Convex ℝ U ∧ v (oe n i) ∈ U ∧
      (∀ z ∈ U, ∀ k, k ≠ i → k ≠ oe n i → z ∉ Ocone v k) ∧
      (∀ z ∈ U, ¬ ∃ a : ℝ, 0 ≤ a ∧ z = a • (-q)) := by
  classical
  let V (k : OI n) := if k = i ∨ k = oe n i then Set.univ else (Ocone v k)ᶜ
  have hv (k : OI n) : IsOpen (V k) := by
    classical
    by_cases hk : k = i ∨ k = oe n i
    · simp only [V,hk,if_true,isOpen_univ,Set.mem_univ]
    · simpa only [V,hk,if_false] using
        (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_face_closed q _ _ (hd k)).isOpen_compl
  let W := {z | odet q (v i) z ≠ 0} ∩ ⋂ k, V k
  have how : IsOpen W := (isClosed_eq (ocont q (v i)) continuous_const).isOpen_compl.inter
    (isOpen_iInter_of_finite hv)
  have hbw : v (oe n i) ∈ W := by
    refine ⟨hd i,Set.mem_iInter.mpr fun k => ?_⟩
    by_cases hk : k = i ∨ k = oe n i
    · simp only [V,hk,if_true,isOpen_univ,Set.mem_univ]
    · simpa only [V,hk,if_false,Set.mem_compl_iff] using overtex_other hf hn hd i k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h))
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp how _ hbw
  refine ⟨Metric.ball (v (oe n i)) r, Metric.isOpen_ball, convex_ball _ _,
    Metric.mem_ball_self hr, ?_, ?_⟩
  · intro z hz k hki hkj
    have hm := Set.mem_iInter.mp (hrW hz).2 k
    simpa only [V, show ¬ (k = i ∨ k = oe n i) from fun h => h.elim hki hkj, if_false, Set.mem_compl_iff] using hm
  · intro z hz hz'
    apply (hrW hz).1
    obtain ⟨a,ha,ha'⟩ := hz'
    exact omarker_pair (q := q) (a := v i) ⟨a,0,ha,le_rfl,by simpa using ha'⟩

theorem obridge {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (v : ι → OV) (q : OV)
    (hd : ∀ j, odet q (v j) (v (e j)) ≠ 0) {U : Set OV} (ho : IsOpen U)
    (hc : Convex ℝ U) {i j : ι} {s : ℝ} (hs : s ≠ 0)
    (hf : ∀ z ∈ U, ∀ k, k ≠ i → k ≠ j → z ∉ oface (v k) (v (e k)))
    (ha : ∀ z ∈ U, ¬ ∃ a : ℝ, 0 ≤ a ∧ z = a • (-q))
    {x y : OV} (hx : x ∈ U) (hy : y ∈ U)
    (hxcl : x ∈ closure (oside (v i) (v (e i)) s ∩ oside (v j) (v (e j)) s))
    (hycl : y ∈ closure (oside (v i) (v (e i)) s ∩ oside (v j) (v (e j)) s))
    {p r : Prop} (hp : ogerm (ogood v q) (opar e v q) (v i) (v (e i)) x s p)
    (hr : ogerm (ogood v q) (opar e v q) (v j) (v (e j)) y s r) : p ↔ r := by
  classical
  let H := oside (v i) (v (e i)) s ∩ oside (v j) (v (e j)) s
  have hH : IsOpen H := (oside_open ..).inter (oside_open ..)
  obtain ⟨A,hA,hoA,hxA⟩ := mem_nhds_iff.mp hp
  obtain ⟨B,hB,hoB,hyB⟩ := mem_nhds_iff.mp hr
  obtain ⟨x',hx',hx'H,hx'G⟩ := oexists_generic (ho.inter hoA) hH (odense e v q hd) ⟨hx,hxA⟩ hxcl
  obtain ⟨y',hy',hy'H,hy'G⟩ := oexists_generic (ho.inter hoB) hH (odense e v q hd) ⟨hy,hyB⟩ hycl
  have hf' (z : OV) (hz : z ∈ U ∩ H) (k : ι) : z ∉ oface (v k) (v (e k)) := by
    by_cases hk : k = i
    · subst k
      intro h
      have hz' := hz.2.1
      change 0 < s * odet (v i) (v (e i)) z at hz'
      rw [oface_plane h, mul_zero] at hz'
      exact (lt_irrefl _ hz')
    by_cases hk' : k = j
    · subst k
      intro h
      have hz' := hz.2.2
      change 0 < s * odet (v j) (v (e j)) z at hz'
      rw [oface_plane h, mul_zero] at hz'
      exact (lt_irrefl _ hz')
    · exact hf z hz.1 k hk hk'
  have hh := oconst e v q hd (hc.inter ((oside_convex ..).inter (oside_convex ..))).isPreconnected
    hf' (fun z hz => ha z hz.1) ⟨hx'.1,hx'H⟩ ⟨hy'.1,hy'H⟩ hx'G hy'G
  exact ((hA hx'.2) hx'G hx'H.1).symm.trans (hh.trans ((hB hy'.2) hy'G hy'H.2))

theorem overtex_same {n : ℕ} {v : OI n → OV} {q : OV} (hu : ounit v) (he : oedge v)
    (hf : ofar v) (hn : onear v) (hd : ∀ i, odet q (v i) (v (oe n i)) ≠ 0)
    (p : OI n → Prop) (h : ∀ i, ∀ x ∈ ointeriorEdge (v i) (v (oe n i)),
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x 1 (p i) ∧
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x (-1) (¬p i)) (i : OI n) :
    p i ↔ p (oe n i) := by
  let j := oe n i
  let a := v i
  let b := v j
  let c := v (oe n j)
  obtain ⟨U,ho,hc,hb,hf',ha⟩ := overtex_ball hf hn hd i
  obtain ⟨r,hr,hx⟩ := oevent_ahead a b ho hb
  obtain ⟨t,ht,hy⟩ := oevent_ahead c b ho hb
  let x := r • a + b
  let y := b + t • c
  have hx0 : x = r • a + (1 : ℝ) • b := by simp [x]
  have hy0 : y = (1 : ℝ) • b + t • c := by simp [y]
  have hxu : x ∈ U := hx
  have hyu : y ∈ U := by simpa [y,add_comm] using hy
  have Hx := h i x ⟨r,1,hr,zero_lt_one,hx0⟩
  have Hy := h j y ⟨1,t,zero_lt_one,ht,hy0⟩
  have Dc : odet b c a = odet a b c :=
    (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic b c a)
  have hdx : odet b c x = r * odet a b c := by
    rw [hx0, oaff, Dc, odupq, mul_zero, add_zero]
  have hdy : odet a b y = t * odet a b c := by
    rw [hy0, oaff, odup, mul_zero, zero_add]
  obtain ⟨u,hu'⟩ := onormal_common hu he hn i
  have hmain (s : ℝ) (hs : s ≠ 0) (hD : 0 ≤ s * odet a b c)
      (hw : ∃ w, w ∈ oside a b s ∩ oside b c s) {P Q : Prop}
      (hX : ogerm (ogood v q) (opar (oe n) v q) a b x s P)
      (hY : ogerm (ogood v q) (opar (oe n) v q) b c y s Q) : P ↔ Q := by
    obtain ⟨w,hw⟩ := hw
    apply obridge (oe n) v q hd ho hc hs hf' ha hxu hyu _ _ hX hY
    · apply oclosure_pair _ _ hw
      · rw [(oedge_dets (q := q) hx0).1, mul_zero]
      · rw [hdx, mul_left_comm]; exact mul_nonneg hr.le hD
    · apply oclosure_pair _ _ hw
      · rw [hdy, mul_left_comm]; exact mul_nonneg ht.le hD
      · rw [(oedge_dets (q := q) hy0).1, mul_zero]
  by_cases hd' : 0 ≤ odet a b c
  · exact hmain 1 one_ne_zero (by simpa using hd') ⟨u,hu'⟩ Hx.1 Hy.1
  · have hum : -u ∈ oside a b (-1) ∩ oside b c (-1) := by
      have hneg (a b : OV) (h' : u ∈ oside a b 1) : -u ∈ oside a b (-1) := by
        change 0 < 1 * odet a b u at h'
        change 0 < (-1 : ℝ) * odet a b (-u)
        rw [← neg_one_smul ℝ u, osmul]
        simpa using h'
      exact ⟨hneg a b hu'.1,hneg b c hu'.2⟩
    have hm : (¬ p i) ↔ ¬ p j := hmain (-1) (by norm_num)
      (by simpa using le_of_not_ge hd') ⟨-u,hum⟩ Hx.2 Hy.2
    exact ⟨fun h => by_contra (fun hh => (hm.mpr hh) h),
      fun h => by_contra (fun hh => (hm.mp hh) h)⟩

theorem ocycle {n : ℕ} (p : OI n → Prop) (h : ∀ i, p i ↔ p (oe n i)) (i : OI n) :
    p 0 ↔ p i := by
  rcases i with ⟨k,hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < n+3 := by omega
    have he : oe n ⟨k,hk'⟩ = ⟨k+1,hk⟩ := by
      apply Fin.ext
      simp only [oe, finRotate_apply, Fin.val_add, Fin.val_one]
      exact Nat.mod_eq_of_lt hk
    exact (ih hk').trans (he ▸ h ⟨k,hk'⟩)
noncomputable abbrev opt := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt
noncomputable abbrev olen := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen
noncomputable abbrev otan := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng
noncomputable abbrev oK := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK
noncomputable abbrev ochord := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.chord

theorem opt_interior {n : ℕ} {v : OI n → OV} (hu : ounit v) (he : oedge v)
    (i : OI n) {s : ℝ} (hs : 0 < s) (hsl : s < olen n v i) :
    opt n v i s ∈ ointeriorEdge (v i) (v (oe n i)) := by
  let L := olen n v i
  have hL := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_length he i
  have hsin : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL.1 hL.2
  have h1 : 0 < Real.sin (L-s) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hL.2])
  have h2 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (hsl.trans hL.2)
  refine ⟨Real.sin (L-s) / Real.sin L, Real.sin s / Real.sin L,
    div_pos h1 hsin, div_pos h2 hsin, ?_⟩
  have hb : v (oe n i) = Real.cos L • v i + Real.sin L • otan n v i :=
    (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_end hu he i).symm
  have hA : Real.sin (L-s) / Real.sin L + Real.sin s / Real.sin L * Real.cos L = Real.cos s := by
    rw [Real.sin_sub]
    field_simp
    <;> ring
  have hB : Real.sin s / Real.sin L * Real.sin L = Real.sin s := div_mul_cancel₀ _ hsin.ne'
  change Real.cos s • v i + Real.sin s • otan n v i = _
  conv_rhs => rw [hb, smul_add, smul_smul, ← add_assoc, ← add_smul, hA, smul_smul, hB]

theorem ounit_cone_arc {n : ℕ} {v : OI n → OV} (hu : ounit v) (he : oedge v)
    (i : OI n) {x : OV} (hx : x ⬝ᵥ x = 1) (hc : x ∈ Ocone v i) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ olen n v i ∧ x = opt n v i r := by
  obtain ⟨s,t,hs,ht,hx'⟩ := hc
  let L := olen n v i
  let A := s + t * Real.cos L
  let B := t * Real.sin L
  let a := v i
  let T := otan n v i
  have hL := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_length he i
  have hsin : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL.1 hL.2
  have hb : v (oe n i) = Real.cos L • a + Real.sin L • T :=
    (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_end hu he i).symm
  have hxrep : x = A • a + B • T := by
    rw [hx', hb, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]

  obtain ⟨_,_,hT,hTa,_⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he i
  have hTa' : T ⬝ᵥ a = 0 := hTa
  have haT : a ⬝ᵥ T = 0 := by rw [dotProduct_comm]; exact hTa'
  have haa : a ⬝ᵥ a = 1 := hu i
  have hTT : T ⬝ᵥ T = 1 := hT
  have hsq : A ^ 2 + B ^ 2 = 1 := by
    rw [hxrep] at hx
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      haa,hTT,hTa',haT,mul_one,mul_zero,zero_add,add_zero] at hx
    nlinarith only [hx]
  have hlo : -1 ≤ A := by nlinarith [sq_nonneg (A+1), sq_nonneg B]
  have hhi : A ≤ 1 := by nlinarith [sq_nonneg (A-1), sq_nonneg B]
  let r := Real.arccos A
  have hcos : Real.cos r = A := Real.cos_arccos hlo hhi
  have hB : 0 ≤ B := mul_nonneg ht hsin.le
  have hsineq : Real.sin r = B := by
    rw [show r = Real.arccos A from rfl, Real.sin_arccos, ← Real.sqrt_sq hB]
    congr 1
    linarith only [hsq]
  have hr0 : 0 ≤ r := Real.arccos_nonneg _
  have hrπ : r ≤ Real.pi := Real.arccos_le_pi _
  have hgood : 0 ≤ Real.sin (L-r) := by
    rw [Real.sin_sub,hcos,hsineq]
    dsimp [A,B]
    nlinarith only [mul_nonneg hs hsin.le]
  have hrL : r ≤ L := by
    by_contra! h
    have hneg := Real.sin_pos_of_pos_of_lt_pi (show 0 < r-L by linarith)
      (show r-L < Real.pi by linarith [hL.1])
    rw [show L-r = -(r-L) by ring, Real.sin_neg] at hgood
    linarith
  refine ⟨r,hr0,hrL,?_⟩
  change x = Real.cos r • a + Real.sin r • T
  rw [hcos,hsineq,hxrep]

noncomputable def olat (u N : OV) (t : ℝ) : OV := Real.cos t • u + Real.sin t • N

theorem olat_unit {u N : OV} (hu : u ⬝ᵥ u = 1) (hN : N ⬝ᵥ N = 1) (hp : u ⬝ᵥ N = 0)
    (t : ℝ) : olat u N t ⬝ᵥ olat u N t = 1 := by
  have hp' : N ⬝ᵥ u = 0 := by rw [dotProduct_comm,hp]
  simp only [olat,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    hu,hN,hp,hp',mul_one,mul_zero,zero_add,add_zero]
  nlinarith only [Real.cos_sq_add_sin_sq t]

theorem olat_sign {n : ℕ} {v : OI n → OV} (hu : ounit v) (he : oedge v) (i : OI n)
    (s t : ℝ) : ∃ d > 0, odet (v i) (v (oe n i)) (olat (opt n v i s) (onormal n v i) t) =
      d * Real.sin t := by
  obtain ⟨d,hd,hr⟩ := onormal_det hu he i (olat (opt n v i s) (onormal n v i) t)
  have hN := (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he i).1
  have hpt := (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.pt_data hu he i s).2
  refine ⟨d,hd,?_⟩
  rw [hr,olat,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_comm (onormal n v i) (opt n v i s),hpt]
  change _ * (Real.cos t * 0 + Real.sin t * (onormal n v i ⬝ᵥ onormal n v i)) = _
  rw [hN,mul_one,mul_zero,zero_add]

theorem oapex_lat {n : ℕ} {v : OI n → OV} {q : OV} (hu : ounit v) (he : oedge v)
    (i : OI n) (hd : odet q (v i) (v (oe n i)) ≠ 0) :
    ∃ τ > 0, ∀ s t, |t| < τ → ¬ ∃ a : ℝ, 0 ≤ a ∧ olat (opt n v i s) (onormal n v i) t = a • (-q) := by
  let N := onormal n v i
  have hN : N ⬝ᵥ N = 1 :=
    (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he i).1
  obtain ⟨d,hd',hh⟩ := onormal_det hu he i q
  have hqN : N ⬝ᵥ q ≠ 0 := by
    intro h
    rw [h,mul_zero] at hh
    apply hd
    exact (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic (v i) (v (oe n i)) q).symm.trans hh
  let a₀ := (Real.sqrt (q ⬝ᵥ q))⁻¹
  have hq : q ≠ 0 := by intro h; apply hqN; simp [h]
  have hpos : 0 < Real.sqrt (q ⬝ᵥ q) := Real.sqrt_pos.mpr (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne hq)
  refine ⟨|a₀ * (N ⬝ᵥ q)|, abs_pos.mpr (mul_ne_zero (inv_ne_zero hpos.ne') hqN), ?_⟩
  rintro s t ht ⟨a,ha,hrep⟩
  obtain ⟨hp,hpn⟩ := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.pt_data hu he i s
  have hunit := olat_unit hp hN hpn t
  rw [hrep,smul_neg,← neg_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hunit
  have hsq := Real.sq_sqrt (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne hq).le
  have haa : a = a₀ := by
    change a = (Real.sqrt (q ⬝ᵥ q))⁻¹
    rw [← one_div]
    apply (eq_div_iff hpos.ne').mpr
    change a * Real.sqrt (q ⬝ᵥ q) = 1
    have h' : (a * Real.sqrt (q ⬝ᵥ q)) ^ 2 = 1 := by
      rw [mul_pow,hsq]
      nlinarith only [hunit]
    have hnn := mul_nonneg ha hpos.le
    nlinarith only [h', hnn, sq_nonneg (a * Real.sqrt (q ⬝ᵥ q) - 1)]
  have hL : N ⬝ᵥ olat (opt n v i s) N t = Real.sin t := by
    rw [olat,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_comm N (opt n v i s),hpn]
    change Real.cos t * 0 + Real.sin t * (N ⬝ᵥ N) = Real.sin t
    simp [hN]
  rw [hrep, haa, dotProduct_smul,smul_eq_mul,dotProduct_neg] at hL
  have hh' : |Real.sin t| = |a₀ * (N ⬝ᵥ q)| := by rw [← hL, mul_neg, abs_neg]
  exact (not_lt_of_ge ((show |Real.sin t| ≤ |t| from Real.abs_sin_le_abs))) (by rwa [hh'])
theorem olat_good {n : ℕ} {v : OI n → OV} {q u N : OV} {h : ℝ}
    (hg : olat u N h ∈ ogood v q) :
    ∀ᶠ t in nhds (0 : ℝ), t ≠ 0 → olat u N t ∈ ogood v q := by
  have ev (j : OI n) : ∀ᶠ t in nhds (0 : ℝ), t ≠ 0 → odet q (v j) (olat u N t) ≠ 0 := by
    by_cases h0 : odet q (v j) u = 0
    · have hg' : odet q (v j) N ≠ 0 := by
        intro hz
        apply hg j
        rw [olat,oaff,h0,hz,mul_zero,mul_zero,zero_add]
      have ht : ∀ᶠ t in nhds (0 : ℝ), |t| < Real.pi :=
        continuous_abs.continuousAt.eventually_lt continuous_const.continuousAt (by simp [Real.pi_pos])
      filter_upwards [ht] with t ht ht'
      have hsin : Real.sin t ≠ 0 := by
        rcases lt_or_gt_of_ne ht' with hn | hp
        · intro he
          have hh := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hn) (by linarith [(abs_lt.mp ht).1])
          rw [Real.sin_neg,he,neg_zero] at hh
          exact (lt_irrefl 0 hh)
        · exact (Real.sin_pos_of_pos_of_lt_pi hp (abs_lt.mp ht).2).ne'
      rw [olat,oaff,h0,mul_zero,zero_add]
      exact mul_ne_zero hsin hg'
    · have hc : Continuous (fun t => odet q (v j) (olat u N t)) :=
        (ocont q (v j)).comp ((Real.continuous_cos.smul continuous_const).add
          (Real.continuous_sin.smul continuous_const))
      have hh : ∀ᶠ t in nhds (0 : ℝ), odet q (v j) (olat u N t) ≠ 0 :=
        (isClosed_eq hc continuous_const).isOpen_compl.mem_nhds (x := (0 : ℝ))
        (show odet q (v j) (olat u N 0) ≠ 0 by simpa [olat] using h0)
      exact hh.mono (fun t ht _ => ht)
  exact (Filter.eventually_all.mpr ev).mono (fun t ht ht' j => ht j ht')

theorem ointerpolate_parity {n : ℕ} {v : OI n → OV} {q u N : OV} (i : OI n)
    (hd : ∀ j, odet q (v j) (v (oe n j)) ≠ 0) {h : ℝ} (hh : h ≠ 0)
    (hg : olat u N h ∈ ogood v q)
    (hf : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ j, olat u N (t*h) ∉ Ocone v j)
    (ha : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ¬ ∃ a : ℝ, 0 ≤ a ∧ olat u N (t*h) = a • (-q))
    {s : ℝ} (hs : ∀ t ∈ Set.Ioc (0 : ℝ) 1, olat u N (t*h) ∈ oside (v i) (v (oe n i)) s)
    {p : Prop} (hp : ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) u s p) :
    opar (oe n) v q (olat u N h) ↔ p := by
  let f := fun t : ℝ => olat u N (t*h)
  have hc : Continuous (olat u N) := (Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)
  have hfh : Continuous (fun t : ℝ => t*h) := continuous_id.mul continuous_const
  have hfc : Continuous f := hc.comp hfh
  have h0 : f 0 = u := by simp [f,olat]
  have hg' : ∀ᶠ t in nhds (0 : ℝ), t*h ≠ 0 → f t ∈ ogood v q := by
    have hT := hfh.continuousAt (x := (0 : ℝ))
    change Filter.Tendsto (fun t : ℝ => t*h) (nhds 0) (nhds ((fun t : ℝ => t*h) 0)) at hT
    rw [show (fun t : ℝ => t*h) 0 = 0 by simp] at hT
    exact hT.eventually (olat_good hg)
  have hp' : ∀ᶠ t in nhds (0 : ℝ), f t ∈ ogood v q →
      f t ∈ oside (v i) (v (oe n i)) s → (opar (oe n) v q (f t) ↔ p) := by
    have hT := hfc.continuousAt (x := (0 : ℝ))
    change Filter.Tendsto f (nhds 0) (nhds (f 0)) at hT
    rw [h0] at hT
    exact hT.eventually hp
  have hcl : (0 : ℝ) ∈ closure (Set.Ioc 0 1) := by
    rw [closure_Ioc (ne_of_lt zero_lt_one)]
    exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨t,ht,ht'⟩ := (mem_closure_iff_nhds.1 hcl) _ (hg'.and hp')
  have hG := ht.1 (mul_ne_zero ht'.1.ne' hh)
  have het := ht.2 hG (hs t ht')
  have h1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  have hfh' : f 1 = olat u N h := by simp [f]
  exact (oconst (oe n) v q hd ((convex_Ioc 0 1).isPreconnected.image f hfc.continuousOn)
    (by rintro _ ⟨z,hz,rfl⟩; exact hf z hz) (by rintro _ ⟨z,hz,rfl⟩; exact ha z hz)
    ⟨1,h1,hfh'⟩ ⟨t,ht',rfl⟩ hg hG).trans het

noncomputable abbrev ocell := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell
abbrev oshift := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgShift
noncomputable abbrev ocount := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount
noncomputable abbrev osphere (p : ℝ × ℝ) := SphereLib.Slepian.toSphere p.1 p.2

theorem olat_off_other {n : ℕ} {v : OI n → OV} (hu : ounit v) (he : oedge v)
    (hf : ofar v) (hn : onear v) :
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i j : OI n), j ≠ i → ∀ s t,
      (oK n v - 1 / 4) * δ ≤ s → (oK n v - 1 / 4) * δ ≤ olen n v i - s → |t| < δ →
      olat (opt n v i s) (onormal n v i) t ∉ Ocone v j := by
  classical
  choose τ hp hgap using fun p : OI n × OI n =>
    SphereLib.Internal.Region.PolygonVertexCellCondition.FootpointSeparation.pfsep_arc_pair hu he hf hn p.1 p.2
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  refine ⟨τ m,hp m,?_⟩
  intro δ hδ hτ i j hij s t hs hs' ht hcone
  obtain ⟨hu',hun⟩ := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.pt_data hu he i s
  have hN := (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he i).1
  obtain ⟨r,hr,hr',heq⟩ := ounit_cone_arc hu he j (olat_unit hu' hN hun t) hcone
  have hsep := hgap (i,j) hij.symm δ hδ (hτ.trans_le (hm (i,j) (Finset.mem_univ _))) s r hs hs' hr hr'
  have hle := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.chord_lat
    _ _ hu' hN hun t
  change ochord (opt n v i s) (olat (opt n v i s) (onormal n v i) t) ≤ |t| at hle
  rw [heq] at hle
  change 3*δ/2 < ochord (opt n v i s) (opt n v j r) at hsep
  linarith

theorem ocell_sign {n : ℕ} {v : OI n → OV} {q : OV} (hu : ounit v) (he : oedge v)
    (hf : ofar v) (hn : onear v) (hd : ∀ i, odet q (v i) (v (oe n i)) ≠ 0)
    (hp : ∀ i, ∀ x ∈ ointeriorEdge (v i) (v (oe n i)),
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x 1 True ∧
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x (-1) False) :
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ σ, oshift n δ σ → ∀ i k,
      k < ocount n v δ (oK n v * δ) i → ∀ z ∈ ocell n v δ (oK n v * δ) σ i k,
      osphere z ∈ ogood v q → odet (v i) (v (oe n i)) (osphere z) ≠ 0 →
      (opar (oe n) v q (osphere z) ↔ 0 < odet (v i) (v (oe n i)) (osphere z)) := by
  classical
  obtain ⟨τ₀,hτ₀,hsep⟩ := olat_off_other hu he hf hn
  choose τ₁ hτ₁ havo using fun i => oapex_lat hu he i (hd i)
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ τ₁ Finset.univ_nonempty
  refine ⟨min τ₀ (min (τ₁ m) Real.pi), lt_min hτ₀ (lt_min (hτ₁ m) Real.pi_pos), ?_⟩
  intro δ hδ hτ σ hσ i k hk z hz hzG hzD
  obtain ⟨s,h,hs,hh,hrep⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.cell_coords
      (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.edge_frame hu he) hz
  obtain ⟨ha,hb⟩ := SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.cell_trim hδ hσ hk hs
  let u := opt n v i s
  let N := onormal n v i
  change osphere z = olat u N h at hrep
  have hK := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.pgK_ge_two n v
  have hmargin : 0 < (oK n v - 1/4) * δ := mul_pos (by linarith) hδ
  have hint := opt_interior hu he i (hmargin.trans_le ha) (by linarith)
  have hh' : h ≠ 0 := by
    intro h0
    obtain ⟨d,_,hd'⟩ := olat_sign hu he i s h
    apply hzD
    rw [hrep,hd',h0,Real.sin_zero,mul_zero]
  have hsmall (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : |t*h| < δ := by
    rw [abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hh
  have hmarker t (ht : t ∈ Set.Ioc (0 : ℝ) 1) := havo i s (t*h) ((hsmall t ht).trans
    ((hτ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans_le (hm i (Finset.mem_univ _))))
  have hspos (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hpos : 0 < h) :
      olat u N (t*h) ∈ oside (v i) (v (oe n i)) 1 := by
    obtain ⟨d,hd',heq⟩ := olat_sign hu he i s (t*h)
    change 0 < 1 * odet (v i) (v (oe n i)) (olat u N (t*h))
    rw [one_mul,heq]
    exact mul_pos hd' (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 hpos)
      ((abs_lt.mp (hsmall t ht)).2.trans (hτ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))))
  have hsneg (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hneg : h < 0) :
      olat u N (t*h) ∈ oside (v i) (v (oe n i)) (-1) := by
    obtain ⟨d,hd',heq⟩ := olat_sign hu he i s (t*h)
    have hsn := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (mul_neg_of_pos_of_neg ht.1 hneg))
      (by linarith [(abs_lt.mp (hsmall t ht)).1, hτ.trans_le ((min_le_right _ _).trans (min_le_right _ _) )])
    rw [Real.sin_neg] at hsn
    change 0 < (-1 : ℝ) * odet (v i) (v (oe n i)) (olat u N (t*h))
    rw [heq,neg_mul,one_mul, ← mul_neg]
    exact mul_pos hd' hsn
  have hfo t (ht : t ∈ Set.Ioc (0 : ℝ) 1) j : olat u N (t*h) ∉ Ocone v j := by
    by_cases hij : j = i
    · subst j
      intro hc
      have heq := oface_plane hc
      rcases lt_or_gt_of_ne hh' with hneg | hpos
      · have hs := hsneg t ht hneg
        change 0 < (-1 : ℝ) * odet (v i) (v (oe n i)) (olat u N (t*h)) at hs
        rw [heq,mul_zero] at hs
        exact lt_irrefl _ hs
      · have hs := hspos t ht hpos
        change 0 < (1 : ℝ) * odet (v i) (v (oe n i)) (olat u N (t*h)) at hs
        rw [heq,mul_zero] at hs
        exact lt_irrefl _ hs
    · exact hsep δ hδ (hτ.trans_le (min_le_left _ _)) i j hij s (t*h) ha hb (hsmall t ht)
  rw [hrep] at hzG ⊢
  have h1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  rcases lt_or_gt_of_ne hh' with hneg | hpos
  · have hh0 := ointerpolate_parity i hd hh' hzG hfo hmarker (fun t ht => hsneg t ht hneg) (hp i u hint).2
    have hd0 := hsneg 1 h1 hneg
    change 0 < (-1 : ℝ) * odet (v i) (v (oe n i)) (olat u N (1*h)) at hd0
    rw [one_mul] at hd0
    exact hh0.trans (iff_of_false id (by linarith))
  · have hh0 := ointerpolate_parity i hd hh' hzG hfo hmarker (fun t ht => hspos t ht hpos) (hp i u hint).1
    have hd0 := hspos 1 h1 hpos
    change 0 < (1 : ℝ) * odet (v i) (v (oe n i)) (olat u N (1*h)) at hd0
    rw [one_mul,one_mul] at hd0
    exact hh0.trans (iff_of_true trivial hd0)
noncomputable abbrev oarea := SphereLib.Slepian.regionArea
noncomputable def oGC (a : OV) : Set (ℝ × ℝ) := {z | a ⬝ᵥ osphere z = 0}
def oNull (A : Set (ℝ × ℝ)) : Prop := MeasurableSet A ∧ oarea A = 0

theorem oGC_null {a : OV} (ha : a ≠ 0) : oNull (oGC a) :=
  ⟨SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.gc_meas a,
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.gc_null_ne a ha⟩

theorem oNull_union {A B : Set (ℝ × ℝ)} (ha : oNull A) (hb : oNull B) : oNull (A ∪ B) := by
  have h := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.regionArea_union_le A B ha.1 hb.1
  change oarea (A ∪ B) ≤ oarea A + oarea B at h
  rw [ha.2,hb.2,add_zero] at h
  exact ⟨ha.1.union hb.1, le_antisymm h
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.regionArea_nonneg _)⟩

theorem oNull_finite {ι : Type*} (A : ι → Set (ℝ × ℝ)) (hA : ∀ j, oNull (A j))
    (s : Finset ι) : oNull (⋃ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by simp [oarea, SphereLib.Slepian.regionArea]⟩
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact oNull_union (hA j) ih

theorem oNull_subset {A B : Set (ℝ × ℝ)} (h : A ⊆ B) (hm : MeasurableSet A) (hB : oNull B) :
    oarea A = 0 := by
  exact le_antisymm ((SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.regionArea_mono h hm hB.1).trans_eq hB.2)
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.regionArea_nonneg A)

theorem oGeneric_null {n : ℕ} {v : OI n → OV} {q : OV}
    (hd : ∀ j, odet q (v j) (v (oe n j)) ≠ 0) : oNull {z | osphere z ∉ ogood v q} := by
  have hA (j : OI n) : oNull (oGC (crossProduct q (v j))) := oGC_null
    (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_cross_ne q _ _ (hd j))
  have heq : {z | osphere z ∉ ogood v q} =
      ⋃ j ∈ (Finset.univ : Finset (OI n)), oGC (crossProduct q (v j)) := by
    ext z
    have h (j : OI n) : odet q (v j) (osphere z) = crossProduct q (v j) ⬝ᵥ osphere z := by
      rw [odet, SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic q (v j) (osphere z),
        ← triple_product_eq_det, dotProduct_comm]
    simp only [ogood, oGC, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_univ, exists_const, not_forall,
      not_not, h]
  rw [heq]
  exact oNull_finite _ hA _

noncomputable abbrev oy := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc
noncomputable abbrev oa2 := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.a2v
noncomputable abbrev oframe := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame
noncomputable abbrev ocenter := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre
noncomputable abbrev ohalf (n : ℕ) (v : OI n → OV) (δ : ℝ) (σ : OI n → ℝ) (i : OI n) (k : ℕ) (s : ℝ) :=
  SphereLib.Slepian.rotCell δ s (oframe n v i (ocenter n v δ σ i k))

theorem oa2_ne {n : ℕ} {v : OI n → OV} (hu : ounit v) (he : oedge v)
    (δ : ℝ) (σ : OI n → ℝ) (i : OI n) (k : ℕ) : oa2 n v δ σ i k ≠ 0 := by
  let c := ocenter n v δ σ i k
  let U := oframe n v i c
  let X : OV := fun r => U r 1
  let Y : OV := fun r => U r 0
  obtain ⟨hn,hna,ht,hta,htn⟩ :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he i
  have hXX : X ⬝ᵥ X = 1 :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_diag _ _ _ c (hu i) ht hn hta hna htn 1
  have hYX : Y ⬝ᵥ X = 0 :=
    (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonTangentFrame.pf_off _ _ _ c (hu i) ht hn hta hna htn 0 1).resolve_left (by decide)
  intro hz
  have hx : (X + Real.tan (δ/2) • Y) ⬝ᵥ X = 0 := by
    change oa2 n v δ σ i k ⬝ᵥ X = 0
    rw [hz,zero_dotProduct]
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul,hXX,hYX,mul_zero,add_zero] at hx
  norm_num at hx

theorem oarea_partition {Ω C L R E : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) (hC : MeasurableSet C)
    (hL : MeasurableSet L) (hR : MeasurableSet R) (hE : oNull E)
    (hLC : L ⊆ C) (hRC : R ⊆ C) (hcover : C ⊆ L ∪ R ∪ E)
    (hl : ∀ z ∈ L, z ∉ E → z ∈ Ω) (hr : ∀ z ∈ R, z ∉ E → z ∉ Ω) :
    oarea (symmDiff (Ω ∩ C) L) + oarea (symmDiff (Ωᶜ ∩ C) R) ≤ 0 := by
  have hleft : symmDiff (Ω ∩ C) L ⊆ E := by
    intro z hz
    by_contra he
    rcases Set.mem_symmDiff.1 hz with h | h
    · rcases hcover h.1.2 with h' | h'
      · exact h'.elim h.2 (fun hR' => hr z hR' he h.1.1)
      · exact he h'
    · exact h.2 ⟨hl z h.1 he,hLC h.1⟩
  have hright : symmDiff (Ωᶜ ∩ C) R ⊆ E := by
    intro z hz
    by_contra he
    rcases Set.mem_symmDiff.1 hz with h | h
    · rcases hcover h.1.2 with h' | h'
      · exact h'.elim (fun hL' => h.1.1 (hl z hL' he)) h.2
      · exact he h'
    · exact h.2 ⟨hr z h.1 he,hRC h.1⟩
  rw [oNull_subset hleft ((hΩ.inter hC).symmDiff hL) hE,
    oNull_subset hright ((hΩ.compl.inter hC).symmDiff hR) hE,add_zero]

def oregion {n : ℕ} (v : OI n → OV) (q : OV) : Set (ℝ × ℝ) :=
  {z | opar (oe n) v q (osphere z)}

theorem ohalf_sign {n : ℕ} {v : OI n → OV} (hu : ounit v) (he : oedge v)
    (δ : ℝ) (σ : OI n → ℝ) (i : OI n) (k : ℕ) (z : ℝ × ℝ) :
    (z ∈ ohalf n v δ σ i k 1 → 0 < odet (v i) (v (oe n i)) (osphere z)) ∧
    (z ∈ ohalf n v δ σ i k (-1) → odet (v i) (v (oe n i)) (osphere z) < 0) := by
  obtain ⟨d,hd,heq⟩ := onormal_det hu he i (osphere z)
  rw [heq, ← SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.yc_col2 n v δ σ i k z]
  constructor <;> intro hz <;> rw [ohalf, SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_rot_yc] at hz
  · exact mul_pos hd (Real.arcsin_pos.mp (by simpa only [one_mul] using hz.2.2.1))
  · apply mul_neg_of_pos_of_neg hd
    apply (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.arcsin_neg_iff _).mp
    linarith only [hz.2.2.1]

theorem oarea_cover {n : ℕ} (v : OI n → OV) (δ : ℝ) (σ : OI n → ℝ) (i : OI n) (k : ℕ) :
    ocell n v δ (oK n v * δ) σ i k ⊆
      ohalf n v δ σ i k 1 ∪ ohalf n v δ σ i k (-1) ∪ (oGC (onormal n v i) ∪ oGC (oa2 n v δ σ i k)) := by
  intro z hz
  rcases SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cell_split n v δ σ i k z hz with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_gcA n v δ σ i k z h))
  · right; right
    change oa2 n v δ σ i k ⬝ᵥ osphere z = 0
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.a2v_dot n v δ σ i k z]
    have hh := (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_cell_yc n v δ σ i k z).mp hz
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.tan_half_key δ _ _ hh.1 h

theorem omask {n : ℕ} {v : OI n → OV} {q : OV} (hu : ounit v) (he : oedge v)
    (hf : ofar v) (hn : onear v) (hd : ∀ i, odet q (v i) (v (oe n i)) ≠ 0)
    (hp : ∀ i, ∀ x ∈ ointeriorEdge (v i) (v (oe n i)),
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x 1 True ∧
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x (-1) False) :
    pnMask n v (oregion v q) := by
  obtain ⟨τ,hτ,h⟩ := ocell_sign hu he hf hn hd hp
  refine ⟨τ,hτ,?_⟩
  intro δ hδ hδτ σ hσ i k hk
  let E := oGC (onormal n v i) ∪ oGC (oa2 n v δ σ i k) ∪ {z | osphere z ∉ ogood v q}
  have hn' : onormal n v i ≠ 0 := by
    intro hh
    have H : onormal n v i ⬝ᵥ onormal n v i = 1 :=
      (SphereLib.Internal.Region.PolygonVertexCellCondition.AdjacentEdgeCellSeparation.frame_data hu he i).1
    rw [hh,zero_dotProduct] at H
    norm_num at H
  have hEN : oNull E := oNull_union (oNull_union (oGC_null hn') (oGC_null (oa2_ne hu he δ σ i k)))
    (oGeneric_null hd)
  have hm := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_region_meas (oe n) v q hd
  have hC := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.pl_cell n v δ (oK n v * δ) σ i k
  let U := oframe n v i (ocenter n v δ σ i k)
  have hL := SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas (U := U) δ 1
  have hR := SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas (U := U) δ (-1)
  have hl z := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.b1_cell n v δ σ i k z
  have hr z := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.b2_cell n v δ σ i k z
  apply oarea_partition hm hC hL hR hEN (fun z => hl z) (fun z => hr z)
  · intro z hz
    exact (oarea_cover v δ σ i k hz).elim Or.inl (fun h' => Or.inr (Or.inl h'))
  · intro z hz hzE
    have hG : osphere z ∈ ogood v q := by
      by_contra h'; exact hzE (Or.inr h')
    have hD := (ohalf_sign hu he δ σ i k z).1 hz
    exact (h δ hδ hδτ σ hσ i k hk z (hl z hz) hG hD.ne').mpr hD
  · intro z hz hzE
    have hG : osphere z ∈ ogood v q := by
      by_contra h'; exact hzE (Or.inr h')
    have hD := (ohalf_sign hu he δ σ i k z).2 hz
    exact fun h' => (not_lt_of_ge hD.le) ((h δ hδ hδτ σ hσ i k hk z (hr z hz) hG hD.ne).mp h')
theorem odet_swap (a b x : OV) : odet b a x = -odet a b x := by
  unfold odet
  rw [SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic b a x,
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic a b x]
  exact SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_swap_last x a b

theorem ogood_rev {n : ℕ} (v : OI n → OV) (q x : OV) : x ∈ ogood (pnRev n v) q ↔ x ∈ ogood v q := by
  change (∀ i, odet q (v (Fin.rev i)) x ≠ 0) ↔ ∀ i, odet q (v i) x ≠ 0
  exact ⟨fun h i => by simpa only [Fin.rev_rev] using h (Fin.rev i), fun h i => h (Fin.rev i)⟩

theorem opar_rev {n : ℕ} (v : OI n → OV) (q x : OV) :
    opar (oe n) (pnRev n v) q x ↔ opar (oe n) v q x := by
  unfold opar ocross SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pgCrosses
  rw [SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.card_cross n v q x]

theorem ogerm_rev {n : ℕ} {v : OI n → OV} {q : OV}
    (hp : ∀ i, ∀ x ∈ ointeriorEdge (v i) (v (oe n i)),
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x 1 False ∧
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x (-1) True) :
    ∀ i, ∀ x ∈ ointeriorEdge (pnRev n v i) (pnRev n v (oe n i)),
      ogerm (ogood (pnRev n v) q) (opar (oe n) (pnRev n v) q)
        (pnRev n v i) (pnRev n v (oe n i)) x 1 True ∧
      ogerm (ogood (pnRev n v) q) (opar (oe n) (pnRev n v) q)
        (pnRev n v i) (pnRev n v (oe n i)) x (-1) False := by
  intro i x hx
  let j := SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.phi n i
  have h1 : pnRev n v i = v (oe n j) :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.pnRev_first n v i
  have h2 : pnRev n v (oe n i) = v j :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.pnRev_next n v i
  rw [h1,h2] at hx ⊢
  have hx' : x ∈ ointeriorEdge (v j) (v (oe n j)) := by
    obtain ⟨s,t,hs,ht,h⟩ := hx
    exact ⟨t,s,ht,hs,by rw [h,add_comm]⟩
  obtain ⟨ha,hb⟩ := hp j x hx'
  constructor
  · refine hb.mono (fun y hy hg hs => (opar_rev v q y).trans (hy ((ogood_rev v q y).mp hg) ?_))
    simpa only [oside,Set.mem_setOf_eq,odet_swap (v j) (v (oe n j)),one_mul,neg_mul] using hs
  · refine ha.mono (fun y hy hg hs => (opar_rev v q y).trans (hy ((ogood_rev v q y).mp hg) ?_))
    simpa only [oside,Set.mem_setOf_eq,odet_swap (v j) (v (oe n j)),one_mul,neg_mul,neg_neg] using hs

theorem omask_rev {n : ℕ} {v : OI n → OV} {q : OV} (hu : ounit v) (he : oedge v)
    (hf : ofar v) (hn : onear v) (hd : ∀ i, odet q (v i) (v (oe n i)) ≠ 0)
    (hp : ∀ i, ∀ x ∈ ointeriorEdge (v i) (v (oe n i)),
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x 1 False ∧
      ogerm (ogood v q) (opar (oe n) v q) (v i) (v (oe n i)) x (-1) True) :
    pnMask n (pnRev n v) (oregion v q) := by
  have hr : oregion (pnRev n v) q = oregion v q := Set.ext (fun z => opar_rev v q (osphere z))
  rw [← hr]
  exact omask (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.unit_rev n v hu)
    (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.dot_rev n v he)
    (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.disj_rev n v hf)
    (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.adj_rev n v hn)
    (SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonReversalSymmetry.det_rev n v q hd) (ogerm_rev hp)

theorem omain {n : ℕ} {v : OI n → OV} {q : OV} (hu : ounit v) (he : oedge v)
    (hf : ofar v) (hn : onear v) (hd : ∀ i, odet q (v i) (v (oe n i)) ≠ 0) :
    pnMask n v (oregion v q) ∨ pnMask n (pnRev n v) (oregion v q) := by
  classical
  obtain ⟨p,hp⟩ := oall_germs hf hn hd
  have h (i : OI n) := ocycle p (overtex_same hu he hf hn hd p hp) i
  by_cases h0 : p 0
  · left
    apply omask hu he hf hn hd
    intro i x hx
    have hi := (h i).mp h0
    obtain ⟨hp1,hp2⟩ := hp i x hx
    exact ⟨hp1.mono (fun z hz hg hs => (hz hg hs).trans (iff_of_true hi trivial)),
      hp2.mono (fun z hz hg hs => (hz hg hs).trans (iff_of_false (not_not_intro hi) id))⟩
  · right
    apply omask_rev hu he hf hn hd
    intro i x hx
    have hi := fun hh => h0 ((h i).mpr hh)
    obtain ⟨hp1,hp2⟩ := hp i x hx
    exact ⟨hp1.mono (fun z hz hg hs => (hz hg hs).trans (iff_of_false hi id)),
      hp2.mono (fun z hz hg hs => (hz hg hs).trans (iff_of_true hi trivial))⟩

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
    pnMask n v Ω ∨ pnMask n (pnRev n v) Ω := by
  intro n v q nx cone hu he hf hn hd crosses Ω P
  exact omain (n := n) (v := v) (q := q) hu he hf hn hd


end SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonOrientationDensity
