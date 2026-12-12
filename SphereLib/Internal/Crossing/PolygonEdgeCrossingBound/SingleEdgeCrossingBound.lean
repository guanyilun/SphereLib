import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs
import SphereLib.Internal.Crossing.ConvexPolygonCrossingBound.ConvexPolygonCrossingEstimate
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
import SphereLib.Internal.Crossing.PolarCrossingIntegral
import SphereLib.Internal.Crossing.CapStripIntegralBound
import SphereLib.Internal.Crossing.RotationInvariantCrossingBound
import SphereLib.Internal.Crossing.SubshellMomentMassBound
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
open Matrix
open SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs

/-! leaf PGCROSS2_pg_edge of blueprint PGCROSS2 -/

namespace SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.SingleEdgeCrossingBound

-- ===========================================================================
-- PGCROSS2_pg_edge:  pgEvent (pgHit v w) g
--     <= 8 * Real.arccos (v ⬝ᵥ w) * ∫ u in (0:ℝ)..Real.pi, g u * u * Real.sin u
--
-- Blocks A--G copy the private lemmas of
--   work/POLYCROSS_whole-stage3/POLYCROSS_whole/proof.lean
-- (staged as SphereLib.Internal.Crossing.ConvexPolygonCrossingBound.ConvexPolygonCrossingEstimate) under the same
-- names, with these modifications:
--   * pcExit is the *closed* directed exit (pcDet a b w.2 <= 0 instead of < 0),
--     so that the undirected event pgHit v w is exactly the union of the two
--     directed exits pcExit v w and pcExit w v (no measure-zero exception);
--   * pc_exit_meas, pc_exit_sides, pc_slice adapt to the closed exit
--     (pc_slice gains the hypothesis Real.cos t <> 0, which fails only at the
--     single point t = Real.pi / 2 of the t-integration);
--   * pc_compareI, pc_compare_outer, pc_fraction pass to an a.e. statement in t.
-- Block H is the PGCROSS2 glue.
-- ===========================================================================

abbrev PCVec := Fin 3 → ℝ

def pcDet (a b x : PCVec) : ℝ := Matrix.det ![a,b,x]

theorem pc_det_exp (a b x : PCVec) :
    pcDet a b x = a 0 * (b 1 * x 2 - b 2 * x 1) - a 1 * (b 0 * x 2 - b 2 * x 0)
      + a 2 * (b 0 * x 1 - b 1 * x 0) := by
  change Matrix.det (Matrix.of ![a,b,x]) = _
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

theorem pc_det_comb (a b x y : PCVec) (s t : ℝ) :
    pcDet a b (s • x + t • y) = s * pcDet a b x + t * pcDet a b y := by
  simp only [pc_det_exp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pc_det_cramer (a b c q : PCVec) :
    pcDet a b c • q = pcDet b c q • a + pcDet c a q • b + pcDet a b q • c := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl <;> simp only [pc_det_exp, Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;> ring

theorem pc_edge_cone (p a b c q : PCVec)
    (hp : 0 < pcDet p a b) (hc : 0 < pcDet a b c)
    (hq0 : pcDet a b q = 0)
    (hql : 0 ≤ pcDet p a q) (hqr : 0 ≤ pcDet b c q) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ q = s • a + t • b := by
  let s := pcDet b c q / pcDet a b c
  let t := pcDet c a q / pcDet a b c
  have h : q = s • a + t • b := by
    have h' := pc_det_cramer a b c q
    rw [hq0, zero_smul, add_zero] at h'
    funext k
    have hk := congrFun h' k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
    dsimp [s, t]
    field_simp [hc.ne']
    linarith
  have he : pcDet p a q = t * pcDet p a b := by
    rw [h, pc_det_comb]
    have ha : pcDet p a a = 0 := by rw [pc_det_exp]; ring
    rw [ha, mul_zero, zero_add]
  refine ⟨s, t, div_nonneg hqr hc.le, ?_, h⟩
  exact nonneg_of_mul_nonneg_left (he ▸ hql) hp

abbrev PCV := Fin 3 → ℝ

noncomputable def pcQ (a b x y : PCV) : PCV :=
  (-pcDet a b y) • x + pcDet a b x • y

theorem pc_det_cont (a b : PCV) : Continuous (pcDet a b) := by
  have h : pcDet a b = fun x => a 0 * (b 1 * x 2 - b 2 * x 1) - a 1 * (b 0 * x 2 - b 2 * x 0)
      + a 2 * (b 0 * x 1 - b 1 * x 0) := funext (pc_det_exp a b)
  rw [h]
  fun_prop

theorem pc_cone_mem (a b p : PCV) (h : 0 < pcDet p a b) :
    IsClosed {q : PCV | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ q = s • a + t • b} := by
  let D := pcDet a b p
  have hd : 0 < D := by
    change 0 < pcDet a b p
    have he : pcDet p a b = pcDet a b p := by rw [pc_det_exp, pc_det_exp]; ring
    rwa [← he]
  have he : {q : PCV | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ q = s • a + t • b} =
      {q | pcDet a b q = 0} ∩ {q | 0 ≤ pcDet b p q} ∩ {q | 0 ≤ pcDet p a q} := by
    ext q
    change (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ q = s • a + t • b) ↔
      (pcDet a b q = 0 ∧ 0 ≤ pcDet b p q) ∧ 0 ≤ pcDet p a q
    have ha : pcDet b p a = D := by dsimp [D]; rw [pc_det_exp, pc_det_exp]; ring
    have hb : pcDet p a b = D := by dsimp [D]; rw [pc_det_exp, pc_det_exp]; ring
    constructor
    · rintro ⟨s,t,hs,ht,rfl⟩
      simp only [pc_det_comb]
      have hz₁ : pcDet a b a = 0 := by rw [pc_det_exp]; ring
      have hz₂ : pcDet a b b = 0 := by rw [pc_det_exp]; ring
      have hz₃ : pcDet b p b = 0 := by rw [pc_det_exp]; ring
      have hz₄ : pcDet p a a = 0 := by rw [pc_det_exp]; ring
      simpa [hz₁,hz₂,hz₃,hz₄,ha,hb] using
        And.intro (And.intro (rfl : (0:ℝ) = 0) (mul_nonneg hs hd.le)) (mul_nonneg ht hd.le)
    · rintro ⟨⟨hz,ha'⟩,hb'⟩
      exact pc_edge_cone p a b p q h hd hz hb' ha'
  rw [he]
  exact ((isClosed_eq (pc_det_cont a b) continuous_const).inter
    (isClosed_le continuous_const (pc_det_cont b p))).inter
    (isClosed_le continuous_const (pc_det_cont p a))

def pcExit (a b : PCV) : Set (PCV × PCV) :=
  {w | 0 ≤ pcDet a b w.1 ∧ pcDet a b w.2 ≤ 0 ∧
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ pcQ a b w.1 w.2 = s • a + t • b}

theorem pc_exit_meas (a b p : PCV) (h : 0 < pcDet p a b) : MeasurableSet (pcExit a b) := by
  have hx := (pc_det_cont a b).comp (continuous_fst : Continuous (Prod.fst : PCV × PCV → PCV))
  have hy := (pc_det_cont a b).comp (continuous_snd : Continuous (Prod.snd : PCV × PCV → PCV))
  have hq : Continuous (fun w : PCV × PCV => pcQ a b w.1 w.2) :=
    (hy.neg.smul continuous_fst).add (hx.smul continuous_snd)
  exact (measurableSet_le measurable_const hx.measurable).inter
    ((measurableSet_le hy.measurable measurable_const).inter
      (hq.measurable (pc_cone_mem a b p h).measurableSet))

abbrev PCPair := (ℝ × ℝ) × (ℝ × ℝ)
noncomputable abbrev pcBox : MeasureTheory.Measure PCPair :=
  SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM.prod
    SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM

noncomputable def pcWeight (g : ℝ → ℝ) (w : PCPair) : ℝ :=
  g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1

noncomputable def pcTest (E : Set (PCV × PCV)) (g : ℝ → ℝ) (w : PCPair) : ℝ :=
  E.indicator (fun _ => (1 : ℝ))
    (SphereLib.Slepian.toSphere w.1.1 w.1.2, SphereLib.Slepian.toSphere w.2.1 w.2.2) * pcWeight g w

theorem pc_test_meas (E : Set (PCV × PCV)) (hE : MeasurableSet E)
    (g : ℝ → ℝ) (hg : Measurable g) : Measurable (pcTest E g) := by
  have hs := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere.measurable
  have hD := SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  exact ((measurable_const.indicator hE).comp ((hs.comp measurable_fst).prodMk (hs.comp measurable_snd))).mul
    (((hg.comp hD).mul (Real.continuous_sin.measurable.comp (measurable_fst.comp measurable_fst))).mul
      (Real.continuous_sin.measurable.comp (measurable_fst.comp measurable_snd)))

theorem pc_test_bdd (E : Set (PCV × PCV)) (g : ℝ → ℝ) {M : ℝ}
    (hM : ∀ u, |g u| ≤ M) (w : PCPair) : |pcTest E g w| ≤ M := by
  classical
  unfold pcTest pcWeight
  by_cases hw : (SphereLib.Slepian.toSphere w.1.1 w.1.2,
    SphereLib.Slepian.toSphere w.2.1 w.2.2) ∈ E
  · simp only [Set.indicator_of_mem hw, one_mul, abs_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_sin_le_one _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hM _))
  · simp [Set.indicator_of_notMem hw, (abs_nonneg (g 0)).trans (hM 0)]

theorem pc_test_integrable (E : Set (PCV × PCV)) (hE : MeasurableSet E)
    (g : ℝ → ℝ) (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) :
    MeasureTheory.Integrable (pcTest E g) pcBox := by
  exact SphereLib.Internal.Crossing.ComplementCrossingBound.comp_box4
    (fun θ φ θ' φ' => pcTest E g ((θ,φ),(θ',φ'))) (pc_test_meas E hE g hg) M
    (fun θ φ θ' φ' => pc_test_bdd E g hM ((θ,φ),(θ',φ')))

theorem pc_int_bridge (E : Set (PCV × PCV)) (hE : MeasurableSet E)
    (g : ℝ → ℝ) (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2*Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2*Real.pi), pcTest E g ((θ,φ),(θ',φ'))) =
    ∫ w, pcTest E g w ∂pcBox := by
  rw [SphereLib.Internal.Crossing.ComplementCrossingBound.comp_iter4
    (fun θ φ θ' φ' => pcTest E g ((θ,φ),(θ',φ'))) (pc_test_meas E hE g hg) M
    (fun θ φ θ' φ' => pc_test_bdd E g hM ((θ,φ),(θ',φ')))]
  have hSF : MeasureTheory.SFinite SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM := by
    unfold SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM
    infer_instance
  exact MeasureTheory.integral_integral (pc_test_integrable E hE g hg hM)


def pcA : PCV := ![1,0,0]
noncomputable def pcB (l : ℝ) : PCV := ![Real.cos l,Real.sin l,0]

theorem pc_frame (a b p : PCV) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hd : 0 < pcDet p a b) :
    let l := Real.arccos (a ⬝ᵥ b)
    0 < l ∧ l < Real.pi ∧ ∃ U : Matrix (Fin 3) (Fin 3) ℝ,
      U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ U *ᵥ pcA = a ∧ U *ᵥ pcB l = b := by
  let c := a ⬝ᵥ b
  let l := Real.arccos c
  let k := a ⨯₃ b
  have hk : k ≠ 0 := by
    intro h
    have hz : p ⬝ᵥ k = 0 := by simp [h]
    exact hd.ne' ((triple_product_eq_det p a b).symm.trans hz)
  have hkk : k ⬝ᵥ k = 1-c^2 := by
    dsimp [k,c]
    rw [cross_dot_cross,ha,hb,dotProduct_comm b a]
    ring
  have hpos : 0 < 1-c^2 := by
    have hnon : 0 ≤ k ⬝ᵥ k := Finset.sum_nonneg (fun j _ => mul_self_nonneg (k j))
    exact hkk ▸ lt_of_le_of_ne hnon (Ne.symm (fun h => hk (dotProduct_self_eq_zero.mp h)))
  have hlc : -1 < c ∧ c < 1 := by
    constructor <;> nlinarith [sq_nonneg (c+1),sq_nonneg (c-1)]
  have hc : Real.cos l = c := Real.cos_arccos hlc.1.le hlc.2.le
  have hl : 0 < l := Real.arccos_pos.mpr hlc.2
  have hlt : l < Real.pi := Real.arccos_lt_pi.mpr hlc.1
  have hs : 0 < Real.sin l := Real.sin_pos_of_pos_of_lt_pi hl hlt
  have hss : Real.sin l ^ 2 = 1-c^2 := by nlinarith [Real.sin_sq_add_cos_sq l]
  let e : PCV := (Real.sin l)⁻¹ • (b - c • a)
  let m : PCV := (Real.sin l)⁻¹ • k
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![a,e,m]
  have hae : a ⬝ᵥ e = 0 := by
    simp [e, dotProduct_smul, dotProduct_sub, ha, c]
  have ham : a ⬝ᵥ m = 0 := by simp [m,k,dotProduct_smul,dot_self_cross]
  have hbm : b ⬝ᵥ m = 0 := by simp [m,k,dotProduct_smul,dot_cross_self]
  have hem : e ⬝ᵥ m = 0 := by simp [e,smul_dotProduct,sub_dotProduct,hbm,ham]
  have hee : e ⬝ᵥ e = 1 := by
    simp only [e,smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,
      smul_eq_mul,ha,hb,dotProduct_comm b a, ← show a ⬝ᵥ b = c from rfl]
    field_simp [hs.ne']
    nlinarith
  have hmm : m ⬝ᵥ m = 1 := by
    simp only [m,smul_dotProduct,dotProduct_smul,smul_eq_mul,hkk,← hss]
    field_simp [hs.ne']
  have hor : R * R.transpose = 1 := by
    ext i j
    change R i ⬝ᵥ R j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.one_apply,
        ha, hae, ham, hee, hem, hmm, dotProduct_comm e a, dotProduct_comm m a, dotProduct_comm m e]
  have hdR : R.det = 1 := by
    change pcDet a e m = 1
    have heq : pcDet a e m = (Real.sin l)⁻¹ * ((Real.sin l)⁻¹ * pcDet a b k) := by
      rw [pc_det_exp,pc_det_exp]
      simp [e,m,Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    unfold pcDet
    rw [← triple_product_eq_det a b k, triple_product_permutation a b k,
      triple_product_permutation b k a]
    change (Real.sin l)⁻¹ * ((Real.sin l)⁻¹ * (k ⬝ᵥ k)) = 1
    rw [hkk, ← hss]
    field_simp [hs.ne']
  refine ⟨hl,hlt,R.transpose, Matrix.mem_specialOrthogonalGroup_iff.mpr ?_,?_ ,?_⟩
  · exact ⟨by rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_transpose]; exact hor, by simpa using hdR⟩
  · ext i
    change dotProduct (fun j => R j i) pcA = a i
    simp [pcA, dotProduct, Fin.sum_univ_three, R]
  · ext i
    change (R.transpose *ᵥ pcB l) i = b i
    have he : (R.transpose *ᵥ pcB l) i = a i * Real.cos l + e i * Real.sin l := by
      change dotProduct (fun j => R j i) (pcB l) = _
      simp [pcB, dotProduct, Fin.sum_univ_three, R]
    rw [he,hc]
    simp only [e, Pi.smul_apply, Pi.sub_apply,smul_eq_mul]
    field_simp [hs.ne']
    ring

noncomputable def pcCapF (t d : ℝ) : ℝ :=
  2 * Real.pi - 2 * Real.arccos ((Real.cos (Real.pi/2) - Real.cos t * Real.cos d) /
    (Real.sin t * Real.sin d))

theorem pc_hemi :
    SphereLib.Slepian.crossingBound {p : ℝ × ℝ | 0 ≤ Real.cos p.1} (2 * Real.pi) := by
  intro f hf hf0 hfB
  have hhalf : 0 < Real.pi / 2 := by positivity
  have hhalf' : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  let F : ℝ → ℝ := fun d => 2 * Real.pi * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t * pcCapF t d
  have h := SphereLib.Internal.Crossing.PolarCrossingIntegral.main (Real.pi/2) f hhalf hhalf' hf hf0 hfB
  change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
    ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1} : Set (ℝ × ℝ)).indicator (fun _ => (1 : ℝ)) (θ,φ) *
    (1 - ({p : ℝ × ℝ | Real.cos (Real.pi / 2) ≤ Real.cos p.1} : Set (ℝ × ℝ)).indicator (fun _ => (1 : ℝ)) (θ',φ')) *
    f (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') =
      ∫ d in (0 : ℝ)..Real.pi, f d * F d * Real.sin d at h
  rw [Real.cos_pi_div_two] at h
  rw [h, ← intervalIntegral.integral_const_mul]
  have hm : Measurable F := by
    have hc : Measurable (fun w : ℝ × ℝ => Real.sin w.2 * pcCapF w.2 w.1) := by
      unfold pcCapF
      fun_prop
    have hh : (fun d => ∫ t in (0 : ℝ)..(Real.pi/2), Real.sin t * pcCapF t d) =
        fun d => ∫ t in Set.Ioc (0:ℝ) (Real.pi/2), Real.sin t * pcCapF t d :=
      funext (fun _ => intervalIntegral.integral_of_le hhalf.le)
    change Measurable ((fun _ : ℝ => 2 * Real.pi) * (fun d => ∫ t in (0:ℝ)..(Real.pi/2), Real.sin t * pcCapF t d))
    rw [hh]
    exact measurable_const.mul (SphereLib.Slepian.Internal.TotalVariance.Radialize.ParamMeasurable.setIntegral_stronglyMeasurable
      (fun d t => Real.sin t * pcCapF t d) hc.stronglyMeasurable (Set.Ioc 0 (Real.pi/2))).measurable
  have hFb (d : ℝ) : ‖F d‖ ≤ 2 * Real.pi * ((2 * Real.pi) * (Real.pi / 2)) := by
    have hb : ∀ t ∈ Set.uIoc 0 (Real.pi / 2), ‖Real.sin t * pcCapF t d‖ ≤ 2 * Real.pi := by
      intro t _
      have h1 := Real.arccos_nonneg ((Real.cos (Real.pi/2) - Real.cos t * Real.cos d) /
        (Real.sin t * Real.sin d))
      have h2 := Real.arccos_le_pi ((Real.cos (Real.pi/2) - Real.cos t * Real.cos d) /
        (Real.sin t * Real.sin d))
      simp only [Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (show 0 ≤ pcCapF t d by unfold pcCapF; linarith)]
      exact (mul_le_of_le_one_left (show 0 ≤ pcCapF t d by unfold pcCapF; linarith)
        (Real.abs_sin_le_one t)).trans (by unfold pcCapF; linarith)
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [abs_of_nonneg hhalf.le] using (show ‖∫ t in (0:ℝ)..(Real.pi/2), Real.sin t * pcCapF t d‖ ≤ _ from
      intervalIntegral.norm_integral_le_of_norm_le_const hb)
  obtain ⟨B,hB⟩ := hfB
  have hB0 := (hf0 0).trans (hB 0)
  have hi (K : ℝ → ℝ) (hK : Measurable K) (C : ℝ) (hb : ∀ d ∈ Set.uIoc 0 Real.pi, ‖K d‖ ≤ C) :
      IntervalIntegrable K MeasureTheory.volume 0 Real.pi := by
    apply IntervalIntegrable.mono_fun (f := fun _ => C) (g := K) intervalIntegrable_const hK.aestronglyMeasurable
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with d hd
    exact (hb d hd).trans (le_abs_self C)
  have hfi : IntervalIntegrable (fun d => f d * F d * Real.sin d) MeasureTheory.volume 0 Real.pi := by
    refine hi _ ((hf.mul hm).mul Real.continuous_sin.measurable) (B * (2 * Real.pi * (2 * Real.pi * (Real.pi / 2)))) (fun d _ => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hf0 d)]
    exact (mul_le_of_le_one_right (mul_nonneg (hf0 d) (norm_nonneg _)) (Real.abs_sin_le_one d)).trans
      (mul_le_mul (hB d) (hFb d) (norm_nonneg _) hB0)
  have hgi : IntervalIntegrable (fun d => (4 * (2 * Real.pi)) * (f d * d * Real.sin d))
      MeasureTheory.volume 0 Real.pi := by
    refine hi _ (by fun_prop) (4 * (2 * Real.pi) * (B * Real.pi)) (fun d hd => ?_)
    rw [Set.uIoc_of_le Real.pi_pos.le] at hd
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (4:ℝ) * (2 * Real.pi))]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hf0 d), Real.norm_of_nonneg hd.1.le]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (mul_nonneg (hf0 d) hd.1.le) (Real.abs_sin_le_one d)).trans
        (mul_le_mul (hB d) hd.2 hd.1.le hB0)) (by positivity)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le]
  apply MeasureTheory.integral_mono_ae hfi.1 hgi.1
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with d (hd : d ∈ Set.Ioo 0 Real.pi)
  have hd' : F d ≤ 4 * (2 * Real.pi) * d := by
    simpa [F,pcCapF,Real.sin_pi_div_two] using
      SphereLib.Internal.Crossing.CapStripIntegralBound.main (Real.pi/2) d hhalf hhalf' hd.1 hd.2
  calc
    f d * F d * Real.sin d ≤ f d * (4 * (2 * Real.pi) * d) * Real.sin d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (hf0 d))
        (Real.sin_nonneg_of_nonneg_of_le_pi hd.1.le hd.2.le)
    _ = _ := by ring
theorem pc_det_rot (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U.det = 1) (a b x : PCV) :
    pcDet (U *ᵥ a) (U *ᵥ b) (U *ᵥ x) = pcDet a b x := by
  have h : (![U *ᵥ a, U *ᵥ b, U *ᵥ x] : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.of ![a,b,x] * U.transpose := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  change Matrix.det (Matrix.of ![U *ᵥ a, U *ᵥ b, U *ᵥ x]) = Matrix.det (Matrix.of ![a,b,x])
  rw [show Matrix.of ![U *ᵥ a, U *ᵥ b, U *ᵥ x] = _ from h, Matrix.det_mul, Matrix.det_transpose, hU, mul_one]

theorem pc_exit_rot (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a b x y : PCV) :
    (U *ᵥ x,U *ᵥ y) ∈ pcExit (U *ᵥ a) (U *ᵥ b) ↔ (x,y) ∈ pcExit a b := by
  obtain ⟨ho,hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hU
  have hu : U.transpose * U = 1 := by
    rw [Matrix.mem_orthogonalGroup_iff'] at ho
    exact ho
  have hinj : Function.Injective (fun x : PCV => U *ᵥ x) := by
    intro z w h
    have h' := congrArg (fun t : PCV => U.transpose *ᵥ t) h
    simpa [Matrix.mulVec_mulVec, hu] using h'
  have hh (s t : ℝ) (z w : PCV) : U *ᵥ (s • z + t • w) = s • (U *ᵥ z) + t • (U *ᵥ w) := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  change (0 ≤ pcDet (U *ᵥ a) (U *ᵥ b) (U *ᵥ x) ∧
    pcDet (U *ᵥ a) (U *ᵥ b) (U *ᵥ y) ≤ 0 ∧ _) ↔ _
  unfold pcExit pcQ
  simp only [Set.mem_setOf_eq, pc_det_rot U hd, ← hh, hinj.eq_iff]

def pcH : Set PCV := {x | 0 ≤ x 2}

theorem pc_cross_hemi (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u)
    (hgB : ∃ B, ∀ u, g u ≤ B) :
    (∫ w, pcTest (pcH ×ˢ pcHᶜ) g w ∂pcBox) ≤
      4 * (2 * Real.pi) * ∫ u in (0:ℝ)..Real.pi, g u * u * Real.sin u := by
  obtain ⟨B,hB⟩ := hgB
  have hH : MeasurableSet pcH := measurableSet_le measurable_const (measurable_pi_apply 2)
  rw [← pc_int_bridge _ (hH.prod hH.compl) g hg (fun u => by rw [abs_of_nonneg (hg0 u)]; exact hB u)]
  have h := pc_hemi g hg hg0 ⟨B,hB⟩
  convert h using 1
  apply intervalIntegral.integral_congr
  intro θ _
  apply intervalIntegral.integral_congr
  intro φ _
  apply intervalIntegral.integral_congr
  intro θ' _
  apply intervalIntegral.integral_congr
  intro φ' _
  by_cases hx : 0 ≤ Real.cos θ <;> by_cases hy : 0 ≤ Real.cos θ' <;>
    simp [pcTest,pcWeight,pcH,Set.indicator_apply,SphereLib.Slepian.toSphere,hx,hy, mul_assoc]

theorem pc_edge_rot_integral (a b p : PCV) (l : ℝ)
    (hpos : 0 < l) (hlt : l < Real.pi) (h : 0 < pcDet p a b)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ha : U *ᵥ pcA = a) (hb : U *ᵥ pcB l = b) (g : ℝ → ℝ) (hg : Measurable g)
    {B : ℝ} (hB : ∀ u, |g u| ≤ B) :
    (∫ w, pcTest (pcExit a b) g w ∂pcBox) = ∫ w, pcTest (pcExit pcA (pcB l)) g w ∂pcBox := by
  let K := fun x y : PCV => (pcExit a b).indicator (fun _ => (1:ℝ)) (x,y) * g (Real.arccos (x ⬝ᵥ y))
  have hm := pc_exit_meas a b p h
  have hr : MeasurableSet (pcExit pcA (pcB l)) := by
    apply pc_exit_meas _ _ (![0,0,1])
    simpa [pc_det_exp,pcA,pcB] using Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hKm : Measurable (Function.uncurry K) := by
    change Measurable (fun w : PCV × PCV => (pcExit a b).indicator (fun _ => (1:ℝ)) w *
      g (Real.arccos (w.1 ⬝ᵥ w.2)))
    exact (measurable_const.indicator hm).mul (hg.comp (Real.continuous_arccos.measurable.comp (by unfold dotProduct; fun_prop)))
  have hKb : ∃ C, ∀ x y, |K x y| ≤ C := by
    refine ⟨B, fun x y => ?_⟩
    by_cases hxy : (x,y) ∈ pcExit a b
    · simpa [K,Set.indicator_of_mem hxy] using hB (Real.arccos (x ⬝ᵥ y))
    · simp [K,Set.indicator_of_notMem hxy, (abs_nonneg (g 0)).trans (hB 0)]
  have hUt := SphereLib.Internal.Crossing.RotationInvariantCrossingBound.so3_transpose U hU
  have hin := SphereLib.Internal.Crossing.RotationInvariantCrossingBound.int4_rot U.transpose hUt K hKm hKb
  rw [Matrix.transpose_transpose] at hin
  have hpt (θ φ t ψ : ℝ) :
      K (U *ᵥ SphereLib.Slepian.toSphere θ φ) (U *ᵥ SphereLib.Slepian.toSphere t ψ) * Real.sin θ * Real.sin t =
        pcTest (pcExit pcA (pcB l)) g ((θ,φ),(t,ψ)) := by
    let x := SphereLib.Slepian.toSphere θ φ
    let y := SphereLib.Slepian.toSphere t ψ
    have hr' := pc_exit_rot U hU pcA (pcB l) x y
    rw [ha,hb] at hr'
    have hd := SphereLib.Internal.Crossing.RotationInvariantCrossingBound.so3_dot U.transpose hUt x y
    rw [Matrix.transpose_transpose] at hd
    have hsd := SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot θ φ t ψ
    change SphereLib.Slepian.sphereDist θ φ t ψ = Real.arccos (x ⬝ᵥ y) at hsd
    change K (U *ᵥ x) (U *ᵥ y) * _ * _ = _
    unfold K pcTest pcWeight
    simp only [hsd,hd]
    change _ = (pcExit pcA (pcB l)).indicator (fun _ => (1:ℝ)) (x,y) * _
    by_cases hh : (x,y) ∈ pcExit pcA (pcB l) <;> simp [Set.indicator_apply,hh,hr',mul_assoc]
  have hpt' (θ φ t ψ : ℝ) :
      K (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere t ψ) * Real.sin θ * Real.sin t =
        pcTest (pcExit a b) g ((θ,φ),(t,ψ)) := by
    simp only [K,pcTest,pcWeight,SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot,mul_assoc]
  simp_rw [hpt,hpt'] at hin
  rw [← pc_int_bridge _ hm g hg hB, ← pc_int_bridge _ hr g hg hB]
  exact hin.symm

theorem pc_ref_det (l : ℝ) (x : PCV) :
    pcDet pcA (pcB l) x = Real.sin l * x 2 := by
  simp [pc_det_exp, pcA, pcB]

theorem pc_ref_height (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 2 = Real.cos θ :=
  SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_two θ φ

theorem pc_cone_cos (l s t ρ u : ℝ) (hl : 0 < l) (hlt : l < Real.pi)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hρ : 0 < ρ)
    (h₀ : ρ * Real.cos u = s + t * Real.cos l)
    (h₁ : ρ * Real.sin u = t * Real.sin l) :
    Real.cos (l/2) ≤ Real.cos (u - l/2) := by
  have hlc := Real.cos_le_one l
  have hst := mul_nonneg hs ht
  have hprod := mul_nonneg (mul_nonneg hs ht) (sub_nonneg.mpr hlc)
  have hsq (a b r c d : ℝ) (hab : a^2+b^2=1) (hc : r*a=c) (hd : r*b=d) :
      r^2 = c^2+d^2 := by
    calc
      r^2 = r^2 * (a^2+b^2) := by rw [hab,mul_one]
      _ = (r*a)^2+(r*b)^2 := by ring
      _ = _ := by rw [hc,hd]
  have hr := hsq _ _ _ _ _ (Real.cos_sq_add_sin_sq u) h₀ h₁
  have hrr : ρ^2 ≤ (s+t)^2 := by
    rw [hr]
    nlinarith [congrArg (fun q : ℝ => t^2*q) (Real.cos_sq_add_sin_sq l)]
  have hrle : ρ ≤ s+t := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (add_nonneg hs ht) hrr
  have hmid : 0 ≤ Real.cos (l/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hdot : ρ * Real.cos (u - l/2) = (s+t) * Real.cos (l/2) := by
    rw [Real.cos_sub]
    calc
      _ = (ρ * Real.cos u) * Real.cos (l/2) + (ρ * Real.sin u) * Real.sin (l/2) := by ring
      _ = s * Real.cos (l/2) + t * (Real.cos l * Real.cos (l/2) + Real.sin l * Real.sin (l/2)) := by rw [h₀,h₁]; ring
      _ = _ := by rw [← Real.cos_sub, show l-l/2 = l/2 by ring]; ring
  exact (mul_le_mul_iff_right₀ hρ).mp (by rw [hdot]; exact mul_le_mul_of_nonneg_right hrle hmid)

theorem pc_ref_phase (l θ t ψ : ℝ) (hl : 0 < l) (hlt : l < Real.pi)
    (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) (hψ : Real.sin ψ ≠ 0)
    (hy : Real.cos t < 0) :
    ∃ α : ℝ, ∀ φ : ℝ,
      (SphereLib.Slepian.toSphere θ φ, SphereLib.Slepian.toSphere t (φ+ψ)) ∈ pcExit pcA (pcB l) →
      Real.cos (l/2) ≤ Real.cos (φ + α - l/2) := by
  let A := -(Real.sin l * Real.cos t) * Real.sin θ
  let B := (Real.sin l * Real.cos θ) * Real.sin t
  let z : ℂ := ⟨A + B * Real.cos ψ, B * Real.sin ψ⟩
  have hsl := Real.sin_pos_of_pos_of_lt_pi hl hlt
  have hst := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hz : z ≠ 0 := by
    intro hz
    have hi : B * Real.sin ψ = 0 := congrArg Complex.im hz
    have hB := (mul_eq_zero.mp hi).resolve_right hψ
    have hθ : Real.cos θ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hB).resolve_right hst.ne')).resolve_left hsl.ne'
    have hr : A = 0 := by simpa [z,hB] using congrArg Complex.re hz
    have hh := Real.sin_sq_add_cos_sq θ
    rw [hθ] at hh
    have hsin : Real.sin θ ≠ 0 := by intro he; rw [he] at hh; norm_num at hh
    exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hsl.ne' hy.ne)) hsin) hr
  have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : ‖z‖ * Real.cos z.arg = A + B * Real.cos ψ := by
    rw [Complex.cos_arg hz]; field_simp [hρ.ne']; rfl
  have hs : ‖z‖ * Real.sin z.arg = B * Real.sin ψ := by
    rw [Complex.sin_arg]; field_simp [hρ.ne']; rfl
  refine ⟨z.arg, fun φ he => ?_⟩
  obtain ⟨_,_,s,u,hsu,hu,hq⟩ := he
  apply pc_cone_cos l s u ‖z‖ (φ+z.arg) hl hlt hsu hu hρ
  · have h := congrFun hq 0
    simp only [pcQ, Prod.fst, Prod.snd, pc_ref_det, pc_ref_height] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_zero, pcA, pcB, Matrix.cons_val_zero, mul_one] at h
    rw [Real.cos_add] at h ⊢
    calc
      _ = Real.cos φ * (‖z‖ * Real.cos z.arg) - Real.sin φ * (‖z‖ * Real.sin z.arg) := by ring
      _ = _ := by rw [hc,hs]; dsimp [A,B]; linear_combination h
  · have h := congrFun hq 1
    simp only [pcQ, Prod.fst, Prod.snd, pc_ref_det, pc_ref_height] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_one, pcA, pcB, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, zero_add] at h
    rw [Real.sin_add] at h ⊢
    calc
      _ = Real.sin φ * (‖z‖ * Real.cos z.arg) + Real.cos φ * (‖z‖ * Real.sin z.arg) := by ring
      _ = _ := by rw [hc,hs]; dsimp [A,B]; linear_combination h

noncomputable abbrev pcT : ℝ := 2 * Real.pi

theorem pc_period_int (f : ℝ → ℝ) (hf : Function.Periodic f pcT) (s : ℝ) :
    (∫ x in (0 : ℝ)..pcT, f (s+x)) = ∫ x in (0 : ℝ)..pcT, f x := by
  rw [intervalIntegral.integral_comp_add_left]
  simpa only [zero_add, add_zero, add_comm pcT s] using hf.intervalIntegral_add_eq s 0

theorem pc_period_test (E : Set (PCV × PCV)) (g : ℝ → ℝ) (θ φ t : ℝ) :
    Function.Periodic (fun ψ => pcTest E g ((θ,φ),(t,ψ))) pcT := by
  intro ψ
  have ht : SphereLib.Slepian.toSphere t (ψ + pcT) = SphereLib.Slepian.toSphere t ψ := by
    simp [SphereLib.Slepian.toSphere, pcT, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simp only [pcTest, pcWeight, Prod.fst, Prod.snd, ht,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot]

theorem pc_abs_int_bound (f : ℝ → ℝ) (B a b : ℝ) (h : ∀ x, |f x| ≤ B) :
    |∫ x in a..b, f x| ≤ B * |b-a| := by
  simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b) (C := B) (fun x _ => by simpa only [Real.norm_eq_abs] using h x))

theorem pc_reorder (E : Set (PCV × PCV)) (he : MeasurableSet E)
    (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ x, |g x| ≤ B) :
    (∫ w, pcTest E g w ∂pcBox) =
    ∫ θ in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi,
      ∫ ψ in (0 : ℝ)..pcT, ∫ φ in (0 : ℝ)..pcT, pcTest E g ((θ,φ),(t,φ+ψ)) := by
  have hp : 0 ≤ pcT := by unfold pcT; positivity
  let F := pcTest E g
  have hF := pc_test_meas E he g hg
  have hFb := pc_test_bdd E g hB
  rw [← pc_int_bridge E he g hg hB]
  apply intervalIntegral.integral_congr
  intro θ _
  let J : ℝ → ℝ → ℝ := fun φ t => ∫ ψ in (0 : ℝ)..pcT, F ((θ,φ),(t,ψ))
  have hm : Measurable (Function.uncurry J) := by
    have h₁ : Measurable (Function.uncurry (fun (p : ℝ × ℝ) (ψ : ℝ) => F ((θ,p.1),(p.2,ψ)))) := by
      exact hF.comp (by fun_prop)
    exact SphereLib.Slepian.Internal.TotalVariance.Radialize.ParamMeasurable.main
      (ℝ × ℝ) _ _ _ h₁
  have hJ : ∀ φ ∈ Set.Icc 0 pcT, ∀ t ∈ Set.Icc 0 Real.pi, |J φ t| ≤ B * pcT := by
    intro φ _ t _
    simpa only [J, sub_zero, abs_of_nonneg hp] using
      pc_abs_int_bound (fun ψ => F ((θ,φ),(t,ψ))) B 0 pcT (fun ψ => hFb _)
  change (∫ φ in (0 : ℝ)..pcT, ∫ t in (0 : ℝ)..Real.pi, J φ t) = _
  rw [SphereLib.Slepian.Internal.TotalVariance.Radialize.BoxSwap.main J
    0 pcT 0 Real.pi (B * pcT) hp Real.pi_pos.le hm hJ]
  apply intervalIntegral.integral_congr
  intro t _
  calc
    (∫ φ in (0 : ℝ)..pcT, J φ t) =
        ∫ φ in (0 : ℝ)..pcT, ∫ ψ in (0 : ℝ)..pcT, F ((θ,φ),(t,φ+ψ)) := by
      apply intervalIntegral.integral_congr
      intro φ _
      exact (pc_period_int _ (pc_period_test E g θ φ t) φ).symm
    _ = _ := by
      apply SphereLib.Slepian.Internal.TotalVariance.Radialize.BoxSwap.main _ _ _ _ _ B hp hp
      · exact hF.comp (by fun_prop)
      · exact fun φ _ ψ _ => hFb _

theorem pc_int_bdd (f : ℝ → ℝ) (hf : Measurable f) (B a b : ℝ)
    (hb : ∀ x, |f x| ≤ B) : IntervalIntegrable f MeasureTheory.volume a b := by
  refine IntervalIntegrable.mono_fun (f := fun _ => B) (g := f)
    intervalIntegrable_const hf.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro x
  change ‖f x‖ ≤ ‖B‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hb x).trans (le_abs_self B)

theorem pc_mono (a b : ℝ) (hab : a ≤ b) (f h : ℝ → ℝ)
    (hf : Measurable f) (hh : Measurable h) (B C : ℝ)
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |h x| ≤ C)
    (hle : f ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] h) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, h x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  apply MeasureTheory.integral_mono_ae (pc_int_bdd f hf B a b hB).1 (pc_int_bdd h hh C a b hC).1
  rwa [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))]

theorem pc_sector_int (l α : ℝ) (hl : 0 < l) (hlt : l < Real.pi) :
    (∫ φ in (0 : ℝ)..pcT,
      1 - SphereLib.Internal.Crossing.CapStripIntegralBound.cfBelow (Real.cos (l/2))
        (Real.cos (φ + α - l/2))) = l := by
  let q := Real.cos (l/2)
  let f : ℝ → ℝ := fun t => 1 - SphereLib.Internal.Crossing.CapStripIntegralBound.cfBelow q (Real.cos t)
  have hper : Function.Periodic f pcT := fun t => by simp [f, pcT, Real.cos_add_two_pi]
  simp_rw [show ∀ φ : ℝ, φ + α - l/2 = (α - l/2) + φ by intro φ; ring]
  change (∫ φ in (0 : ℝ)..pcT, f ((α - l/2) + φ)) = l
  rw [pc_period_int f hper]
  have hi : IntervalIntegrable (fun t => SphereLib.Internal.Crossing.CapStripIntegralBound.cfBelow q (Real.cos t))
      MeasureTheory.volume 0 pcT := by
    apply pc_int_bdd _ ((SphereLib.Internal.Crossing.CapStripIntegralBound.cf_below_meas q).comp
      Real.continuous_cos.measurable) 1
    intro x
    change |SphereLib.Internal.Crossing.CapStripIntegralBound.cfBelow q (Real.cos x)| ≤ 1
    unfold SphereLib.Internal.Crossing.CapStripIntegralBound.cfBelow
    split <;> norm_num
  unfold f
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
     (SphereLib.Internal.Crossing.CapStripIntegralBound.cf_angular q).1, intervalIntegral.integral_const]
  have hq : Real.arccos q = l/2 := Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])
  rw [hq]
  simp [pcT]
  ring

theorem pc_weight_shift (g : ℝ → ℝ) (θ t φ ψ : ℝ) :
    pcWeight g ((θ,φ),(t,φ+ψ)) = pcWeight g ((θ,0),(t,ψ)) := by
  unfold pcWeight SphereLib.Slepian.sphereDist
  simp only [Prod.fst, Prod.snd, show φ - (φ+ψ) = -ψ by ring, zero_sub]

theorem pc_hemi_shift (g : ℝ → ℝ) (θ t φ ψ : ℝ) :
    pcTest (pcH ×ˢ pcHᶜ) g ((θ,φ),(t,φ+ψ)) = pcTest (pcH ×ˢ pcHᶜ) g ((θ,0),(t,ψ)) := by
  simp [pcTest, pc_weight_shift, Set.indicator_apply, pcH, pc_ref_height]


theorem pc_exit_sides (l θ t φ ψ : ℝ) (hl : 0 < l) (hlt : l < Real.pi)
    (h : (SphereLib.Slepian.toSphere θ φ, SphereLib.Slepian.toSphere t (φ+ψ)) ∈ pcExit pcA (pcB l)) :
    0 ≤ Real.cos θ ∧ Real.cos t ≤ 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hl hlt
  have hx := h.1
  have hy := h.2.1
  change 0 ≤ pcDet pcA (pcB l) (SphereLib.Slepian.toSphere θ φ) at hx
  change pcDet pcA (pcB l) (SphereLib.Slepian.toSphere t (φ+ψ)) ≤ 0 at hy
  rw [pc_ref_det, pc_ref_height] at hx hy
  exact ⟨nonneg_of_mul_nonneg_right hx hs, nonpos_of_mul_nonpos_right hy hs⟩

theorem pc_meas_ref (l : ℝ) (hl : 0 < l) (hlt : l < Real.pi) :
    MeasurableSet (pcExit pcA (pcB l)) := by
  apply pc_exit_meas _ _ (![0,0,1])
  simpa [pc_det_exp,pcA,pcB] using Real.sin_pos_of_pos_of_lt_pi hl hlt

theorem pc_meas_H : MeasurableSet (pcH ×ˢ pcHᶜ) := by
  have hh : MeasurableSet pcH := measurableSet_le measurable_const (measurable_pi_apply 2)
  exact hh.prod hh.compl

theorem pc_slice (l : ℝ) (hl : 0 < l) (hlt : l < Real.pi)
    (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (B : ℝ) (hB : ∀ x, |g x| ≤ B)
    (θ t ψ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) (ht : t ∈ Set.Ioo 0 Real.pi)
    (hψ : Real.sin ψ ≠ 0) (hct : Real.cos t ≠ 0) :
    (∫ φ in (0 : ℝ)..pcT, pcTest (pcExit pcA (pcB l)) g ((θ,φ),(t,φ+ψ))) ≤
      (l / pcT) * (∫ φ in (0 : ℝ)..pcT, pcTest (pcH ×ˢ pcHᶜ) g ((θ,φ),(t,φ+ψ))) := by
  let E := pcExit pcA (pcB l)
  let F := fun φ => pcTest E g ((θ,φ),(t,φ+ψ))
  have hFm : Measurable F := (pc_test_meas E (pc_meas_ref l hl hlt) g hg).comp (by fun_prop)
  have hFb (φ : ℝ) : |F φ| ≤ B := pc_test_bdd E g hB _
  have hp : 0 < pcT := by unfold pcT; positivity
  rw [intervalIntegral.integral_congr (fun φ _ => pc_hemi_shift g θ t φ ψ),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [show l / pcT * (pcT * pcTest (pcH ×ˢ pcHᶜ) g ((θ,0),(t,ψ))) =
      l * pcTest (pcH ×ˢ pcHᶜ) g ((θ,0),(t,ψ)) by field_simp]
  by_cases hside : 0 ≤ Real.cos θ ∧ Real.cos t < 0
  · obtain ⟨α, ha⟩ := pc_ref_phase l θ t ψ hl hlt ht hψ hside.2
    let W := pcWeight g ((θ,0),(t,ψ))
    let S := fun φ => 1 - SphereLib.Internal.Crossing.CapStripIntegralBound.cfBelow (Real.cos (l/2))
        (Real.cos (φ+α-l/2))
    have hW : 0 ≤ W := mul_nonneg (mul_nonneg (hg0 _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le))
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le)
    have heval : pcTest (pcH ×ˢ pcHᶜ) g ((θ,0),(t,ψ)) = W := by
      simp [pcTest, pcH, pc_ref_height, hside.1, not_le.mpr hside.2, W]
    rw [heval]
    have hSW : (∫ φ in (0 : ℝ)..pcT, S φ * W) = l * W := by
      rw [intervalIntegral.integral_mul_const]
      exact congrArg (fun u : ℝ => u * W) (pc_sector_int l α hl hlt)
    rw [← hSW]
    refine pc_mono 0 pcT hp.le F (fun φ => S φ * W) hFm ?_ B |W| hFb ?_ ?_
    · exact ((measurable_const.sub
        ((SphereLib.Internal.Crossing.CapStripIntegralBound.cf_below_meas _).comp (by fun_prop)) :
          Measurable S)).mul measurable_const
    · intro φ
      dsimp [S]
      unfold SphereLib.Internal.Crossing.CapStripIntegralBound.cfBelow
      split <;> simp
    · refine Filter.Eventually.of_forall (fun φ => ?_)
      by_cases hm : (SphereLib.Slepian.toSphere θ φ, SphereLib.Slepian.toSphere t (φ+ψ)) ∈ E
      · have hsec := ha φ hm
        simp [F, pcTest, pc_weight_shift, S, W, hm,
          SphereLib.Internal.Crossing.CapStripIntegralBound.cfBelow, not_lt.mpr hsec]
      · simp [F, pcTest, hm, S, SphereLib.Internal.Crossing.CapStripIntegralBound.cfBelow]
        split <;> simp [hW]
  · have hz (φ : ℝ) : F φ = 0 := by
      have hnot : (SphereLib.Slepian.toSphere θ φ, SphereLib.Slepian.toSphere t (φ+ψ)) ∉ E := by
        intro h
        rcases not_and_or.mp hside with h1 | h2
        · exact h1 (pc_exit_sides l θ t φ ψ hl hlt h).1
        · exact hct (le_antisymm (pc_exit_sides l θ t φ ψ hl hlt h).2 (not_lt.mp h2))
      simp [F, pcTest, hnot]
    change (∫ φ in (0 : ℝ)..pcT, F φ) ≤ _
    simp only [hz, intervalIntegral.integral_zero]
    by_cases hx : 0 ≤ Real.cos θ <;> by_cases hy : Real.cos t < 0
    · exact (hside ⟨hx, hy⟩).elim
    all_goals simp [pcTest, pcH, pc_ref_height, hx, hy, le_of_not_gt, not_le.mpr]

theorem pc_sin_ae (s : Set ℝ) :
    ∀ᵐ ψ ∂(MeasureTheory.volume.restrict s), Real.sin ψ ≠ 0 := by
  apply MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self
  change ∀ᵐ ψ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), Real.sin ψ ≠ 0
  rw [MeasureTheory.ae_iff]
  apply MeasureTheory.measure_mono_null _ ((Set.countable_range (fun n : ℤ => (n : ℝ) * Real.pi)).measure_zero _)
  intro ψ hψ
  exact Real.sin_eq_zero_iff.mp (not_not.mp hψ)

theorem pc_cos_ae (s : Set ℝ) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict s), Real.cos t ≠ 0 := by
  apply MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self
  change ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), Real.cos t ≠ 0
  rw [MeasureTheory.ae_iff]
  apply MeasureTheory.measure_mono_null _
    ((Set.countable_range (fun n : ℤ => (2 * (n : ℝ) + 1) * Real.pi / 2)).measure_zero _)
  intro t ht
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (not_not.mp ht)
  exact Set.mem_range.mpr ⟨k, hk.symm⟩

theorem pc_param_int {α : Type} [MeasurableSpace α]
    (F : α × ℝ → ℝ) (hF : Measurable F) (B b : ℝ) (hB : ∀ p, |F p| ≤ B) :
    Measurable (fun p : α => ∫ x in (0 : ℝ)..b, F (p,x)) ∧
      ∀ p, |∫ x in (0 : ℝ)..b, F (p,x)| ≤ B * |b| := by
  refine ⟨?_, fun p => ?_⟩
  · exact SphereLib.Slepian.Internal.TotalVariance.Radialize.ParamMeasurable.main α _ _ _ hF
  · simpa only [sub_zero] using pc_abs_int_bound (fun x => F (p,x)) B 0 b (fun x => hB (p,x))

theorem pc_mono_const (b : ℝ) (hb : 0 ≤ b) (f h : ℝ → ℝ) (k : ℝ)
    (hf : Measurable f) (hh : Measurable h) (B : ℝ)
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |h x| ≤ B)
    (hle : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo 0 b)), f x ≤ k * h x) :
    (∫ x in (0 : ℝ)..b, f x) ≤ k * ∫ x in (0 : ℝ)..b, h x := by
  rw [← intervalIntegral.integral_const_mul]
  refine pc_mono 0 b hb f (fun x => k * h x) hf (measurable_const.mul hh) B (|k| * B) hB ?_ hle
  intro x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg k)

noncomputable def pcS (f : PCPair → ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..pcT, f ((p.1.1,φ),(p.1.2,φ+p.2))

noncomputable def pcJ (f : PCPair → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ ψ in (0 : ℝ)..pcT, pcS f (p,ψ)

noncomputable def pcI (f : PCPair → ℝ) (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, pcJ f (θ,t)

theorem pc_dataS (f : PCPair → ℝ) (hm : Measurable f) (B : ℝ) (hf : ∀ w, |f w| ≤ B) :
    Measurable (pcS f) ∧ ∀ p, |pcS f p| ≤ B * |pcT| := by
  exact pc_param_int (fun w : ((ℝ × ℝ) × ℝ) × ℝ => f ((w.1.1.1,w.2),(w.1.1.2,w.2+w.1.2)))
    (hm.comp (by fun_prop)) B pcT (fun _ => hf _)

theorem pc_dataJ (f : PCPair → ℝ) (hm : Measurable f) (B : ℝ) (hf : ∀ w, |f w| ≤ B) :
    Measurable (pcJ f) ∧ ∀ p, |pcJ f p| ≤ B * |pcT| * |pcT| :=
  pc_param_int (pcS f) (pc_dataS f hm B hf).1 _ pcT (pc_dataS f hm B hf).2

theorem pc_dataI (f : PCPair → ℝ) (hm : Measurable f) (B : ℝ) (hf : ∀ w, |f w| ≤ B) :
    Measurable (pcI f) ∧ ∀ θ, |pcI f θ| ≤ B * |pcT| * |pcT| * |Real.pi| :=
  pc_param_int (pcJ f) (pc_dataJ f hm B hf).1 _ Real.pi (pc_dataJ f hm B hf).2

theorem pc_compareJ (f h : PCPair → ℝ) (hf : Measurable f) (hh : Measurable h)
    (B : ℝ) (bf : ∀ w, |f w| ≤ B) (bh : ∀ w, |h w| ≤ B) (k : ℝ) (p : ℝ × ℝ)
    (hle : ∀ ψ, Real.sin ψ ≠ 0 → pcS f (p,ψ) ≤ k * pcS h (p,ψ)) :
    pcJ f p ≤ k * pcJ h p := by
  have hp : 0 ≤ pcT := by unfold pcT; positivity
  unfold pcJ
  refine pc_mono_const pcT hp (fun ψ => pcS f (p,ψ)) (fun ψ => pcS h (p,ψ)) k
    ((pc_dataS f hf B bf).1.comp (by fun_prop)) ((pc_dataS h hh B bh).1.comp (by fun_prop))
    _ (fun ψ => (pc_dataS f hf B bf).2 (p,ψ)) (fun ψ => (pc_dataS h hh B bh).2 (p,ψ)) ?_
  filter_upwards [pc_sin_ae (Set.Ioo 0 pcT)] with ψ hψ
  exact hle ψ hψ

theorem pc_compareI (f h : PCPair → ℝ) (hf : Measurable f) (hh : Measurable h)
    (B : ℝ) (bf : ∀ w, |f w| ≤ B) (bh : ∀ w, |h w| ≤ B) (k θ : ℝ)
    (hle : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)),
      pcJ f (θ,t) ≤ k * pcJ h (θ,t)) :
    pcI f θ ≤ k * pcI h θ := by
  unfold pcI
  refine pc_mono_const Real.pi Real.pi_pos.le (fun t => pcJ f (θ,t)) (fun t => pcJ h (θ,t)) k
    ((pc_dataJ f hf B bf).1.comp (by fun_prop)) ((pc_dataJ h hh B bh).1.comp (by fun_prop))
    _ (fun t => (pc_dataJ f hf B bf).2 (θ,t)) (fun t => (pc_dataJ h hh B bh).2 (θ,t)) ?_
  exact hle

theorem pc_compare_outer (f h : PCPair → ℝ) (hf : Measurable f) (hh : Measurable h)
    (B : ℝ) (bf : ∀ w, |f w| ≤ B) (bh : ∀ w, |h w| ≤ B) (k : ℝ)
    (hle : ∀ θ ∈ Set.Ioo 0 Real.pi,
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)), ∀ ψ,
        Real.sin ψ ≠ 0 → pcS f ((θ,t),ψ) ≤ k * pcS h ((θ,t),ψ)) :
    (∫ θ in (0 : ℝ)..Real.pi, pcI f θ) ≤ k * ∫ θ in (0 : ℝ)..Real.pi, pcI h θ := by
  refine pc_mono_const Real.pi Real.pi_pos.le (pcI f) (pcI h) k
    (pc_dataI f hf B bf).1 (pc_dataI h hh B bh).1 _ (pc_dataI f hf B bf).2 (pc_dataI h hh B bh).2 ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (measurableSet_Ioo (a := (0 : ℝ)) (b := Real.pi))] with θ hθ
  refine pc_compareI f h hf hh B bf bh k θ ?_
  filter_upwards [hle θ hθ] with t ht
  exact pc_compareJ f h hf hh B bf bh k (θ,t) ht

theorem pc_fraction (l : ℝ) (hl : 0 < l) (hlt : l < Real.pi)
    (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (B : ℝ) (hB : ∀ x, |g x| ≤ B) :
    (∫ w, pcTest (pcExit pcA (pcB l)) g w ∂pcBox) ≤
      (l / pcT) * (∫ w, pcTest (pcH ×ˢ pcHᶜ) g w ∂pcBox) := by
  have he := pc_meas_ref l hl hlt
  rw [pc_reorder _ he g hg B hB, pc_reorder _ pc_meas_H g hg B hB]
  exact pc_compare_outer _ _ (pc_test_meas _ he g hg) (pc_test_meas _ pc_meas_H g hg)
    B (pc_test_bdd _ g hB) (pc_test_bdd _ g hB) (l / pcT)
    (fun θ hθ => by
      filter_upwards [MeasureTheory.ae_restrict_mem
          (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
          (measurableSet_Ioo (a := (0 : ℝ)) (b := Real.pi)),
        pc_cos_ae (Set.Ioo 0 Real.pi)] with t ht hct
      intro ψ hψ
      exact pc_slice l hl hlt g hg hg0 B hB θ t ψ hθ ht hψ hct)

theorem pc_edge_bound (a b p : PCV) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hd : 0 < pcDet p a b) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u)
    (hgB : ∃ B, ∀ u, g u ≤ B) :
    (∫ w, pcTest (pcExit a b) g w ∂pcBox) ≤
      4 * Real.arccos (a ⬝ᵥ b) * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := by
  let l := Real.arccos (a ⬝ᵥ b)
  obtain ⟨hl, hlt, U, hU, hUa, hUb⟩ := pc_frame a b p ha hb hd
  obtain ⟨B, hB⟩ := hgB
  have hB' (u : ℝ) : |g u| ≤ B := by rw [abs_of_nonneg (hg0 u)]; exact hB u
  rw [pc_edge_rot_integral a b p l hl hlt hd U hU hUa hUb g hg hB']
  have hp : 0 < pcT := by unfold pcT; positivity
  calc
    _ ≤ l / pcT * (∫ w, pcTest (pcH ×ˢ pcHᶜ) g w ∂pcBox) := pc_fraction l hl hlt g hg hg0 B hB'
    _ ≤ l / pcT * (4 * pcT * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) :=
      mul_le_mul_of_nonneg_left (pc_cross_hemi g hg hg0 ⟨B, hB⟩) (div_nonneg hl.le hp.le)
    _ = _ := by change l / pcT * (4 * pcT * _) = 4 * l * _; field_simp; <;> ring

-- ===========================================================================
-- Block H: PGCROSS2 glue
-- ===========================================================================

/-- The undirected event of the edge (v, w) at the level of vectors: pairs
    whose chord meets the cone spanned by `v` and `w`.  This is `pgHit`. -/
def pgCone (v w : Fin 3 → ℝ) : Set (PCV × PCV) :=
  {q | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    (1 - t) • q.1 + t • q.2 = a • v + b • w}

/-- `pgHit` is the pullback of `pgCone` along `toSphere`. -/
lemma pg_hit_iff (v w : Fin 3 → ℝ) (θ φ θ' φ' : ℝ) :
    ((θ, φ), (θ', φ')) ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w ↔
      (SphereLib.Slepian.toSphere θ φ, SphereLib.Slepian.toSphere θ' φ') ∈ pgCone v w :=
  Iff.rfl

/-- Swapping the first two slots negates the determinant. -/
lemma pcDet_swap (a b x : PCV) : pcDet b a x = -(pcDet a b x) := by
  rw [pc_det_exp, pc_det_exp]
  ring

/-- If `(1-t)x + t y` lies on the plane of `a, b` then `pcQ` is a multiple of it. -/
lemma pgQ_scale (a b x y : PCV) (t : ℝ)
    (h : (1 - t) * pcDet a b x + t * pcDet a b y = 0) :
    pcQ a b x y = (pcDet a b x - pcDet a b y) • ((1 - t) • x + t • y) := by
  have hA : (pcDet a b x - pcDet a b y) * (1 - t) = -(pcDet a b y) := by linear_combination h
  have hB : (pcDet a b x - pcDet a b y) * t = pcDet a b x := by linear_combination -h
  simp only [smul_add, smul_smul]
  rw [hA, hB]
  rfl

/-- A chord meeting the plane of `a, b` has its endpoints on opposite sides
    (weakly) of the great circle of `a, b`. -/
lemma pg_sign {t dx dy : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h : (1 - t) * dx + t * dy = 0) :
    (0 ≤ dx ∧ dy ≤ 0) ∨ (dx ≤ 0 ∧ 0 ≤ dy) := by
  have hnn1 : ¬ (0 < dx ∧ 0 < dy) := by
    rintro ⟨hx, hy⟩
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · subst ht0; nlinarith
    · have e1 : 0 ≤ (1 - t) * dx := mul_nonneg (by linarith) hx.le
      have e2 : 0 < t * dy := mul_pos htpos hy
      nlinarith
  have hnn2 : ¬ (dx < 0 ∧ dy < 0) := by
    rintro ⟨hx, hy⟩
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · subst ht0; nlinarith
    · have e1 : (1 - t) * dx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hx.le
      have e2 : t * dy < 0 := mul_neg_of_pos_of_neg htpos hy
      nlinarith
  by_contra hc
  have hn := not_or.mp hc
  rcases not_and_or.mp hn.1 with h1 | h1 <;> rcases not_and_or.mp hn.2 with h2 | h2
  · exact absurd (lt_of_not_ge h2) (not_lt.mpr (lt_of_not_ge h1).le)
  · exact hnn2 ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
  · exact hnn1 ⟨lt_of_not_ge h2, lt_of_not_ge h1⟩
  · exact absurd (lt_of_not_ge h1) (not_lt.mpr (lt_of_not_ge h2).le)

/-- The undirected event is covered by the two directed exits. -/
lemma pgCone_sub (v w x y : PCV) (h : (x, y) ∈ pgCone v w) :
    (x, y) ∈ pcExit v w ∪ pcExit w v := by
  obtain ⟨t, ht, a, b, ha, hb, hq⟩ := h
  have hz : (1 - t) * pcDet v w x + t * pcDet v w y = 0 := by
    have h1 : pcDet v w ((1 - t) • x + t • y) = 0 := by
      rw [hq, pc_det_comb]
      have e1 : pcDet v w v = 0 := by rw [pc_det_exp]; ring
      have e2 : pcDet v w w = 0 := by rw [pc_det_exp]; ring
      rw [e1, e2]
      ring
    rw [pc_det_comb] at h1
    exact h1
  have hzw : (1 - t) * pcDet w v x + t * pcDet w v y = 0 := by
    have sx : pcDet w v x = -(pcDet v w x) := pcDet_swap v w x
    have sy : pcDet w v y = -(pcDet v w y) := pcDet_swap v w y
    rw [sx, sy]
    linear_combination -hz
  rcases pg_sign ht.1 ht.2 hz with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    refine ⟨hx, hy, (pcDet v w x - pcDet v w y) * a, (pcDet v w x - pcDet v w y) * b,
      mul_nonneg (by linarith) ha, mul_nonneg (by linarith) hb, ?_⟩
    have hQ := pgQ_scale v w x y t hz
    rw [hq] at hQ
    rw [hQ, smul_add, smul_smul, smul_smul]
  · right
    have swx : pcDet w v x = -(pcDet v w x) := pcDet_swap v w x
    have swy : pcDet w v y = -(pcDet v w y) := pcDet_swap v w y
    have hco : 0 ≤ pcDet w v x - pcDet w v y := by rw [swx, swy]; linarith
    refine ⟨by rw [swx]; linarith, by rw [swy]; linarith,
      (pcDet w v x - pcDet w v y) * b, (pcDet w v x - pcDet w v y) * a,
      mul_nonneg hco hb, mul_nonneg hco ha, ?_⟩
    have hQ := pgQ_scale w v x y t hzw
    rw [hq] at hQ
    rw [hQ, smul_add, smul_smul, smul_smul]
    exact add_comm _ _

/-- Nonnegativity of the test integrand when the sines are nonnegative. -/
lemma pcTest_nonneg {E : Set (PCV × PCV)} (g : ℝ → ℝ) (hg0 : ∀ u, 0 ≤ g u) (w : PCPair)
    (hs1 : 0 ≤ Real.sin w.1.1) (hs2 : 0 ≤ Real.sin w.2.1) : 0 ≤ pcTest E g w := by
  unfold pcTest
  exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (mul_nonneg (mul_nonneg (hg0 _) hs1) hs2)

/-- Monotonicity of the test integrand in the event, for nonnegative sines. -/
lemma pcTest_mono {E E' : Set (PCV × PCV)} (h : E ⊆ E') (g : ℝ → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (w : PCPair) (hs1 : 0 ≤ Real.sin w.1.1) (hs2 : 0 ≤ Real.sin w.2.1) :
    pcTest E g w ≤ pcTest E' g w := by
  have hW : 0 ≤ pcWeight g w := mul_nonneg (mul_nonneg (hg0 _) hs1) hs2
  by_cases hh : (SphereLib.Slepian.toSphere w.1.1 w.1.2, SphereLib.Slepian.toSphere w.2.1 w.2.2) ∈ E
  · have hh' := h hh
    have e1 : pcTest E g w = pcWeight g w := by
      unfold pcTest; rw [Set.indicator_of_mem hh, one_mul]
    have e2 : pcTest E' g w = pcWeight g w := by
      unfold pcTest; rw [Set.indicator_of_mem hh', one_mul]
    rw [e1, e2]
  · have e1 : pcTest E g w = 0 := by
      unfold pcTest; rw [Set.indicator_of_notMem hh, zero_mul]
    rw [e1]
    exact pcTest_nonneg g hg0 w hs1 hs2

/-- The union of two events is dominated by the sum of their test integrands. -/
lemma pcTest_union_le (A B : Set (PCV × PCV)) (g : ℝ → ℝ) (hg0 : ∀ u, 0 ≤ g u) (w : PCPair)
    (hs1 : 0 ≤ Real.sin w.1.1) (hs2 : 0 ≤ Real.sin w.2.1) :
    pcTest (A ∪ B) g w ≤ pcTest A g w + pcTest B g w := by
  have hW : 0 ≤ pcWeight g w := mul_nonneg (mul_nonneg (hg0 _) hs1) hs2
  by_cases ha : (SphereLib.Slepian.toSphere w.1.1 w.1.2, SphereLib.Slepian.toSphere w.2.1 w.2.2) ∈ A
  <;> by_cases hb : (SphereLib.Slepian.toSphere w.1.1 w.1.2, SphereLib.Slepian.toSphere w.2.1 w.2.2) ∈ B
  · have hU : (SphereLib.Slepian.toSphere w.1.1 w.1.2, SphereLib.Slepian.toSphere w.2.1 w.2.2) ∈ A ∪ B := Or.inl ha
    have e1 : pcTest (A ∪ B) g w = pcWeight g w := by
      unfold pcTest; rw [Set.indicator_of_mem hU, one_mul]
    have e2 : pcTest A g w = pcWeight g w := by
      unfold pcTest; rw [Set.indicator_of_mem ha, one_mul]
    have e3 : pcTest B g w = pcWeight g w := by
      unfold pcTest; rw [Set.indicator_of_mem hb, one_mul]
    rw [e1, e2, e3]
    linarith
  · have hU : (SphereLib.Slepian.toSphere w.1.1 w.1.2, SphereLib.Slepian.toSphere w.2.1 w.2.2) ∈ A ∪ B := Or.inl ha
    have e1 : pcTest (A ∪ B) g w = pcWeight g w := by
      unfold pcTest; rw [Set.indicator_of_mem hU, one_mul]
    have e2 : pcTest A g w = pcWeight g w := by
      unfold pcTest; rw [Set.indicator_of_mem ha, one_mul]
    have e3 : pcTest B g w = 0 := by
      unfold pcTest; rw [Set.indicator_of_notMem hb, zero_mul]
    rw [e1, e2, e3]
    linarith
  · have hU : (SphereLib.Slepian.toSphere w.1.1 w.1.2, SphereLib.Slepian.toSphere w.2.1 w.2.2) ∈ A ∪ B := Or.inr hb
    have e1 : pcTest (A ∪ B) g w = pcWeight g w := by
      unfold pcTest; rw [Set.indicator_of_mem hU, one_mul]
    have e2 : pcTest A g w = 0 := by
      unfold pcTest; rw [Set.indicator_of_notMem ha, zero_mul]
    have e3 : pcTest B g w = pcWeight g w := by
      unfold pcTest; rw [Set.indicator_of_mem hb, one_mul]
    rw [e1, e2, e3]
    linarith
  · have hU : (SphereLib.Slepian.toSphere w.1.1 w.1.2, SphereLib.Slepian.toSphere w.2.1 w.2.2) ∉ A ∪ B := fun h => h.elim ha hb
    have e1 : pcTest (A ∪ B) g w = 0 := by
      unfold pcTest; rw [Set.indicator_of_notMem hU, zero_mul]
    have e2 : pcTest A g w = 0 := by
      unfold pcTest; rw [Set.indicator_of_notMem ha, zero_mul]
    have e3 : pcTest B g w = 0 := by
      unfold pcTest; rw [Set.indicator_of_notMem hb, zero_mul]
    rw [e1, e2, e3]
    linarith

/-- The test integrand of a *coordinate* event, in coordinates. -/
noncomputable def pgTC (S : Set ((ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ → ℝ) (w : PCPair) : ℝ :=
  S.indicator (fun _ => (1 : ℝ)) w *
    g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1

lemma pgTC_meas {S : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hS : MeasurableSet S) (g : ℝ → ℝ)
    (hg : Measurable g) : Measurable (pgTC S g) := by
  have hD := SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  unfold pgTC
  exact (((measurable_const.indicator hS).mul (hg.comp hD)).mul
    (Real.continuous_sin.measurable.comp (measurable_fst.comp measurable_fst))).mul
    (Real.continuous_sin.measurable.comp (measurable_fst.comp measurable_snd))

lemma pgTC_bdd (S : Set ((ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ → ℝ) {M : ℝ}
    (hM : ∀ u, |g u| ≤ M) (w : PCPair) : |pgTC S g w| ≤ M := by
  classical
  unfold pgTC
  by_cases hw : w ∈ S
  · simp only [Set.indicator_of_mem hw, one_mul, abs_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_sin_le_one _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hM _))
  · simp [Set.indicator_of_notMem hw, (abs_nonneg (g 0)).trans (hM 0)]

lemma pgTC_integrable (S : Set ((ℝ × ℝ) × (ℝ × ℝ))) (hS : MeasurableSet S) (g : ℝ → ℝ)
    (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) :
    MeasureTheory.Integrable (pgTC S g) pcBox := by
  exact SphereLib.Internal.Crossing.ComplementCrossingBound.comp_box4
    (fun θ φ θ' φ' => pgTC S g ((θ,φ),(θ',φ'))) (pgTC_meas hS g hg) M
    (fun θ φ θ' φ' => pgTC_bdd S g hM ((θ,φ),(θ',φ')))

/-- `pgEvent` is the `pcBox`-integral of the coordinate test integrand. -/
lemma pgTC_bridge (S : Set ((ℝ × ℝ) × (ℝ × ℝ))) (hS : MeasurableSet S) (g : ℝ → ℝ)
    (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) :
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgEvent S g = ∫ w, pgTC S g w ∂pcBox := by
  change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2*Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2*Real.pi), pgTC S g ((θ,φ),(θ',φ'))) = _
  rw [SphereLib.Internal.Crossing.ComplementCrossingBound.comp_iter4
    (fun θ φ θ' φ' => pgTC S g ((θ,φ),(θ',φ'))) (pgTC_meas hS g hg) M
    (fun θ φ θ' φ' => pgTC_bdd S g hM ((θ,φ),(θ',φ')))]
  have hSF : MeasureTheory.SFinite SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM := by
    unfold SphereLib.Internal.Crossing.ComplementCrossingBound.cboxM
    infer_instance
  exact MeasureTheory.integral_integral (pgTC_integrable S hS g hg hM)

/-- The coordinate test integrand of `pgHit` is dominated by that of an event
    containing `pgCone v w`, when the sines are nonnegative. -/
lemma pgTC_le_pcTest (v w : Fin 3 → ℝ) (g : ℝ → ℝ) (hg0 : ∀ u, 0 ≤ g u) (E : Set (PCV × PCV))
    (hsub : pgCone v w ⊆ E) (w' : PCPair) (hs1 : 0 ≤ Real.sin w'.1.1)
    (hs2 : 0 ≤ Real.sin w'.2.1) :
    pgTC (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) g w' ≤ pcTest E g w' := by
  have hW : 0 ≤ pcWeight g w' := mul_nonneg (mul_nonneg (hg0 _) hs1) hs2
  have hmem := pg_hit_iff v w w'.1.1 w'.1.2 w'.2.1 w'.2.2
  by_cases hh : w' ∈ SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w
  · have hh' : (SphereLib.Slepian.toSphere w'.1.1 w'.1.2, SphereLib.Slepian.toSphere w'.2.1 w'.2.2) ∈ pgCone v w :=
      hmem.mp hh
    have hE : (SphereLib.Slepian.toSphere w'.1.1 w'.1.2, SphereLib.Slepian.toSphere w'.2.1 w'.2.2) ∈ E :=
      hsub hh'
    have e1 : pgTC (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) g w' = pcWeight g w' := by
      unfold pgTC
      rw [Set.indicator_of_mem hh, one_mul]
      rfl
    have e2 : pcTest E g w' = pcWeight g w' := by
      unfold pcTest
      rw [Set.indicator_of_mem hE, one_mul]
    rw [e1, e2]
  · have e1 : pgTC (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) g w' = 0 := by
      unfold pgTC
      simp only [Set.indicator_of_notMem hh, zero_mul]
    rw [e1]
    exact pcTest_nonneg g hg0 w' hs1 hs2

/-- `pgEvent` of the hit event is at most the `pcBox`-integral of the test
    function of any measurable event containing `pgCone v w`. -/
lemma pgEvent_le (v w : Fin 3 → ℝ) (g : ℝ → ℝ) (E : Set (PCV × PCV)) (hE : MeasurableSet E)
    (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) {B : ℝ} (hB : ∀ u, |g u| ≤ B)
    (hmeas : MeasurableSet (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w))
    (hsub : pgCone v w ⊆ E) :
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgEvent
        (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) g ≤
      ∫ w', pcTest E g w' ∂pcBox := by
  rw [pgTC_bridge (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) hmeas g hg hB]
  refine MeasureTheory.integral_mono_ae
    (pgTC_integrable (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) hmeas g hg hB)
    (pc_test_integrable E hE g hg hB) ?_
  filter_upwards [SphereLib.Internal.Crossing.SubshellMomentMassBound.submass_box_ae] with w' hw'
  have hθ := Set.mem_Ioc.mp hw'.1.1
  have hθ' := Set.mem_Ioc.mp hw'.2.1
  exact pgTC_le_pcTest v w g hg0 E hsub w'
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1.le hθ'.2)

theorem main : ∀ (v w : Fin 3 → ℝ), v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 → -1 < v ⬝ᵥ w → v ⬝ᵥ w < 1 →
∀ g : ℝ → ℝ, Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
pgEvent (pgHit v w) g ≤ 8 * Real.arccos (v ⬝ᵥ w) * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := by
  intro v w hv hw hlo hhi g hg hg0 hgB
  obtain ⟨B, hB⟩ := hgB
  have hB' : ∀ u, |g u| ≤ B := fun u => (abs_of_nonneg (hg0 u)).symm ▸ hB u
  -- the cross product k = v × w has k⬝k = 1 - (v⬝w)^2 > 0
  have hk : (v ⨯₃ w) ⬝ᵥ (v ⨯₃ w) = 1 - (v ⬝ᵥ w) ^ 2 := by
    rw [cross_dot_cross, hv, hw, dotProduct_comm w v]
    ring
  have hc2 : (v ⬝ᵥ w) ^ 2 < 1 := by
    have h1 : 0 < (1 - v ⬝ᵥ w) * (1 + v ⬝ᵥ w) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hkp : 0 < (v ⨯₃ w) ⬝ᵥ (v ⨯₃ w) := by nlinarith
  have hd1 : 0 < pcDet (v ⨯₃ w) v w := by
    change 0 < Matrix.det ![v ⨯₃ w, v, w]
    rw [← triple_product_eq_det]
    exact hkp
  have hd2 : 0 < pcDet (-(v ⨯₃ w)) w v := by
    change 0 < Matrix.det ![-(v ⨯₃ w), w, v]
    rw [← triple_product_eq_det]
    have e : (-(v ⨯₃ w)) ⬝ᵥ (w ⨯₃ v) = (v ⨯₃ w) ⬝ᵥ (v ⨯₃ w) := by
      rw [← cross_anticomm v w, neg_dotProduct, dotProduct_neg, neg_neg]
    rw [e]
    exact hkp
  have hEvw : MeasurableSet (pcExit v w) := pc_exit_meas v w (v ⨯₃ w) hd1
  have hEwv : MeasurableSet (pcExit w v) := pc_exit_meas w v (-(v ⨯₃ w)) hd2
  have hdet : Matrix.det ![v ⨯₃ w, v, w] ≠ 0 := by
    change pcDet (v ⨯₃ w) v w ≠ 0
    exact ne_of_gt hd1
  have hmeas : MeasurableSet (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.Defs.pgHit v w) :=
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_hit_meas (v ⨯₃ w) v w hdet
  have hsub : pgCone v w ⊆ pcExit v w ∪ pcExit w v := by
    rintro ⟨x, y⟩ h
    exact pgCone_sub v w x y h
  -- the two directed bounds
  have hedge1 : (∫ w', pcTest (pcExit v w) g w' ∂pcBox) ≤
      4 * Real.arccos (v ⬝ᵥ w) * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) :=
    pc_edge_bound v w (v ⨯₃ w) hv hw hd1 g hg hg0 ⟨B, hB⟩
  have hedge2 : (∫ w', pcTest (pcExit w v) g w' ∂pcBox) ≤
      4 * Real.arccos (w ⬝ᵥ v) * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) :=
    pc_edge_bound w v (-(v ⨯₃ w)) hw hv hd2 g hg hg0 ⟨B, hB⟩
  have hcomm : Real.arccos (w ⬝ᵥ v) = Real.arccos (v ⬝ᵥ w) := by rw [dotProduct_comm w v]
  -- the union is dominated by the sum of the two directed events
  have hmono : ∀ᵐ w' ∂pcBox, pcTest (pcExit v w ∪ pcExit w v) g w' ≤
      pcTest (pcExit v w) g w' + pcTest (pcExit w v) g w' := by
    filter_upwards [SphereLib.Internal.Crossing.SubshellMomentMassBound.submass_box_ae] with w' hw'
    have hθ := Set.mem_Ioc.mp hw'.1.1
    have hθ' := Set.mem_Ioc.mp hw'.2.1
    exact pcTest_union_le (pcExit v w) (pcExit w v) g hg0 w'
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1.le hθ'.2)
  have hsum : (∫ w', pcTest (pcExit v w ∪ pcExit w v) g w' ∂pcBox) ≤
      (∫ w', pcTest (pcExit v w) g w' ∂pcBox) + (∫ w', pcTest (pcExit w v) g w' ∂pcBox) := by
    have h := MeasureTheory.integral_mono_ae
      (pc_test_integrable (pcExit v w ∪ pcExit w v) (hEvw.union hEwv) g hg hB')
      ((pc_test_integrable (pcExit v w) hEvw g hg hB').add
        (pc_test_integrable (pcExit w v) hEwv g hg hB')) hmono
    simp only [Pi.add_apply] at h
    rw [MeasureTheory.integral_add (pc_test_integrable (pcExit v w) hEvw g hg hB')
      (pc_test_integrable (pcExit w v) hEwv g hg hB')] at h
    exact h
  calc
    pgEvent (pgHit v w) g ≤ ∫ w', pcTest (pcExit v w ∪ pcExit w v) g w' ∂pcBox :=
      pgEvent_le v w g (pcExit v w ∪ pcExit w v) (hEvw.union hEwv) hg hg0 hB' hmeas hsub
    _ ≤ (∫ w', pcTest (pcExit v w) g w' ∂pcBox) + (∫ w', pcTest (pcExit w v) g w' ∂pcBox) := hsum
    _ ≤ 4 * Real.arccos (v ⬝ᵥ w) * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) +
        4 * Real.arccos (w ⬝ᵥ v) * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) :=
      add_le_add hedge1 hedge2
    _ = 8 * Real.arccos (v ⬝ᵥ w) * (∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u) := by
      rw [hcomm]
      ring




end SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.SingleEdgeCrossingBound
