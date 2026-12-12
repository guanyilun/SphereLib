import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.GramCycleTraceBound
import SphereLib.Internal.Interval.SeparatedIntegerProductBound

/-! leaf GAPSPLIT_whole of blueprint GAPSPLIT -/

namespace SphereLib.Internal.Interval.SeparatedSpectrumMomentSplit.SeparatedSpectrumMomentDecomposition

noncomputable def gsK (W : ℝ) (d : ℤ) : ℝ :=
  if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)

lemma gsK_even (W : ℝ) (d : ℤ) : gsK W (-d) = gsK W d := by
  by_cases h : d = 0
  · simp [h]
  · simp [gsK, h, Int.cast_neg, mul_neg, Real.sin_neg]

noncomputable def gsE (d : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (d : ℝ) * t : ℝ) : ℂ) * Complex.I)

lemma gsE_coe (d : ℤ) (t : ℝ) : fourier d (t : AddCircle (1 : ℝ)) = gsE d t := by
  rw [fourier_coe_apply, gsE]
  congr 1
  push_cast
  ring

lemma gsE_add (x y : ℤ) (t : ℝ) : gsE x t * gsE y t = gsE (x + y) t := by
  rw [gsE, gsE, gsE, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma gsE_conj (x : ℤ) (t : ℝ) : star (gsE x t) = gsE (-x) t := by
  rw [← gsE_coe, ← gsE_coe, fourier_neg]
  rfl

lemma gs_int (W : ℝ) (d : ℤ) : (∫ t in -W..W, gsE d t) = (gsK W d : ℂ) := by
  by_cases hd : d = 0
  · simp [hd, gsE, gsK, intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · let q : ℝ := 2 * Real.pi * d
    have hq : q ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hd)
    change (∫ t in -W..W, Complex.exp (↑(q * t) * Complex.I)) = _
    rw [intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) hq]
    rw [mul_neg, integral_exp_mul_I_eq_sin, Complex.real_smul, gsK, if_neg hd]
    norm_cast
    dsimp [q]
    rw [show 2 * Real.pi * (d : ℝ) * W = 2 * Real.pi * W * d by ring]
    field_simp

noncomputable def gsBand (W : ℝ) (d : ℤ) : ℝ → ℂ :=
  (Set.Ioc (-W) W).indicator (gsE d)

lemma gsBand_mem (W : ℝ) (d : ℤ) :
    MeasureTheory.MemLp (gsBand W d) 2 (MeasureTheory.volume.restrict (Set.Ioc (-(1/2) : ℝ) (-(1/2) + 1))) := by
  refine MeasureTheory.MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall ?_)
  · exact ((Complex.continuous_exp.comp (by fun_prop : Continuous (fun t : ℝ =>
        ((2 * Real.pi * (d : ℝ) * t : ℝ) : ℂ) * Complex.I))).measurable.indicator
        measurableSet_Ioc).aestronglyMeasurable
  · intro t
    by_cases ht : t ∈ Set.Ioc (-W) W
    · rw [gsBand, Set.indicator_of_mem ht, gsE, Complex.norm_exp_ofReal_mul_I]
    · simp [gsBand, Set.indicator_of_notMem ht]

lemma gs_int_lift (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1 / 2) (d : ℤ) :
    (∫ t : AddCircle (1 : ℝ), AddCircle.liftIoc 1 (-(1/2)) (gsBand W d) t
      ∂AddCircle.haarAddCircle) = (gsK W d : ℂ) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    AddCircle.integral_liftIoc_eq_intervalIntegral,
    intervalIntegral.integral_of_le (by norm_num : (-(1/2) : ℝ) ≤ -(1/2) + 1)]
  rw [gsBand, MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (show Set.Ioc (-W) W ⊆ Set.Ioc (-(1/2) : ℝ) (-(1/2) + 1) from
      fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩),
    ← intervalIntegral.integral_of_le (by linarith : -W ≤ W)]
  exact gs_int W d

noncomputable abbrev gsL := MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) _)

lemma gs_mem_lift (W : ℝ) (d : ℤ) :
    MeasureTheory.MemLp (AddCircle.liftIoc (1 : ℝ) (-(1 / 2)) (gsBand W d)) 2
      AddCircle.haarAddCircle := (gsBand_mem W d).memLp_liftIoc.haarAddCircle

noncomputable def gsF (W : ℝ) (d : ℤ) : gsL := (gs_mem_lift W d).toLp _

lemma gs_repr (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1 / 2) (x i : ℤ) :
    fourierBasis.repr (gsF W x) i = (gsK W (x - i) : ℂ) := by
  rw [fourierBasis_repr]
  unfold gsF
  rw [fourierCoeff_congr_ae (gs_mem_lift W x).coeFn_toLp]
  unfold fourierCoeff
  rw [← gs_int_lift W hW hWh (x - i)]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let r := AddCircle.equivIoc (1 : ℝ) (-(1/2)) t
  have hr : (r.val : AddCircle (1 : ℝ)) = t := AddCircle.coe_equivIoc
  conv_lhs => rw [← hr]
  conv_rhs => rw [← hr]
  simp only [AddCircle.liftIoc_coe_apply r.property, gsE_coe, smul_eq_mul]
  by_cases h : r.val ∈ Set.Ioc (-W) W
  · simp only [gsBand, Set.indicator_of_mem h]
    rw [gsE_add, neg_add_eq_sub]
  · simp [gsBand, Set.indicator_of_notMem h]

lemma gs_inner (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1 / 2) (x y : ℤ) :
    inner ℂ (gsF W x) (gsF W y) = (gsK W (y - x) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← gs_int_lift W hW hWh (y - x)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [(gs_mem_lift W x).coeFn_toLp, (gs_mem_lift W y).coeFn_toLp] with t hx hy
  change gsF W x t = _ at hx
  change gsF W y t = _ at hy
  rw [RCLike.inner_apply', hx, hy]
  let r := AddCircle.equivIoc (1 : ℝ) (-(1/2)) t
  have hr : (r.val : AddCircle (1 : ℝ)) = t := AddCircle.coe_equivIoc
  rw [← hr]
  rw [AddCircle.liftIoc_coe_apply r.property, AddCircle.liftIoc_coe_apply r.property,
    AddCircle.liftIoc_coe_apply r.property]
  by_cases h : r.val ∈ Set.Ioc (-W) W
  · simp only [gsBand, Set.indicator_of_mem h]
    rw [← Complex.star_def, gsE_conj, gsE_add, neg_add_eq_sub]
  · simp [gsBand, Set.indicator_of_notMem h]

theorem gs_parseval (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1 / 2) (x y : ℤ) :
    HasSum (fun i : ℤ => gsK W (x - i) * gsK W (y - i)) (gsK W (x - y)) := by
  have hh := fourierBasis.hasSum_inner_mul_inner (gsF W x) (gsF W y)
  simp_rw [← inner_conj_symm (gsF W x) (fourierBasis _),
    ← HilbertBasis.repr_apply_apply, gs_repr W hW hWh, gs_inner W hW hWh] at hh
  have hr := hh.mapL Complex.reCLM
  have hs : gsK W (y - x) = gsK W (x - y) := by rw [← neg_sub, gsK_even]
  simpa [hs, Complex.reCLM_apply, ← Complex.ofReal_mul, ← Complex.star_def] using hr

noncomputable def gsS {p : ℕ} (a b : Fin p → ℝ) (N : ℕ) : Finset ℤ :=
  (Finset.Icc (0 : ℤ) (N : ℤ)).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)

noncomputable def gsLo {p : ℕ} (a : Fin p → ℝ) (N : ℕ) (i : Fin p) : ℤ := ⌈a i * N⌉

noncomputable def gsEdge {p : ℕ} (l r : Fin p → ℤ) (j : Fin p × Bool) : ℤ :=
  if j.2 then r j.1 else l j.1

def gsIn (e : ℤ) (b : Bool) (u : ℕ) : ℤ := if b then e - 1 - u else e + u

def gsOut (e : ℤ) (b : Bool) (v : ℕ) : ℤ := gsIn e (!b) v

lemma gs_memS {p : ℕ} (a b : Fin p → ℝ) (N : ℕ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 1) (z : ℤ) :
    z ∈ gsS a b N ↔ ∃ i, gsLo a N i ≤ z ∧ z < gsLo b N i := by
  classical
  simp only [gsS, gsLo, Finset.mem_filter, Finset.mem_Icc, Int.ceil_le, Int.lt_ceil]
  constructor
  · exact And.right
  · rintro ⟨i, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, i, h1, h2⟩
    · exact_mod_cast (mul_nonneg (ha i) (Nat.cast_nonneg N)).trans h1
    · have hbN := mul_le_mul_of_nonneg_right (hb i) (Nat.cast_nonneg (α := ℝ) N)
      have hle : (z : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast hle


lemma gs_width {x y c : ℝ} {N : ℕ} (hc : 0 ≤ c) (hxy : 2 * c ≤ y - x) :
    2 * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℤ) ≤ (⌈y * (N : ℝ)⌉ : ℤ) - ⌈x * (N : ℝ)⌉ := by
  have hN := Nat.cast_nonneg (α := ℝ) N
  have h2 := mul_le_mul_of_nonneg_right hxy hN
  by_cases hf : ⌊c * (N : ℝ)⌋₊ = 0
  · simpa [hf, sub_nonneg] using Int.ceil_mono (show x * N ≤ y * N by
      linarith [mul_nonneg hc hN])
  · have h1 := Nat.floor_le (mul_nonneg hc hN)
    have h3 := Int.le_ceil (y * (N : ℝ))
    have h4 := Int.ceil_lt_add_one (x * (N : ℝ))
    apply (Int.cast_le (R := ℝ)).mp
    push_cast [Nat.cast_sub (show 1 ≤ ⌊c * (N : ℝ)⌋₊ by omega)]
    linarith

lemma gs_sep {p : ℕ} (l r : Fin p → ℤ) (h : ℕ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (j k : Fin p × Bool) (hne : j ≠ k) :
    2 * (h : ℤ) ≤ |gsEdge l r j - gsEdge l r k| := by
  obtain ⟨i,s⟩ := j
  obtain ⟨j,t⟩ := k
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hg i j hij
    have := hw i
    have := hw j
    cases s <;> cases t <;> simp [gsEdge, le_abs] <;> omega
  · cases s <;> cases t <;> simp_all [gsEdge, le_abs] <;> omega
  · have := hg j i hji
    have := hw i
    have := hw j
    cases s <;> cases t <;> simp [gsEdge, le_abs] <;> omega

lemma gs_in_mem {p : ℕ} (l r : Fin p → ℤ) (h : ℕ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (j : Fin p × Bool) (u : Fin h) :
    l j.1 ≤ gsIn (gsEdge l r j) j.2 u.val ∧ gsIn (gsEdge l r j) j.2 u.val < r j.1 := by
  have := u.isLt
  rcases j with ⟨j,b⟩
  have hj := hw j
  cases b <;> simp [gsIn, gsEdge] <;> omega

lemma gs_out_mem {p : ℕ} (l r : Fin p → ℤ) (h : ℕ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (j : Fin p × Bool) (v : Fin h) (i : Fin p) :
    ¬ (l i ≤ gsOut (gsEdge l r j) j.2 v.val ∧ gsOut (gsEdge l r j) j.2 v.val < r i) := by
  have := v.isLt
  obtain ⟨j,b⟩ := j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hg i j hij
    have := hw j
    cases b <;> simp [gsOut, gsIn, gsEdge] <;> omega
  · cases b <;> simp [gsOut, gsIn, gsEdge] <;> omega
  · have := hg j i hji
    have := hw j
    cases b <;> simp [gsOut, gsIn, gsEdge] <;> omega

lemma gs_inj {p h : ℕ} (l r : Fin p → ℤ) (f : Bool → Bool)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i) :
    Function.Injective (fun q : (Fin p × Bool) × Fin h =>
      gsIn (gsEdge l r q.1) (f q.1.2) q.2.val) := by
  rintro ⟨j,u⟩ ⟨k,v⟩ hh
  have hu := u.isLt
  have hv := v.isLt
  by_cases hj : j = k
  · subst k
    congr 1
    apply Fin.ext
    cases e : f j.2 <;> simp [e, gsIn] at hh <;> omega
  · have hh' := gs_sep l r h hw hg j k hj
    rw [le_abs] at hh'
    cases e : f j.2 <;> cases e' : f k.2 <;> simp [e, e', gsIn] at hh <;> omega

lemma gs_near {p h : ℕ} (l r : Fin p → ℤ) {x m : ℤ}
    (hx : ∃ i, l i ≤ x ∧ x < r i) (hm : ¬ ∃ i, l i ≤ m ∧ m < r i)
    (hd : |x - m| < (h : ℤ)) :
    ∃ (j : Fin p × Bool) (u v : Fin h),
      x = gsIn (gsEdge l r j) j.2 u.val ∧ m = gsOut (gsEdge l r j) j.2 v.val := by
  rcases hx with ⟨i, hl, hr⟩
  have hn : m < l i ∨ r i ≤ m := by
    by_contra! hh
    exact hm ⟨i,hh⟩
  have hab := abs_lt.mp hd
  rcases hn with hn | hn
  · refine ⟨(i,false), ⟨(x - l i).toNat, by omega⟩,
      ⟨(l i - 1 - m).toNat, by omega⟩, ?_, ?_⟩ <;>
      simp [gsIn, gsOut, gsEdge] <;> omega
  · refine ⟨(i,true), ⟨(r i - 1 - x).toNat, by omega⟩,
      ⟨(m - r i).toNat, by omega⟩, ?_, ?_⟩ <;>
      simp [gsIn, gsOut, gsEdge] <;> omega

lemma gs_window_entry (W : ℝ) (e : ℤ) (b : Bool) (u v : ℕ) :
    gsK W (gsIn e b u - gsOut e b v) = gsK W ((u : ℤ) + v + 1) := by
  cases b
  · congr 1
    simp [gsIn, gsOut]
    ring
  · rw [← gsK_even W ((u : ℤ) + v + 1)]
    congr 1
    simp [gsIn, gsOut]
    ring

lemma gs_gram (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1 / 2) (S : Finset ℤ) :
    let A : Matrix S S ℝ := fun x y => gsK W ((x : ℤ) - (y : ℤ))
    A - A * A = (fun (x y : S) => ∑' m : {z : ℤ // z ∉ S},
      gsK W ((x : ℤ) - m.val) * gsK W ((y : ℤ) - m.val)) := by
  dsimp only
  ext x y
  change gsK W (x.val - y.val) - (∑ i : S, gsK W (x.val - i.val) * gsK W (i.val - y.val)) = _
  have hs := gs_parseval W hW hWh x.val y.val
  have he := hs.summable.tsum_subtype_add_tsum_subtype_compl (↑S : Set ℤ)
  rw [hs.tsum_eq] at he
  change (∑' i : S, gsK W (x.val - i.val) * gsK W (y.val - i.val)) +
    (∑' m : {z : ℤ // z ∉ S}, gsK W (x.val - m.val) * gsK W (y.val - m.val)) = _ at he
  rw [tsum_fintype] at he
  have hm : (∑ i : S, gsK W (x.val - i.val) * gsK W (i.val - y.val)) =
      ∑ i : S, gsK W (x.val - i.val) * gsK W (y.val - i.val) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← gsK_even W (i.val - y.val), neg_sub]
  rw [hm, ← he, add_sub_cancel_left]

lemma gs_decay (W : ℝ) (d : ℤ) (hd : d ≠ 0) :
    gsK W d ^ 2 ≤ 1 / (|(d : ℝ)| ^ 2) := by
  have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have h1 : |gsK W d| ≤ 1 / |(d : ℝ)| := by
    rw [gsK, if_neg hd, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    apply (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])) (abs_nonneg (d : ℝ))]
  simpa [div_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma gs_tel (h : ℝ) (hh : 1 < h) :
    HasSum (fun m : ℕ => (h - 1 + m)⁻¹ - (h - 1 + (m + 1 : ℕ))⁻¹) (h - 1)⁻¹ := by
  have hn : ∀ m : ℕ, 0 ≤ (h - 1 + m)⁻¹ - (h - 1 + (m + 1 : ℕ))⁻¹ := by
    intro m
    apply sub_nonneg.mpr (inv_anti₀ ?_ ?_)
    · positivity
    · push_cast; linarith
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).mpr
  simp only [Finset.sum_range_sub', Nat.cast_zero, add_zero]
  have ht : Filter.Tendsto (fun m : ℕ => h - 1 + (m : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 (fun b =>
      (Filter.tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) (b - (h - 1))).mono
        (fun n hn => by change b - (h - 1) ≤ (n : ℝ) at hn; linarith))
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ht)

lemma gs_tail_nat (h : ℝ) (hh : 1 < h) :
    Summable (fun m : ℕ => 1 / (h + m) ^ 2) ∧
      (∑' m : ℕ, 1 / (h + m) ^ 2) ≤ (h - 1)⁻¹ := by
  have hs := gs_tel h hh
  have hle : ∀ m : ℕ, 1 / (h + m) ^ 2 ≤ (h - 1 + m)⁻¹ - (h - 1 + (m + 1 : ℕ))⁻¹ := by
    intro m
    push_cast
    have h0 : 0 < h - 1 + (m : ℝ) := by positivity
    have h1 : 0 < h + (m : ℝ) := by linarith
    rw [show h - 1 + ((m : ℝ) + 1) = h + m by ring]
    field_simp [h0.ne', h1.ne']
    nlinarith
  have hs' := hs.summable.of_nonneg_of_le (g := fun m : ℕ => 1 / (h + m) ^ 2)
    (fun _ => by positivity) hle
  exact ⟨hs', hs.tsum_eq ▸ hs'.tsum_mono hs.summable hle⟩

lemma gs_tail (W : ℝ) (h : ℕ) (hh : 2 ≤ h) (x : ℤ) :
    Summable (fun m : ℤ => if (h : ℤ) ≤ |x - m| then gsK W (x - m) ^ 2 else 0) ∧
      (∑' m : ℤ, if (h : ℤ) ≤ |x - m| then gsK W (x - m) ^ 2 else 0) ≤ 2 / ((h : ℝ) - 1) := by
  let f : ℕ → ℝ := fun n => if h ≤ n then gsK W n ^ 2 else 0
  have hf : Summable (fun n : ℕ => f (n + h)) := by
    apply (gs_tail_nat h (by exact_mod_cast (show 1 < h by omega))).1.of_nonneg_of_le
    · intro n; dsimp [f]; split <;> positivity
    · intro n
      have he : h ≤ n + h := by omega
      have hne : ((n + h : ℕ) : ℤ) ≠ 0 := by omega
      simpa [f, he, Nat.cast_add, add_comm (n : ℝ), abs_of_nonneg] using gs_decay W _ hne
  have hf' : Summable f := (summable_nat_add_iff h).mp hf
  have hsum : (∑' n : ℕ, f n) ≤ ((h : ℝ) - 1)⁻¹ := by
    rw [← hf'.sum_add_tsum_nat_add h]
    have h0 : ∑ n ∈ Finset.range h, f n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp [f, Nat.not_le_of_lt (Finset.mem_range.mp hn)]
    rw [h0, zero_add]
    apply le_trans (hf.tsum_mono (gs_tail_nat h (by exact_mod_cast (show 1 < h by omega))).1 ?_)
      (gs_tail_nat h (by exact_mod_cast (show 1 < h by omega))).2
    intro n
    have he : h ≤ n + h := by omega
    have hne : ((n + h : ℕ) : ℤ) ≠ 0 := by omega
    simpa [f, he, Nat.cast_add, add_comm (n : ℝ), abs_of_nonneg] using gs_decay W _ hne
  have hf0 : f 0 = 0 := by simp [f, show ¬ h ≤ 0 by omega]
  have hs : HasSum (fun d : ℤ => if (h : ℤ) ≤ |d| then gsK W d ^ 2 else 0)
      ((∑' n : ℕ, f n) + ∑' n : ℕ, f n) := by
    have ht : HasSum (fun n : ℕ => f (n + 1)) (∑' n : ℕ, f n) := by
      simpa [hf0] using (hasSum_nat_add_iff' 1).mpr hf'.hasSum
    apply (hf'.hasSum.int_rec ht).congr_fun
    intro d
    cases d with
    | ofNat n => simp [f, abs_of_nonneg]
    | negSucc n =>
      change _ = f (n + 1)
      have hn : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [hn, abs_neg, gsK_even]
      rw [abs_of_nonneg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℤ))]
      norm_cast
  let e : ℤ ≃ ℤ := { toFun := fun m => x - m, invFun := fun m => x - m,
                     left_inv := fun m => by dsimp; omega, right_inv := fun m => by dsimp; omega }
  have he := (e.hasSum_iff (f := fun d : ℤ => if (h : ℤ) ≤ |d| then gsK W d ^ 2 else 0)).mpr hs
  change HasSum (fun m : ℤ => if (h : ℤ) ≤ |x - m| then gsK W (x - m) ^ 2 else 0) _ at he
  refine ⟨he.summable, ?_⟩
  rw [he.tsum_eq, div_eq_mul_inv]
  linarith

lemma gs_sq_trace {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℝ) :
    (X * X.transpose).trace = ∑ i, ∑ j, X i j ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

lemma gs_one_bound (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1 / 2) {p : ℕ}
    (l r : Fin p → ℤ) (h : ℕ) (hh : 2 ≤ h) (S : Finset ℤ)
    (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i) :
    let A : Matrix S S ℝ := fun x y => gsK W ((x : ℤ) - (y : ℤ))
    let H : Matrix (Fin h) (Fin h) ℝ := fun u v => gsK W ((u : ℤ) + (v : ℤ) + 1)
    |(A - A * A).trace - 2 * (p : ℝ) * (H * H.transpose).trace| ≤
      (S.card : ℝ) * (2 / ((h : ℝ) - 1)) := by
  classical
  intro A H
  let T := {z : ℤ // z ∉ S}
  let R := S × T
  let U := (Fin p × Bool) × (Fin h × Fin h)
  let g : R → ℝ := fun q => gsK W (q.1.val - q.2.val) ^ 2
  let em : U ↪ R :=
    ⟨fun q =>
      (⟨gsIn (gsEdge l r q.1) q.1.2 q.2.1.val,
        (hmS _).mpr ⟨q.1.1, gs_in_mem l r h hw q.1 q.2.1⟩⟩,
       ⟨gsOut (gsEdge l r q.1) q.1.2 q.2.2.val, fun hz => by
        obtain ⟨i,hi⟩ := (hmS _).mp hz
        exact gs_out_mem l r h hw hg q.1 q.2.2 i hi⟩),
     by
       rintro ⟨j,u,v⟩ ⟨k,u',v'⟩ he
       have h₁ : (j,u) = (k,u') := gs_inj l r id hw hg (congrArg (fun q : R => q.1.val) he)
       have h₂ : (j,v) = (k,v') := gs_inj l r Bool.not hw hg
         (congrArg (fun q : R => q.2.val) he)
       simp_all⟩
  let s : Finset R := Finset.univ.map em
  let f : R → ℝ := fun q => if q ∈ s then 0 else g q
  let t : R → ℝ := fun q => if (h : ℤ) ≤ |q.1.val - q.2.val| then g q else 0
  have htrow (x : S) : Summable (fun m : T => t (x,m)) := (gs_tail W h hh x.val).1.subtype _
  have htrowle (x : S) : ∑' m : T, t (x,m) ≤ 2 / ((h : ℝ) - 1) := by
    refine le_trans (Summable.tsum_subtype_le _ (↑S : Set ℤ)ᶜ ?_
      (gs_tail W h hh x.val).1) (gs_tail W h hh x.val).2
    intro z
    split <;> positivity
  have ht : Summable t := (summable_prod_of_nonneg (show 0 ≤ t from fun q => by
    dsimp [t, g]; split <;> positivity)).2 ⟨htrow, Summable.of_finite⟩
  have hft : f ≤ t := by
    intro q
    by_cases hq : q ∈ s
    · simp only [f, hq, ite_true]; dsimp [t, g]; split <;> positivity
    · have hn : (h : ℤ) ≤ |q.1.val - q.2.val| := by
        by_contra! hd
        obtain ⟨j,u,v,hu,hv⟩ := gs_near (h := h) l r ((hmS _).mp q.1.property)
          (fun hm => q.2.property ((hmS _).mpr hm)) hd
        exact hq (Finset.mem_map.mpr ⟨(j,u,v), Finset.mem_univ _, by
          apply Prod.ext <;> apply Subtype.ext
          · exact hu.symm
          · exact hv.symm⟩)
      simp [f, t, hq, hn]
  have hf : Summable f := ht.of_nonneg_of_le (fun q => by dsimp [f, g]; split <;> positivity) hft
  have hgrow (x : S) : Summable (fun m : T => g (x,m)) := by
    simpa [g, pow_two, Function.comp_def, T] using (gs_parseval W hW hWh x.val x.val).summable.subtype (fun z => z ∉ S)
  have hg' : Summable g := (summable_prod_of_nonneg (show 0 ≤ g from fun q => by
    dsimp [g]; positivity)).2 ⟨hgrow, Summable.of_finite⟩
  have hA : (A - A * A).trace = ∑' q, g q := by
    rw [hg'.tsum_prod, tsum_fintype]
    have hA' : A - A * A = _ := gs_gram W hW hWh S
    rw [hA']
    change (∑ x : S, ∑' m : T, gsK W (x.val - m.val) * gsK W (x.val - m.val)) = _
    simp [g, pow_two]
  have hH : (∑ q ∈ s, g q) = 2 * (p : ℝ) * (H * H.transpose).trace := by
    rw [gs_sq_trace, Finset.sum_map]
    have hpoint : ∀ q : U, g (em q) = H q.2.1 q.2.2 ^ 2 := by
      intro q
      change gsK W (gsIn (gsEdge l r q.1) q.1.2 q.2.1.val -
        gsOut (gsEdge l r q.1) q.1.2 q.2.2.val) ^ 2 = _
      rw [gs_window_entry]
    simp_rw [hpoint]
    simp [U, Fintype.sum_prod_type, two_mul, Finset.mul_sum, add_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsplit : ∑' q, g q = (∑ q ∈ s, g q) + ∑' q, f q := by
    have he := hg'.tsum_subtype_add_tsum_subtype_compl (↑s : Set R)
    rw [tsum_subtype, tsum_subtype] at he
    have hfin : (∑' q, (↑s : Set R).indicator g q) = ∑ q ∈ s, g q := by
      rw [tsum_eq_sum (s := s) (fun q hq => Set.indicator_of_notMem hq _)]
      exact Finset.sum_congr rfl (fun q hq => Set.indicator_of_mem hq _)
    rw [hfin] at he
    have hfn : (↑s : Set R)ᶜ.indicator g = f := by
      funext q; by_cases hq : q ∈ s <;> simp [f, Set.indicator, hq]
    rw [hfn] at he
    exact he.symm
  rw [hA, hsplit, hH, add_sub_cancel_left, abs_of_nonneg]
  · refine (hf.tsum_mono ht hft).trans ?_
    rw [ht.tsum_prod, tsum_fintype]
    simpa [Fintype.card_coe] using Finset.sum_le_sum
      (s := Finset.univ) (fun (x : S) _ => htrowle x)
  · exact tsum_nonneg (fun q => by dsimp [f, g]; split <;> positivity)

theorem gs_main_one : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ η > 0, ∀ᶠ N : ℕ in Filter.atTop,
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  let h : ℕ := ⌊c * N⌋₊ - 1
  let H : Matrix (Fin h) (Fin h) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  |(A - A * A).trace - 2 * p * (H * H.transpose).trace| ≤ η * Real.log N := by
  intro W hW hWh p a b c hp hc ha hb hw hg η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (6 / c) 1 : ℝ)
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (8 / c / η)
  filter_upwards [Filter.eventually_ge_atTop N₀, hlog] with N hn hNlog
  have hnR : (N₀ : ℝ) ≤ N := by exact_mod_cast hn
  have hN : (1 : ℝ) ≤ N := (le_max_right _ _).trans (hN₀.trans hnR)
  have hcN : 6 ≤ c * (N : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_left _ _).trans (hN₀.trans hnR))
  let h := ⌊c * (N : ℝ)⌋₊ - 1
  have hfloor : 5 ≤ ⌊c * (N : ℝ)⌋₊ := by apply Nat.le_floor; norm_num; linarith
  have hge : 2 ≤ h := by dsimp [h]; omega
  have hhr : (c * (N : ℝ)) / 2 ≤ (h : ℝ) - 1 := by
    have hf := Nat.lt_floor_add_one (c * (N : ℝ))
    dsimp [h]
    rw [Nat.cast_sub (show 1 ≤ ⌊c * (N : ℝ)⌋₊ by omega)]
    norm_num
    linarith
  let S := gsS a b N
  have hcard : S.card ≤ N + 1 := by
    have hle := Finset.card_filter_le (s := Finset.Icc (0 : ℤ) (N : ℤ))
      (fun z => ∃ i, a i * (N : ℝ) ≤ z ∧ (z : ℝ) < b i * N)
    simpa [S, gsS, Int.card_Icc, ← Int.natCast_add] using hle
  have hbnd := gs_one_bound W hW.le hWh (gsLo a N) (gsLo b N) h hge S (gs_memS a b N ha hb)
    (fun i => gs_width hc.le (hw i)) (fun i j hij => gs_width hc.le (hg i j hij))
  dsimp only at hbnd
  dsimp only
  refine hbnd.trans ?_
  have hdiv : (0 : ℝ) < (h : ℝ) - 1 := lt_of_lt_of_le (by positivity) hhr
  have hcardR : (S.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hcard
  calc (S.card : ℝ) * (2 / ((h : ℝ) - 1))
      ≤ ((N : ℝ) + 1) * (2 / ((c * (N : ℝ)) / 2)) := by
        gcongr
    _ ≤ 8 / c := by
      have hpos : 0 < c * (N : ℝ) := by positivity
      field_simp
      nlinarith
    _ ≤ η * Real.log N := by
      exact (div_le_iff₀ hη).mp hNlog |>.trans_eq (mul_comm _ _)

noncomputable def gsEmbed {α β : Type*} (e : β ↪ α) : Matrix α β ℝ := by
  classical
  exact fun a b => if e b = a then 1 else 0

lemma gs_embed_orth {α β : Type*} [Fintype α] [DecidableEq β] (e : β ↪ α) :
    (gsEmbed e).transpose * gsEmbed e = 1 := by
  classical
  ext i j
  change (∑ x : α, (if e i = x then (1 : ℝ) else 0) *
      (if e j = x then 1 else 0)) = (1 : Matrix β β ℝ) i j
  rw [Finset.sum_eq_single (e i)]
  · simp [e.injective.eq_iff, Matrix.one_apply, eq_comm]
  · intro b hb hbi
    simp [Ne.symm hbi]
  · simp

lemma gs_sandwich_pow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : Matrix α β ℝ) (M : Matrix β β ℝ) (hP : P.transpose * P = 1) (n : ℕ) :
    ((P * M * P.transpose) ^ (n + 1)) = P * M ^ (n + 1) * P.transpose := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (P * M * P.transpose) (n + 1), ih, pow_succ M (n + 1)]
    calc _ = P * M ^ (n + 1) * (P.transpose * P) * M * P.transpose := by simp only [Matrix.mul_assoc]
         _ = _ := by simp [hP, Matrix.mul_assoc]

lemma gs_blocks {α β ι κ : Type*} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
    (u : (κ × ι) ↪ α) (v : (κ × ι) ↪ β) (H : Matrix κ κ ℝ) (n : ℕ) (hn : 1 ≤ n) :
    let B : Matrix (κ × ι) (κ × ι) ℝ := Matrix.blockDiagonal (fun _ : ι => H)
    let D := gsEmbed u * B * (gsEmbed v).transpose
    ((D * D.transpose) ^ n).trace = (Fintype.card ι : ℝ) * ((H * H.transpose) ^ n).trace := by
  classical
  intro B D
  let P := gsEmbed u
  let Q := gsEmbed v
  have hP : P.transpose * P = 1 := gs_embed_orth u
  have hQ : Q.transpose * Q = 1 := gs_embed_orth v
  have he : D * D.transpose = P * (B * B.transpose) * P.transpose := by
    change (P * B * Q.transpose) * (P * B * Q.transpose).transpose = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc _ = P * B * (Q.transpose * Q) * B.transpose * P.transpose := by simp only [Matrix.mul_assoc]
         _ = _ := by simp [hQ, Matrix.mul_assoc]
  rw [he, show n = n - 1 + 1 by omega, gs_sandwich_pow P _ hP]
  rw [Matrix.trace_mul_cycle, hP, one_mul]
  change ((Matrix.blockDiagonal (fun _ : ι => H) *
    (Matrix.blockDiagonal (fun _ : ι => H)).transpose) ^ (n - 1 + 1)).trace = _
  rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_pow, Matrix.trace_blockDiagonal]
  simp

-- ===================== general-n: window points, block matrices =====================

noncomputable def gsInJ {p : ℕ} (l r : Fin p → ℤ) (j : Fin p × Bool) (u : ℕ) : ℤ :=
  gsIn (gsEdge l r j) j.2 u

noncomputable def gsOutJ {p : ℕ} (l r : Fin p → ℤ) (j : Fin p × Bool) (v : ℕ) : ℤ :=
  gsOut (gsEdge l r j) j.2 v

lemma gs_inj_inJ {p h : ℕ} (l r : Fin p → ℤ) (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i) :
    Function.Injective (fun q : Fin h × (Fin p × Bool) => gsInJ l r q.2 q.1.val) :=
  (gs_inj l r id hw hg).comp (Equiv.prodComm (Fin h) (Fin p × Bool)).injective

lemma gs_inj_outJ {p h : ℕ} (l r : Fin p → ℤ) (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i) :
    Function.Injective (fun q : Fin h × (Fin p × Bool) => gsOutJ l r q.2 q.1.val) :=
  (gs_inj l r Bool.not hw hg).comp (Equiv.prodComm (Fin h) (Fin p × Bool)).injective

lemma gs_win {W : ℝ} {p : ℕ} (l r : Fin p → ℤ) (j : Fin p × Bool) (u v : ℕ) :
    gsK W (gsInJ l r j u - gsOutJ l r j v) = gsK W ((u : ℤ) + v + 1) :=
  gs_window_entry W (gsEdge l r j) j.2 u v

lemma gs_inJ_mem {p h : ℕ} (l r : Fin p → ℤ) (hh : ℕ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (S : Finset ℤ)
    (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i)
    (q : Fin h × (Fin p × Bool)) (u : Fin h) : gsInJ l r q.2 u.val ∈ S := by
  apply (hmS _).mpr
  exact ⟨(q.2).1, gs_in_mem l r h hw q.2 u⟩

lemma gs_outJ_notMem {p h : ℕ} (l r : Fin p → ℤ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i) (S : Finset ℤ)
    (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i)
    (q : Fin h × (Fin p × Bool)) : gsOutJ l r q.2 q.1.val ∉ S := by
  intro hz
  obtain ⟨i, hi⟩ := (hmS _).mp hz
  exact gs_out_mem l r h hw hg q.2 q.1 i hi

noncomputable def gsDv {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (q : Fin h × (Fin p × Bool)) (x : ℤ) : ℝ :=
  if ∃ u : Fin h, x = gsInJ l r q.2 u.val then gsK W (x - gsOutJ l r q.2 q.1.val) else 0

lemma gsDv_in {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (q : Fin h × (Fin p × Bool)) (u : Fin h) :
    gsDv l r W q (gsInJ l r q.2 u.val) = gsK W (gsInJ l r q.2 u.val - gsOutJ l r q.2 q.1.val) :=
  if_pos ⟨u, rfl⟩

lemma gsDv_of_not {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (q : Fin h × (Fin p × Bool)) (x : ℤ) (hx : ∀ u : Fin h, x ≠ gsInJ l r q.2 u.val) :
    gsDv l r W q x = 0 :=
  if_neg (fun ⟨u, hu⟩ => hx u hu)

noncomputable def gsOv {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (q : Fin h × (Fin p × Bool)) (x : ℤ) : ℝ :=
  gsK W (x - gsOutJ l r q.2 q.1.val) - gsDv l r W q x

lemma gsOv_in {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (q : Fin h × (Fin p × Bool)) (u : Fin h) :
    gsOv l r W q (gsInJ l r q.2 u.val) = 0 := by
  simp [gsOv, gsDv_in]

lemma gsDv_add_Ov {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (q : Fin h × (Fin p × Bool)) (x : ℤ) :
    gsDv l r W q x + gsOv l r W q x = gsK W (x - gsOutJ l r q.2 q.1.val) := by
  simp [gsOv]

lemma gsDv_abs_le {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (q : Fin h × (Fin p × Bool)) (x : ℤ) :
    |gsDv l r W q x| ≤ |gsK W (x - gsOutJ l r q.2 q.1.val)| := by
  by_cases hx : ∃ u : Fin h, x = gsInJ l r q.2 u.val
  · simp [gsDv, hx]
  · simp [gsDv, hx]

lemma gsOv_abs_le {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (q : Fin h × (Fin p × Bool)) (x : ℤ) :
    |gsOv l r W q x| ≤ |gsK W (x - gsOutJ l r q.2 q.1.val)| := by
  by_cases hx : ∃ u : Fin h, x = gsInJ l r q.2 u.val
  · obtain ⟨u, hu⟩ := hx
    subst hu
    simp [gsOv_in]
  · have h0 : gsDv l r W q x = 0 := gsDv_of_not l r W q x (fun u hu => hx ⟨u, hu⟩)
    simp [gsOv, h0]

noncomputable def gsDm (h : ℕ) {p : ℕ} (l r : Fin p → ℤ) (W : ℝ) (x m : ℤ) : ℝ :=
  ∑ q : Fin h × (Fin p × Bool), if gsOutJ l r q.2 q.1.val = m then gsDv l r W q x else 0

lemma gsDm_out {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (x : ℤ) (q : Fin h × (Fin p × Bool)) :
    gsDm h l r W x (gsOutJ l r q.2 q.1.val) = gsDv l r W q x := by
  classical
  show (∑ q' : Fin h × (Fin p × Bool),
        if gsOutJ l r q'.2 q'.1.val = gsOutJ l r q.2 q.1.val
        then gsDv l r W q' x else 0) = _
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro he
    exact hb (gs_inj_outJ l r hw hg he)
  · intro hq
    exact absurd (Finset.mem_univ q) hq

lemma gsDm_of_ne {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (x m : ℤ) (hm : ∀ q : Fin h × (Fin p × Bool), m ≠ gsOutJ l r q.2 q.1.val) :
    gsDm h l r W x m = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro q _
  rw [if_neg]
  intro he
  exact hm q he.symm

noncomputable def gsOm (h : ℕ) {p : ℕ} (l r : Fin p → ℤ) (W : ℝ) (S : Finset ℤ) (x m : ℤ) : ℝ :=
  if m ∈ S then (0 : ℝ) else gsK W (x - m) - gsDm h l r W x m

lemma gsOm_of_notMem {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ) (S : Finset ℤ) (x m : ℤ)
    (hm : m ∉ S) : gsOm h l r W S x m = gsK W (x - m) - gsDm h l r W x m := by
  simp [gsOm, hm]

lemma gsK_eq_Dm_add_Om {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ) (S : Finset ℤ) (x m : ℤ)
    (hm : m ∉ S) : gsK W (x - m) = gsDm h l r W x m + gsOm h l r W S x m := by
  simp [gsOm, hm]

lemma gsOm_abs_le {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (S : Finset ℤ) (x m : ℤ) : |gsOm h l r W S x m| ≤ |gsK W (x - m)| := by
  by_cases hm : m ∈ S
  · simp [gsOm, hm]
  · rw [gsOm_of_notMem l r W S x m hm]
    by_cases hx : ∃ q : Fin h × (Fin p × Bool), m = gsOutJ l r q.2 q.1.val
    · obtain ⟨q, rfl⟩ := hx
      rw [gsDm_out l r W hw hg]
      by_cases hy : ∃ u : Fin h, x = gsInJ l r q.2 u.val
      · obtain ⟨u, hu⟩ := hy
        subst hu
        rw [gsDv_in, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [gsDv_of_not l r W q x (fun u hu => hy ⟨u, hu⟩), sub_zero]
    · rw [gsDm_of_ne l r W hw hg x m (fun q hq => hx ⟨q, hq⟩), sub_zero]

-- matrices
noncomputable def gsBB (W : ℝ) (S : Finset ℤ) (x y : S) : ℝ :=
  ∑' m : {z : ℤ // z ∉ S}, gsK W ((x : ℤ) - m.val) * gsK W ((y : ℤ) - m.val)

noncomputable def gsCC (h : ℕ) {p : ℕ} (S : Finset ℤ) (l r : Fin p → ℤ) (W : ℝ) (x y : S) : ℝ :=
  ∑ q : Fin h × (Fin p × Bool), gsDv l r W q (x : ℤ) * gsDv l r W q (y : ℤ)

noncomputable def gsMM (h : ℕ) {p : ℕ} (S : Finset ℤ) (l r : Fin p → ℤ) (W : ℝ) (x y : S) : ℝ :=
  ∑ q : Fin h × (Fin p × Bool), gsDv l r W q (x : ℤ) * gsOv l r W q (y : ℤ)

noncomputable def gsNN (h : ℕ) {p : ℕ} (S : Finset ℤ) (l r : Fin p → ℤ) (W : ℝ) (x y : S) : ℝ :=
  ∑' m : {z : ℤ // z ∉ S}, gsOm h l r W S (x : ℤ) m.val * gsOm h l r W S (y : ℤ) m.val
lemma gsOm_out {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (S : Finset ℤ) (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i)
    (q : Fin h × (Fin p × Bool)) (y : ℤ) :
    gsOm h l r W S y (gsOutJ l r q.2 q.1.val) = gsOv l r W q y := by
  have hnm : gsOutJ l r q.2 q.1.val ∉ S := gs_outJ_notMem l r hw hg S hmS q
  rw [gsOm_of_notMem l r W S y (gsOutJ l r q.2 q.1.val) hnm, gsDm_out l r W hw hg]
  rfl

-- ===================== chunk 2: split identity and block trace =====================

lemma gsDm_sq_tsum {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (S : Finset ℤ) (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i)
    (x y : S) :
    (∑' m : {z : ℤ // z ∉ S}, gsDm h l r W (x : ℤ) m.val * gsDm h l r W (y : ℤ) m.val)
      = gsCC h S l r W x y := by
  classical
  let e : Fin h × (Fin p × Bool) ↪ {z : ℤ // z ∉ S} :=
    ⟨fun q => ⟨gsOutJ l r q.2 q.1.val, gs_outJ_notMem l r hw hg S hmS q⟩,
     fun q q' he => gs_inj_outJ l r hw hg (congrArg Subtype.val he)⟩
  have hsupp : ∀ (m : {z : ℤ // z ∉ S}), m ∉ Finset.map e Finset.univ →
      gsDm h l r W (x : ℤ) m.val * gsDm h l r W (y : ℤ) m.val = 0 := by
    intro m hm
    have hne : ∀ q : Fin h × (Fin p × Bool), m.val ≠ gsOutJ l r q.2 q.1.val := by
      intro q hq
      apply hm
      refine Finset.mem_map.mpr ⟨q, Finset.mem_univ _, ?_⟩
      exact Subtype.ext hq.symm
    rw [gsDm_of_ne l r W hw hg _ _ hne, zero_mul]
  rw [tsum_eq_sum (s := Finset.map e Finset.univ) hsupp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro q _
  show gsDm h l r W (x : ℤ) (gsOutJ l r q.2 q.1.val) *
      gsDm h l r W (y : ℤ) (gsOutJ l r q.2 q.1.val) = _
  rw [gsDm_out l r W hw hg, gsDm_out l r W hw hg]

lemma gsDm_Om_tsum {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (S : Finset ℤ) (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i)
    (x y : S) :
    (∑' m : {z : ℤ // z ∉ S}, gsDm h l r W (x : ℤ) m.val * gsOm h l r W S (y : ℤ) m.val)
      = gsMM h S l r W x y := by
  classical
  let e : Fin h × (Fin p × Bool) ↪ {z : ℤ // z ∉ S} :=
    ⟨fun q => ⟨gsOutJ l r q.2 q.1.val, gs_outJ_notMem l r hw hg S hmS q⟩,
     fun q q' he => gs_inj_outJ l r hw hg (congrArg Subtype.val he)⟩
  have hsupp : ∀ (m : {z : ℤ // z ∉ S}), m ∉ Finset.map e Finset.univ →
      gsDm h l r W (x : ℤ) m.val * gsOm h l r W S (y : ℤ) m.val = 0 := by
    intro m hm
    have hne : ∀ q : Fin h × (Fin p × Bool), m.val ≠ gsOutJ l r q.2 q.1.val := by
      intro q hq
      apply hm
      refine Finset.mem_map.mpr ⟨q, Finset.mem_univ _, ?_⟩
      exact Subtype.ext hq.symm
    rw [gsDm_of_ne l r W hw hg _ _ hne, zero_mul]
  rw [tsum_eq_sum (s := Finset.map e Finset.univ) hsupp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro q _
  show gsDm h l r W (x : ℤ) (gsOutJ l r q.2 q.1.val) *
      gsOm h l r W S (y : ℤ) (gsOutJ l r q.2 q.1.val) = _
  rw [gsDm_out l r W hw hg, gsOm_out l r W hw hg S hmS q]

lemma gsOm_Dm_tsum {p h : ℕ} (l r : Fin p → ℤ) (W : ℝ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (S : Finset ℤ) (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i)
    (x y : S) :
    (∑' m : {z : ℤ // z ∉ S}, gsOm h l r W S (x : ℤ) m.val * gsDm h l r W (y : ℤ) m.val)
      = gsMM h S l r W y x := by
  classical
  let e : Fin h × (Fin p × Bool) ↪ {z : ℤ // z ∉ S} :=
    ⟨fun q => ⟨gsOutJ l r q.2 q.1.val, gs_outJ_notMem l r hw hg S hmS q⟩,
     fun q q' he => gs_inj_outJ l r hw hg (congrArg Subtype.val he)⟩
  have hsupp : ∀ (m : {z : ℤ // z ∉ S}), m ∉ Finset.map e Finset.univ →
      gsOm h l r W S (x : ℤ) m.val * gsDm h l r W (y : ℤ) m.val = 0 := by
    intro m hm
    have hne : ∀ q : Fin h × (Fin p × Bool), m.val ≠ gsOutJ l r q.2 q.1.val := by
      intro q hq
      apply hm
      refine Finset.mem_map.mpr ⟨q, Finset.mem_univ _, ?_⟩
      exact Subtype.ext hq.symm
    rw [gsDm_of_ne l r W hw hg _ _ hne, mul_zero]
  rw [tsum_eq_sum (s := Finset.map e Finset.univ) hsupp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro q _
  show gsOm h l r W S (x : ℤ) (gsOutJ l r q.2 q.1.val) *
      gsDm h l r W (y : ℤ) (gsOutJ l r q.2 q.1.val) = _
  rw [gsDm_out l r W hw hg, gsOm_out l r W hw hg S hmS q]
  ring

lemma gs_split {p h : ℕ} (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1 / 2)
    (S : Finset ℤ) (l r : Fin p → ℤ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i) (x y : S) :
    gsBB W S x y = gsCC h S l r W x y + gsMM h S l r W x y + gsMM h S l r W y x
        + gsNN h S l r W x y := by
  classical
  set f1 : {z : ℤ // z ∉ S} → ℝ :=
    (fun m => gsDm h l r W (x : ℤ) m.val * gsDm h l r W (y : ℤ) m.val) with hf1
  set f2 : {z : ℤ // z ∉ S} → ℝ :=
    (fun m => gsDm h l r W (x : ℤ) m.val * gsOm h l r W S (y : ℤ) m.val) with hf2
  set f3 : {z : ℤ // z ∉ S} → ℝ :=
    (fun m => gsOm h l r W S (x : ℤ) m.val * gsDm h l r W (y : ℤ) m.val) with hf3
  set f4 : {z : ℤ // z ∉ S} → ℝ :=
    (fun m => gsOm h l r W S (x : ℤ) m.val * gsOm h l r W S (y : ℤ) m.val) with hf4
  have hpoint : ∀ m : {z : ℤ // z ∉ S},
      gsK W ((x : ℤ) - m.val) * gsK W ((y : ℤ) - m.val) = (f1 m + f2 m) + (f3 m + f4 m) := by
    intro m
    have hx : gsK W ((x : ℤ) - m.val) = gsDm h l r W (x : ℤ) m.val + gsOm h l r W S (x : ℤ) m.val :=
      gsK_eq_Dm_add_Om l r W S (x : ℤ) m.val m.2
    have hy : gsK W ((y : ℤ) - m.val) = gsDm h l r W (y : ℤ) m.val + gsOm h l r W S (y : ℤ) m.val :=
      gsK_eq_Dm_add_Om l r W S (y : ℤ) m.val m.2
    simp only [hf1, hf2, hf3, hf4]
    rw [hx, hy]
    ring
  let e : Fin h × (Fin p × Bool) ↪ {z : ℤ // z ∉ S} :=
    ⟨fun q => ⟨gsOutJ l r q.2 q.1.val, gs_outJ_notMem l r hw hg S hmS q⟩,
     fun q q' he => gs_inj_outJ l r hw hg (congrArg Subtype.val he)⟩
  have hdmsq : ∀ (z : ℤ) (m : {z : ℤ // z ∉ S}), m ∉ Finset.map e Finset.univ →
      gsDm h l r W z m.val = 0 := by
    intro z m hm
    have hne : ∀ q : Fin h × (Fin p × Bool), m.val ≠ gsOutJ l r q.2 q.1.val := by
      intro q hq
      apply hm
      refine Finset.mem_map.mpr ⟨q, Finset.mem_univ _, ?_⟩
      exact Subtype.ext hq.symm
    exact gsDm_of_ne l r W hw hg _ _ hne
  have hs1 : Summable f1 := by
    apply summable_of_ne_finset_zero (s := Finset.map e Finset.univ)
    intro m hm
    simp only [hf1]
    rw [hdmsq (x : ℤ) m hm, zero_mul]
  have hs2 : Summable f2 := by
    apply summable_of_ne_finset_zero (s := Finset.map e Finset.univ)
    intro m hm
    simp only [hf2]
    rw [hdmsq (x : ℤ) m hm, zero_mul]
  have hs3 : Summable f3 := by
    apply summable_of_ne_finset_zero (s := Finset.map e Finset.univ)
    intro m hm
    simp only [hf3]
    rw [hdmsq (y : ℤ) m hm, mul_zero]
  have hsq : Summable (fun m : {z : ℤ // z ∉ S} => gsK W ((x : ℤ) - m.val) ^ 2) := by
    refine Summable.congr ((gs_parseval W hW hWh (x : ℤ) (x : ℤ)).summable.subtype (fun z => z ∉ S)) ?_
    intro m
    simp [pow_two]
  have hsq' : Summable (fun m : {z : ℤ // z ∉ S} => gsK W ((y : ℤ) - m.val) ^ 2) := by
    refine Summable.congr ((gs_parseval W hW hWh (y : ℤ) (y : ℤ)).summable.subtype (fun z => z ∉ S)) ?_
    intro m
    simp [pow_two]
  have h4bound : ∀ m : {z : ℤ // z ∉ S},
      |f4 m| ≤ gsK W ((x : ℤ) - m.val) ^ 2 + gsK W ((y : ℤ) - m.val) ^ 2 := by
    intro m
    simp only [hf4]
    have h1 := gsOm_abs_le l r W hw hg S (x : ℤ) m.val
    have h2 := gsOm_abs_le l r W hw hg S (y : ℤ) m.val
    rw [abs_mul]
    have h4 := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
    have h5 : |gsK W ((x : ℤ) - m.val)| * |gsK W ((y : ℤ) - m.val)|
        ≤ gsK W ((x : ℤ) - m.val) ^ 2 + gsK W ((y : ℤ) - m.val) ^ 2 := by
      nlinarith [sq_nonneg (|gsK W ((x : ℤ) - m.val)| - |gsK W ((y : ℤ) - m.val)|),
        sq_abs (gsK W ((x : ℤ) - m.val)), sq_abs (gsK W ((y : ℤ) - m.val))]
    exact h4.trans h5
  have hs4 : Summable f4 := by
    have habs : Summable (fun m : {z : ℤ // z ∉ S} => |f4 m|) :=
      (hsq.add hsq').of_nonneg_of_le (fun m => abs_nonneg (f4 m)) h4bound
    exact Summable.of_abs habs
  have hsum : (∑' m : {z : ℤ // z ∉ S}, gsK W ((x : ℤ) - m.val) * gsK W ((y : ℤ) - m.val))
      = ∑' m, f1 m + ∑' m, f2 m + ∑' m, f3 m + ∑' m, f4 m := by
    have hkey : (∑' m : {z : ℤ // z ∉ S}, gsK W ((x : ℤ) - m.val) * gsK W ((y : ℤ) - m.val))
        = ∑' m, ((f1 m + f2 m) + (f3 m + f4 m)) :=
      tsum_congr (fun m => hpoint m)
    rw [hkey, Summable.tsum_add (hs1.add hs2) (hs3.add hs4),
        Summable.tsum_add hs1 hs2, Summable.tsum_add hs3 hs4]
    abel
  show (∑' m : {z : ℤ // z ∉ S}, gsK W ((x : ℤ) - m.val) * gsK W ((y : ℤ) - m.val)) = _
  rw [hsum]
  rw [gsDm_sq_tsum l r W hw hg S hmS x y, gsDm_Om_tsum l r W hw hg S hmS x y,
      gsOm_Dm_tsum l r W hw hg S hmS x y]
  rfl

-- block matrices
noncomputable def gsH0 (W : ℝ) (h : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
  fun u v => gsK W ((u : ℤ) + (v : ℤ) + 1)
-- ===================== chunk 3: block trace identity for general n =====================

noncomputable def gsD0 (h : ℕ) {p : ℕ} (S : Finset ℤ) (l r : Fin p → ℤ) (W : ℝ) :
    Matrix S (Fin h × (Fin p × Bool)) ℝ := fun x q => gsDv l r W q (x : ℤ)

noncomputable def gsCCM (h : ℕ) {p : ℕ} (S : Finset ℤ) (l r : Fin p → ℤ) (W : ℝ) :
    Matrix S S ℝ := gsCC h S l r W

lemma gsCC_eq {p h : ℕ} (S : Finset ℤ) (l r : Fin p → ℤ) (W : ℝ) :
    gsCCM h S l r W = gsD0 h S l r W * (gsD0 h S l r W).transpose := by
  classical
  ext x y
  simp only [gsCCM, gsCC, gsD0, Matrix.mul_apply, Matrix.transpose_apply]

lemma gsSum_support_in {p h : ℕ} (l r : Fin p → ℤ) (j : Fin p × Bool)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (S : Finset ℤ) (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i) (F : S → ℝ)
    (hF : ∀ x : S, (∀ u : Fin h, (x : ℤ) ≠ gsInJ l r j u.val) → F x = 0) :
    (∑ x : S, F x)
      = ∑ u : Fin h, F ⟨gsInJ l r j u.val, gs_inJ_mem l r h hw S hmS ⟨u, j⟩ u⟩ := by
  classical
  let g : Fin h ↪ S :=
    ⟨fun u => ⟨gsInJ l r j u.val, gs_inJ_mem l r h hw S hmS ⟨u, j⟩ u⟩,
     fun u u' he => by
       have h1 : gsInJ l r j u.val = gsInJ l r j u'.val := congrArg Subtype.val he
       have h2 : (u, j) = (u', j) := gs_inj_inJ l r hw hg h1
       exact congrArg Prod.fst h2⟩
  have hsub : (Finset.univ.filter (fun x : S => ∃ u : Fin h, (x : ℤ) = gsInJ l r j u.val))
      = Finset.univ.image g := by
    classical
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hx).2
      apply Finset.mem_image.mpr
      exact ⟨u, Finset.mem_univ _, Subtype.ext hu.symm⟩
    · intro hx
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ x, u, (congrArg Subtype.val hu).symm⟩
  have h1 : (∑ x : S, F x)
      = ∑ x ∈ Finset.univ.filter (fun x : S => ∃ u : Fin h, (x : ℤ) = gsInJ l r j u.val), F x := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset S)) (p := fun x : S => ∃ u : Fin h, (x : ℤ) = gsInJ l r j u.val)
      (fun x => F x)
    have hz : (∑ x ∈ Finset.univ.filter
        (fun x : S => ¬ ∃ u : Fin h, (x : ℤ) = gsInJ l r j u.val), F x) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hF x (fun u hu => hx ⟨u, hu⟩)
    rw [← hsplit, hz, add_zero]
  rw [h1, hsub, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u _
    rfl
  · intro u _ u' _ he
    exact g.injective he

lemma gsD0tD0 {p h : ℕ} (W : ℝ) (S : Finset ℤ) (l r : Fin p → ℤ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i) :
    (gsD0 h S l r W).transpose * gsD0 h S l r W
      = Matrix.blockDiagonal (fun _ : Fin p × Bool => gsH0 W h * (gsH0 W h).transpose) := by
  classical
  ext q q'
  rcases q with ⟨a, k⟩
  rcases q' with ⟨a', k'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gsD0]
  by_cases hj : k = k'
  · subst hj
    have hsupp : ∀ x : S, (∀ u : Fin h, (x : ℤ) ≠ gsInJ l r k u.val) →
        gsDv l r W (a, k) (x : ℤ) * gsDv l r W (a', k) (x : ℤ) = 0 := by
      intro x hx
      rw [gsDv_of_not l r W (a, k) (x : ℤ) hx, zero_mul]
    rw [gsSum_support_in l r k hw hg S hmS
      (fun x : S => gsDv l r W (a, k) (x : ℤ) * gsDv l r W (a', k) (x : ℤ)) hsupp]
    have hrew : (∑ u : Fin h,
          gsDv l r W (a, k) (gsInJ l r k u.val) * gsDv l r W (a', k) (gsInJ l r k u.val))
        = ∑ u : Fin h, gsK W ((u : ℤ) + a.val + 1) * gsK W ((u : ℤ) + a'.val + 1) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [gsDv_in l r W (a, k) u, gsDv_in l r W (a', k) u,
          gs_win l r k u.val a.val, gs_win l r k u.val a'.val]
    rw [hrew, Matrix.blockDiagonal_apply']
    simp only [if_pos rfl]
    have htr : ∀ (M : Matrix (Fin h) (Fin h) ℝ) (i j : Fin h), M.transpose i j = M j i :=
      fun _ _ _ => rfl
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro w _
    rw [htr, gsH0, gsH0]
    ring
  · have hz : ∀ x : S, gsDv l r W (a, k) (x : ℤ) * gsDv l r W (a', k') (x : ℤ) = 0 := by
      intro x
      by_cases hx : ∃ u : Fin h, (x : ℤ) = gsInJ l r k u.val
      · obtain ⟨u, hu⟩ := hx
        rw [hu]
        have hne : ∀ u' : Fin h, gsInJ l r k u.val ≠ gsInJ l r k' u'.val := by
          intro u' he
          have h2 : (u, k) = (u', k') := gs_inj_inJ l r hw hg he
          exact hj (congrArg Prod.snd h2)
        rw [gsDv_of_not l r W (a', k') (gsInJ l r k u.val) hne, mul_zero]
      · rw [gsDv_of_not l r W (a, k) (x : ℤ) (fun u hu => hx ⟨u, hu⟩), zero_mul]
    rw [Finset.sum_eq_zero (fun x _ => hz x), Matrix.blockDiagonal_apply']
    simp [hj]

lemma gs_pow_split {α : Type} [Fintype α] [DecidableEq α] {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : Matrix α κ ℝ) (k : ℕ) :
    ((A * A.transpose) ^ (k + 1)) = A * ((A.transpose * A) ^ k) * A.transpose := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (A * A.transpose) (k + 1), ih]
    have hr : A * ((A.transpose * A) ^ k) * A.transpose * (A * A.transpose)
        = A * (((A.transpose * A) ^ k) * (A.transpose * A)) * A.transpose := by
      simp only [Matrix.mul_assoc]
    rw [hr]
    conv_rhs => rw [pow_succ (A.transpose * A) k]

lemma gs_pow_trace {α : Type} [Fintype α] [DecidableEq α] {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : Matrix α κ ℝ) (k : ℕ) :
    ((A * A.transpose) ^ (k + 1)).trace = ((A.transpose * A) ^ (k + 1)).trace := by
  rw [gs_pow_split A k, Matrix.trace_mul_cycle]
  have h : A.transpose * A * (A.transpose * A) ^ k = (A.transpose * A) ^ (k + 1) := by
    rw [pow_succ']
  rw [h]

lemma gsCC_trace_pow {p h : ℕ} (W : ℝ) (S : Finset ℤ) (l r : Fin p → ℤ)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i) (n : ℕ) (hn : 1 ≤ n) :
    ((gsCCM h S l r W) ^ n).trace
      = (2 * (p : ℝ)) * ((gsH0 W h * (gsH0 W h).transpose) ^ n).trace := by
  classical
  have hn' : n = (n - 1) + 1 := by omega
  rw [hn', gsCC_eq S l r W, gs_pow_trace]
  have hD := gsD0tD0 W S l r hw hg hmS
  rw [hD, ← Matrix.blockDiagonal_pow, Matrix.trace_blockDiagonal]
  show (∑ i : Fin p × Bool, ((gsH0 W h * (gsH0 W h).transpose) ^ (n - 1 + 1)).trace) = _
  have hsum : (∑ i : Fin p × Bool, ((gsH0 W h * (gsH0 W h).transpose) ^ (n - 1 + 1)).trace)
      = (Fintype.card (Fin p × Bool) : ℝ) * ((gsH0 W h * (gsH0 W h).transpose) ^ (n - 1 + 1)).trace := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hcard : (Fintype.card (Fin p × Bool) : ℝ) = 2 * (p : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  rw [hsum, hcard]
lemma gs_int_sum' {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i, f i t) MeasureTheory.volume a b ∧
      (∫ t in a..b, ∑ i, f i t) = ∑ i, ∫ t in a..b, f i t := by
  classical
  have hstep : ∀ s : Finset ι,
      IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b ∧
        (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
    intro s
    induction s using Finset.induction with
    | empty =>
      constructor
      · simpa using (intervalIntegrable_const (E := ℝ) (μ := MeasureTheory.volume)
          (a := a) (b := b) (c := (0 : ℝ)))
      · simp
    | insert i s hi ih =>
      rcases ih with ⟨hI, hE⟩
      have hfun : (fun t : ℝ => ∑ j ∈ insert i s, f j t)
          = (fun t : ℝ => f i t + ∑ j ∈ s, f j t) := by
        funext t
        simp [Finset.sum_insert hi]
      constructor
      · rw [hfun]
        exact (hf i).add hI
      · rw [hfun, intervalIntegral.integral_add (hf i) hI, hE, Finset.sum_insert hi]
  simpa using hstep Finset.univ

lemma gs_int_sum {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i, f i t) = ∑ i, ∫ t in a..b, f i t :=
  (gs_int_sum' f a b hf).2

lemma gs_cos_scale (q : ℝ) (W : ℝ) (hq : q ≠ 0) :
    (∫ t in (-W : ℝ)..W, Real.cos (q * t))
      = q⁻¹ * (∫ x in (q * (-W))..(q * W), Real.cos x) := by
  have h := intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => Real.cos x)
    (a := -W) (b := W) hq
  simpa [smul_eq_mul] using h

lemma gsK_eq_cos (W : ℝ) (d : ℤ) :
    gsK W d = ∫ t in (-W : ℝ)..W, Real.cos (2 * Real.pi * (d : ℝ) * t) := by
  by_cases hd : d = 0
  · subst hd
    have hcos : ∀ t : ℝ, Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * t) = 1 := by
      intro t; simp
    rw [intervalIntegral.integral_congr (fun t _ => hcos t), intervalIntegral.integral_const]
    simp [gsK]
    try ring
  · set q : ℝ := 2 * Real.pi * (d : ℝ) with hqdef
    have hq : q ≠ 0 := by
      rw [hqdef]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hd)
    have hform : ∀ t : ℝ, Real.cos (q * t) = Real.cos (2 * Real.pi * (d : ℝ) * t) := by
      intro t; rw [hqdef]
    rw [← intervalIntegral.integral_congr (fun t _ => (hform t).symm)]
    rw [gs_cos_scale q W hq, integral_cos]
    have hsq : Real.sin (q * W) - Real.sin (q * (-W)) = 2 * Real.sin (q * W) := by
      rw [mul_neg, Real.sin_neg]; ring
    rw [hsq]
    rw [gsK, if_neg hd]
    have hne : (Real.pi * (d : ℝ)) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hd)
    rw [hqdef]
    field_simp [hne]
    try ring

lemma gs_cos_half (d : ℤ) :
    (∫ t in (-(1/2) : ℝ)..(1/2), Real.cos (2 * Real.pi * (d : ℝ) * t))
      = if d = 0 then (1 : ℝ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl]
    have hcos : ∀ t : ℝ, Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * t) = 1 := by
      intro t; simp
    rw [intervalIntegral.integral_congr (fun t _ => hcos t), intervalIntegral.integral_const]
    norm_num
  · rw [if_neg hd]
    set q : ℝ := 2 * Real.pi * (d : ℝ) with hqdef
    have hq : q ≠ 0 := by
      rw [hqdef]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hd)
    have hform : ∀ t : ℝ, Real.cos (q * t) = Real.cos (2 * Real.pi * (d : ℝ) * t) := by
      intro t; rw [hqdef]
    rw [← intervalIntegral.integral_congr (fun t _ => (hform t).symm)]
    have h1 : ∫ t in (-(1/2) : ℝ)..(1/2), Real.cos (q * t)
        = q⁻¹ * (∫ x in (q * (-(1/2)))..(q * (1/2)), Real.cos x) :=
      gs_cos_scale q (1/2) hq
    rw [h1, integral_cos]
    have hsin : Real.sin (q * (1/2)) - Real.sin (q * (-(1/2))) = 2 * Real.sin (q * (1/2)) := by
      rw [mul_neg, Real.sin_neg]; ring
    rw [hsin]
    have hpi : q * (1/2) = (d : ℝ) * Real.pi := by
      rw [hqdef]; ring
    rw [hpi, Real.sin_int_mul_pi]
    simp

lemma gs_quad_cos {ι : Type} [Fintype ι] (s : ι → ℤ) (u : ι → ℝ) (t : ℝ) :
    (∑ i : ι, ∑ j : ι, u i * u j * Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))
      = (∑ i, u i * Real.cos (2 * Real.pi * (s i : ℝ) * t)) ^ 2
        + (∑ i, u i * Real.sin (2 * Real.pi * (s i : ℝ) * t)) ^ 2 := by
  have hk : ∀ i j : ι, Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t)
      = Real.cos (2 * Real.pi * (s i : ℝ) * t) * Real.cos (2 * Real.pi * (s j : ℝ) * t)
        + Real.sin (2 * Real.pi * (s i : ℝ) * t) * Real.sin (2 * Real.pi * (s j : ℝ) * t) := by
    intro i j
    have h : (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t)
        = (2 * Real.pi * (s i : ℝ) * t) - (2 * Real.pi * (s j : ℝ) * t) := by
      push_cast
      ring
    rw [h, Real.cos_sub]
  have hsplit : ∀ i j : ι,
      u i * u j * (Real.cos (2 * Real.pi * (s i : ℝ) * t) * Real.cos (2 * Real.pi * (s j : ℝ) * t)
        + Real.sin (2 * Real.pi * (s i : ℝ) * t) * Real.sin (2 * Real.pi * (s j : ℝ) * t))
      = (u i * Real.cos (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.cos (2 * Real.pi * (s j : ℝ) * t))
        + (u i * Real.sin (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.sin (2 * Real.pi * (s j : ℝ) * t)) := by
    intro i j
    ring
  have hA : (∑ i, ∑ j, u i * u j * Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))
      = ∑ i, ∑ j, ((u i * Real.cos (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.cos (2 * Real.pi * (s j : ℝ) * t))
          + (u i * Real.sin (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.sin (2 * Real.pi * (s j : ℝ) * t))) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hk i j, hsplit i j]
  have hB0 : (∑ i, ∑ j, ((u i * Real.cos (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.cos (2 * Real.pi * (s j : ℝ) * t))
          + (u i * Real.sin (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.sin (2 * Real.pi * (s j : ℝ) * t))))
      = ∑ i, ((∑ j, (u i * Real.cos (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.cos (2 * Real.pi * (s j : ℝ) * t)))
        + (∑ j, (u i * Real.sin (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.sin (2 * Real.pi * (s j : ℝ) * t)))) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_add_distrib
  have hB : (∑ i, ∑ j, ((u i * Real.cos (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.cos (2 * Real.pi * (s j : ℝ) * t))
          + (u i * Real.sin (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.sin (2 * Real.pi * (s j : ℝ) * t))))
      = (∑ i, ∑ j, (u i * Real.cos (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.cos (2 * Real.pi * (s j : ℝ) * t)))
        + (∑ i, ∑ j, (u i * Real.sin (2 * Real.pi * (s i : ℝ) * t)) * (u j * Real.sin (2 * Real.pi * (s j : ℝ) * t))) :=
    hB0.trans Finset.sum_add_distrib
  rw [hA, hB]
  rw [(Finset.sum_mul_sum Finset.univ Finset.univ
      (fun i => u i * Real.cos (2 * Real.pi * (s i : ℝ) * t))
      (fun j => u j * Real.cos (2 * Real.pi * (s j : ℝ) * t))).symm,
    (Finset.sum_mul_sum Finset.univ Finset.univ
      (fun i => u i * Real.sin (2 * Real.pi * (s i : ℝ) * t))
      (fun j => u j * Real.sin (2 * Real.pi * (s j : ℝ) * t))).symm]
  ring

lemma gs_quad_form {ι : Type} [Fintype ι] (s : ι → ℤ) (hs : Function.Injective s) (u : ι → ℝ)
    (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1/2) :
    0 ≤ ∑ i, ∑ j, u i * u j * gsK W (s i - s j) ∧
      ∑ i, ∑ j, u i * u j * gsK W (s i - s j) ≤ ∑ i, u i ^ 2 := by
  classical
  set F : ℝ → ℝ := (fun t => (∑ i, u i * Real.cos (2 * Real.pi * (s i : ℝ) * t)) ^ 2
      + (∑ i, u i * Real.sin (2 * Real.pi * (s i : ℝ) * t)) ^ 2) with hF
  have hpull : ∀ (a b : ℝ) (g : ι → ι → ℝ → ℝ)
      (hg : ∀ i j, IntervalIntegrable (g i j) MeasureTheory.volume a b),
      (∑ i, ∑ j, ∫ t in a..b, g i j t) = ∫ t in a..b, ∑ i, ∑ j, g i j t := by
    intro a b g hg
    have h1 : (∑ i, ∑ j, ∫ t in a..b, g i j t) = ∑ i, ∫ t in a..b, ∑ j, g i j t := by
      apply Finset.sum_congr rfl
      intro i _
      exact (gs_int_sum (fun j t => g i j t) a b (hg i)).symm
    have h2 : (∑ i, ∫ t in a..b, ∑ j, g i j t) = ∫ t in a..b, ∑ i, ∑ j, g i j t :=
      (gs_int_sum (fun i t => ∑ j, g i j t) a b
        (fun i => (gs_int_sum' (fun j t => g i j t) a b (hg i)).1)).symm
    rw [h1, h2]
  have hcosint : (∫ t in (-W : ℝ)..W,
      ∑ i : ι, ∑ j : ι, u i * u j * Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))
      = (∑ i, ∑ j, u i * u j * gsK W (s i - s j)) := by
    have hs1 : (∑ i, ∑ j, u i * u j * gsK W (s i - s j))
        = ∑ i, ∑ j, u i * u j * ∫ t in (-W : ℝ)..W,
            Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [gsK_eq_cos W (s i - s j)]
    have hs2 : (∑ i, ∑ j, u i * u j * ∫ t in (-W : ℝ)..W,
          Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))
        = ∑ i, ∑ j, ∫ t in (-W : ℝ)..W,
            u i * u j * Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (intervalIntegral.integral_const_mul (u i * u j)
        (fun t => Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))).symm
    exact (hpull (-W) W
      (fun (i : ι) (j : ι) (t : ℝ) => u i * u j * Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))
      (fun i j => Continuous.intervalIntegrable (by continuity) (-W) W)).symm.trans
        (hs2.symm.trans hs1.symm)
  have hsum : (∑ i, ∑ j, u i * u j * gsK W (s i - s j)) = ∫ t in (-W : ℝ)..W, F t := by
    rw [← hcosint]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hF]
    exact gs_quad_cos s u t
  have hcosinth : (∫ t in (-(1/2) : ℝ)..(1/2),
      ∑ i : ι, ∑ j : ι, u i * u j * Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))
      = ∑ i, ∑ j, u i * u j *
          (if s i = s j then (1 : ℝ) else 0) := by
    have hs1 : (∑ i, ∑ j, u i * u j * (if s i = s j then (1 : ℝ) else 0))
        = ∑ i, ∑ j, u i * u j * ∫ t in (-(1/2) : ℝ)..(1/2),
            Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [gs_cos_half (s i - s j)]
      by_cases h : s i = s j
      · rw [if_pos h, if_pos (show s i - s j = (0 : ℤ) from sub_eq_zero.mpr h)]
      · rw [if_neg h, if_neg (show ¬ s i - s j = (0 : ℤ) from fun he => h (sub_eq_zero.mp he))]
    have hs2 : (∑ i, ∑ j, u i * u j * ∫ t in (-(1/2) : ℝ)..(1/2),
          Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))
        = ∑ i, ∑ j, ∫ t in (-(1/2) : ℝ)..(1/2),
            u i * u j * Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (intervalIntegral.integral_const_mul (u i * u j)
        (fun t => Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))).symm
    exact (hpull (-(1/2)) (1/2)
      (fun (i : ι) (j : ι) (t : ℝ) => u i * u j * Real.cos (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * t))
      (fun i j => Continuous.intervalIntegrable (by continuity) (-(1/2)) (1/2))).symm.trans
        (hs2.symm.trans hs1.symm)
  have hsum2 : (∑ i, u i ^ 2) = ∫ t in (-(1/2) : ℝ)..(1/2), F t := by
    have h0 : (∑ i, u i ^ 2) = ∑ i, ∑ j, u i * u j * (if s i = s j then (1 : ℝ) else 0) := by
      have hz : (∑ i, ∑ j, u i * u j * (if s i = s j then (1 : ℝ) else 0)) = ∑ i, u i * u i := by
        apply Finset.sum_congr rfl
        intro i _
        have hsub : ∑ j, u i * u j * (if s i = s j then (1 : ℝ) else 0)
            = ∑ j, (if s i = s j then u i * u j else (0 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : s i = s j <;> simp [h]
        have hj : ∀ j : ι, (if s i = s j then u i * u j else (0 : ℝ))
            = if j = i then u i * u i else 0 := by
          intro j
          by_cases h : j = i
          · subst h; simp
          · have hne : s i ≠ s j := fun he => h (hs he.symm)
            simp [h, hne]
        rw [hsub, Finset.sum_congr rfl (fun j _ => hj j)]
        have he : (∑ j : ι, (if j = i then u i * u i else (0 : ℝ))) = u i * u i := by
          rw [Finset.sum_ite_eq' Finset.univ i]
          simp
        rw [he]
      rw [hz]
      exact Finset.sum_congr rfl (fun i _ => sq (u i))
    have hkey : (∑ i, ∑ j, u i * u j * (if s i = s j then (1 : ℝ) else 0))
        = ∫ t in (-(1/2) : ℝ)..(1/2), F t := by
      rw [← hcosinth]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [hF]
      exact gs_quad_cos s u t
    rw [h0, hkey]
  have hF0 : ∀ t : ℝ, 0 ≤ F t := by
    intro t
    simp only [hF]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hFI : IntervalIntegrable F MeasureTheory.volume (-(1/2)) (1/2) := by
    have hc : Continuous F := by
      rw [hF]
      continuity
    exact Continuous.intervalIntegrable hc (-(1/2)) (1/2)
  have hmono : (∫ t in (-W : ℝ)..W, F t) ≤ ∫ t in (-(1/2) : ℝ)..(1/2), F t := by
    refine intervalIntegral.integral_mono_interval (c := -(1/2)) (d := 1/2) ?_ ?_ ?_ ?_ hFI
    · linarith
    · linarith
    · linarith
    · exact Filter.Eventually.of_forall (fun t => hF0 t)
  constructor
  · rw [hsum]
    exact intervalIntegral.integral_nonneg (by linarith) (fun u _ => hF0 u)
  · rw [hsum, hsum2]
    exact hmono

-- ============ tsum swap ============
lemma gs_tsum_swap {ι : Type} [Fintype ι] {κ : Type} (f : ι → κ → ℝ)
    (hf : ∀ i, Summable (f i)) (hff : Summable (Function.uncurry f)) :
    (∑ i, ∑' k, f i k) = ∑' k, ∑ i, f i k := by
  have h1 : (∑ i, ∑' k, f i k) = ∑' i, ∑' k, f i k := (tsum_fintype (fun i => ∑' k, f i k)).symm
  have h2 : (∑' i : ι, ∑' k : κ, f i k) = ∑' k : κ, ∑' i : ι, f i k :=
    (Summable.tsum_comm' hff hf (fun (k : κ) => Summable.of_finite)).symm
  rw [h1, h2]
  congr 1
  funext k
  exact tsum_fintype _

lemma gs_tsum_nonneg_le {κ : Type} (g : κ → ℝ) (hg : ∀ k, 0 ≤ g k) (hs : Summable g)
    (s : Finset κ) : (∑ k ∈ s, g k) ≤ ∑' k, g k :=
  Summable.sum_le_tsum s (fun i _ => hg i) hs

-- ============ Parseval shift ============
lemma gs_parseval_shift (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1/2) (a b : ℤ) :
    (∑' w : ℤ, gsK W (a + w) * gsK W (b + w)) = gsK W (a - b) := by
  have hp := gs_parseval W hW hWh (-a) (-b)
  have hconj : ∀ w : ℤ, gsK W ((-a : ℤ) - w) * gsK W ((-b : ℤ) - w)
      = gsK W (a + w) * gsK W (b + w) := by
    intro w
    have e1 : ((-a : ℤ) - w) = -(a + w) := by omega
    have e2 : ((-b : ℤ) - w) = -(b + w) := by omega
    rw [e1, e2, gsK_even, gsK_even]
  have hc : HasSum (fun w : ℤ => gsK W (a + w) * gsK W (b + w)) (gsK W ((-a : ℤ) - (-b))) :=
    hp.congr_fun (fun w => (hconj w).symm)
  have hlim : gsK W ((-a : ℤ) - (-b)) = gsK W (a - b) := by
    have : ((-a : ℤ) - (-b)) = -(a - b) := by omega
    rw [this, gsK_even]
  rw [hlim] at hc
  exact hc.tsum_eq



lemma gs_sum_image_le_tsum {ι κ : Type} [Fintype ι] (e : ι ↪ κ) (f : κ → ℝ)
    (hf : Summable f) (h0 : ∀ x, 0 ≤ f x) : (∑ i, f (e i)) ≤ ∑' x, f x := by
  classical
  rw [← Finset.sum_map]
  exact hf.sum_le_tsum _ (fun j _ => h0 j)

lemma gs_finite_cross {ι κ : Type} [Fintype ι] [Fintype κ]
    (W : ℝ) (hw : 0 ≤ W) (hw' : W < 1 / 2) (s : ι ↪ ℤ) (t : κ ↪ ℤ) (u : ι → ℝ) :
    (∑ j, (∑ i, gsK W (s i - t j) * u i) ^ 2) ≤ ∑ i, u i ^ 2 := by
  classical
  let f (z : ℤ) := (∑ i, gsK W (s i - z) * u i) ^ 2
  have hf : HasSum f (∑ i, ∑ j, u i * u j * gsK W (s i - s j)) := by
    have hs (i j : ι) : HasSum (fun z : ℤ => u i * u j * (gsK W (s i - z) * gsK W (s j - z)))
        (u i * u j * gsK W (s i - s j)) := HasSum.mul_left _ (gs_parseval W hw hw' (s i) (s j))
    have H := hasSum_sum (s := (Finset.univ : Finset ι)) (fun i _ =>
      hasSum_sum (s := (Finset.univ : Finset ι)) (fun j _ => hs i j))
    refine H.congr_fun (fun z => ?_)
    dsimp only [f]
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ ≤ ∑' z, f z := gs_sum_image_le_tsum t f hf.summable (fun _ => sq_nonneg _)
    _ = _ := hf.tsum_eq
    _ ≤ _ := (gs_quad_form s s.injective u W hw hw').2

lemma gs_D0_form {p h : ℕ} (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1 / 2)
    (S : Finset ℤ) (l r : Fin p → ℤ) (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i)
    (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i) (v : S → ℝ) :
    (∑ q : Fin h × (Fin p × Bool), (∑ x : S, gsDv l r W q (x : ℤ) * v x) ^ 2)
      ≤ ∑ x, v x ^ 2 := by
  classical
  let s (j : Fin p × Bool) (u : Fin h) : S :=
    ⟨gsInJ l r j u.val, gs_inJ_mem l r h hw S hmS (u, j) u⟩
  let e : Fin h × (Fin p × Bool) ↪ S :=
    ⟨fun q => s q.2 q.1, fun _ _ he => gs_inj_inJ l r hw hg (congrArg Subtype.val he)⟩
  have hinner (q : Fin h × (Fin p × Bool)) :
      (∑ x : S, gsDv l r W q (x : ℤ) * v x) =
        ∑ u : Fin h, gsK W ((s q.2 u : ℤ) - gsOutJ l r q.2 q.1.val) * v (s q.2 u) := by
    rw [gsSum_support_in l r q.2 hw hg S hmS _ (fun x hx => by rw [gsDv_of_not l r W q x hx, zero_mul])]
    simp only [gsDv_in, s]
  have hpart (j : Fin p × Bool) :
      (∑ w : Fin h, (∑ u : Fin h, gsK W ((s j u : ℤ) - gsOutJ l r j w.val) * v (s j u)) ^ 2)
        ≤ ∑ u : Fin h, v (s j u) ^ 2 := by
    let a : Fin h ↪ ℤ := ⟨fun u => (s j u : ℤ), fun u u' he =>
      congrArg Prod.fst (gs_inj_inJ l r hw hg (a₁ := (u,j)) (a₂ := (u',j)) he)⟩
    let b : Fin h ↪ ℤ := ⟨fun w => gsOutJ l r j w.val, fun w w' he =>
      congrArg Prod.fst (gs_inj_outJ l r hw hg (a₁ := (w,j)) (a₂ := (w',j)) he)⟩
    exact gs_finite_cross W hW hWh a b (fun u => v (s j u))
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j _ => hpart j)).trans ?_
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun q : Fin h × (Fin p × Bool) => v (s q.2 q.1) ^ 2)]
  exact gs_sum_image_le_tsum e (fun x => v x ^ 2) Summable.of_finite (fun _ => sq_nonneg _) |>.trans_eq (tsum_fintype _)


lemma gs_reindex_trace_pow {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) (M : Matrix ι ι ℝ) (n : ℕ) :
    ((M.submatrix e e) ^ n).trace = (M ^ n).trace := by
  change ((Matrix.reindexAlgEquiv ℝ ℝ e.symm M) ^ n).trace = _
  rw [← map_pow]
  exact e.sum_comp (fun i => (M ^ n) i i)

lemma gs_cyc_finite {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (X D : Matrix ι κ ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hX : ∀ v : ι → ℝ, (∑ j, (∑ i, X i j * v i) ^ 2) ≤ ∑ i, v i ^ 2)
    (hD : ∀ v : ι → ℝ, (∑ j, (∑ i, D i j * v i) ^ 2) ≤ ∑ i, v i ^ 2) :
    |((X * X.transpose) ^ n).trace - ((D * D.transpose) ^ n).trace| ≤
      (n : ℝ) * Real.sqrt (∑ i, ∑ j, (X i j - D i j) ^ 2) *
        (Real.sqrt (∑ i, ∑ j, X i j ^ 2) + Real.sqrt (∑ i, ∑ j, D i j ^ 2)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  have form (Y : Matrix ι κ ℝ)
      (hY : ∀ v : ι → ℝ, (∑ j, (∑ i, Y i j * v i) ^ 2) ≤ ∑ i, v i ^ 2)
      (v : Fin (Fintype.card ι) → ℝ) :
      v ⬝ᵥ (Y.submatrix e f * (Y.submatrix e f).transpose).mulVec v ≤ v ⬝ᵥ v := by
    rw [SphereLib.Internal.Interval.GramCycleTraceBound.gs_gram, SphereLib.Internal.Interval.GramCycleTraceBound.gs_dot]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply]
    let w := fun i => v (e.symm i)
    have hv (i) : v i = w (e i) := by simp [w]
    simp_rw [hv]
    simp_rw [show ∀ k, (∑ i, Y (e i) (f k) * w (e i)) = ∑ i, Y i (f k) * w i from
      fun k => e.sum_comp (fun i => Y i (f k) * w i)]
    rw [f.sum_comp (fun k => (∑ i, Y i k * w i) ^ 2), e.sum_comp (fun i => w i ^ 2)]
    exact hY w
  have H := SphereLib.Internal.Interval.GramCycleTraceBound.main _ _ n
    (X.submatrix e f) (D.submatrix e f) hn (form X hX) (form D hD)
  simp only [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, gs_reindex_trace_pow,
    Matrix.submatrix_apply] at H
  have hs (F : ι → κ → ℝ) : (∑ i, ∑ j, F (e i) (f j)) = ∑ i, ∑ j, F i j := by
    calc
      _ = ∑ i, ∑ j, F (e i) j := Finset.sum_congr rfl (fun i _ => f.sum_comp (F (e i)))
      _ = _ := e.sum_comp (fun i => ∑ j, F i j)
  rw [hs (fun i j => (X i j - D i j) ^ 2), hs (fun i j => X i j ^ 2),
    hs (fun i j => D i j ^ 2)] at H
  exact H

noncomputable def gsGramInf {ι κ : Type} (X : ι → κ → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∑' k, X i k * X j k

lemma gs_gram_tendsto {ι κ : Type} [Fintype ι] (X : ι → κ → ℝ)
    (hX : ∀ i j, Summable (fun k => X i k * X j k)) :
    Filter.Tendsto (fun T : Finset κ =>
      let F : Matrix ι T ℝ := fun i k => X i k.val
      F * F.transpose)
      Filter.atTop (nhds (gsGramInf X)) := by
  classical
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (hX i j).hasSum
  change Filter.Tendsto (fun T : Finset κ => ∑ k ∈ T, X i k * X j k) Filter.atTop
    (nhds (∑' k, X i k * X j k)) at h
  convert h using 1 <;> try rfl
  funext T
  change (∑ k : T, X i k.val * X j k.val) = _
  exact Finset.sum_coe_sort T (fun k => X i k * X j k)

lemma gs_tracepow_tendsto {α ι : Type} [Fintype ι] [DecidableEq ι] {l : Filter α}
    {A : α → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} (h : Filter.Tendsto A l (nhds B)) (n : ℕ) :
    Filter.Tendsto (fun a => ((A a) ^ n).trace) l (nhds (B ^ n).trace) := by
  have hmul {F G : α → Matrix ι ι ℝ} {P Q : Matrix ι ι ℝ}
      (hF : Filter.Tendsto F l (nhds P)) (hG : Filter.Tendsto G l (nhds Q)) :
      Filter.Tendsto (fun a => F a * G a) l (nhds (P * Q)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ (fun k _ =>
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF i)) k).mul
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG k)) j))
  have hpow : ∀ m : ℕ, Filter.Tendsto (fun a => (A a) ^ m) l (nhds (B ^ m)) := by
    intro m
    induction m with
    | zero => simpa only [pow_zero] using (tendsto_const_nhds :
        Filter.Tendsto (fun _ : α => (1 : Matrix ι ι ℝ)) l (nhds 1))
    | succ m ih => simpa only [pow_succ] using hmul ih h
  exact tendsto_finsetSum _ (fun i _ => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hpow n) i)) i)

lemma gs_cyc_limit {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (X D : ι → κ → ℝ) (n : ℕ) (hn : 1 ≤ n) (bX bD bE : ℝ)
    (hX : ∀ i j, Summable (fun k => X i k * X j k))
    (hD : ∀ i j, Summable (fun k => D i k * D j k))
    (hXc : ∀ (T : Finset κ) (v : ι → ℝ),
      (∑ k ∈ T, (∑ i, X i k * v i) ^ 2) ≤ ∑ i, v i ^ 2)
    (hDc : ∀ (T : Finset κ) (v : ι → ℝ),
      (∑ k ∈ T, (∑ i, D i k * v i) ^ 2) ≤ ∑ i, v i ^ 2)
    (hXb : ∀ T : Finset κ, (∑ i, ∑ k ∈ T, X i k ^ 2) ≤ bX)
    (hDb : ∀ T : Finset κ, (∑ i, ∑ k ∈ T, D i k ^ 2) ≤ bD)
    (hEb : ∀ T : Finset κ, (∑ i, ∑ k ∈ T, (X i k - D i k) ^ 2) ≤ bE) :
    |((gsGramInf X) ^ n).trace - ((gsGramInf D) ^ n).trace| ≤
      (n : ℝ) * Real.sqrt bE * (Real.sqrt bX + Real.sqrt bD) := by
  classical
  have hlim := ((gs_tracepow_tendsto (gs_gram_tendsto X hX) n).sub
    (gs_tracepow_tendsto (gs_gram_tendsto D hD) n)).abs
  apply le_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro T
  let XT : Matrix ι T ℝ := fun i k => X i k.val
  let DT : Matrix ι T ℝ := fun i k => D i k.val
  change |((XT * XT.transpose) ^ n).trace - ((DT * DT.transpose) ^ n).trace| ≤ _
  refine (gs_cyc_finite XT DT n hn ?_ ?_).trans ?_
  · intro v
    change (∑ k : T, (∑ i, X i k.val * v i) ^ 2) ≤ _
    rw [Finset.sum_coe_sort T (fun k => (∑ i, X i k * v i) ^ 2)]
    exact hXc T v
  · intro v
    change (∑ k : T, (∑ i, D i k.val * v i) ^ 2) ≤ _
    rw [Finset.sum_coe_sort T (fun k => (∑ i, D i k * v i) ^ 2)]
    exact hDc T v
  · have h1 (i : ι) := Finset.sum_coe_sort T (fun k => (X i k - D i k) ^ 2)
    have h2 (i : ι) := Finset.sum_coe_sort T (fun k => X i k ^ 2)
    have h3 (i : ι) := Finset.sum_coe_sort T (fun k => D i k ^ 2)
    simp only [XT, DT]
    simp_rw [h1, h2, h3]
    gcongr <;> first | exact hEb T | exact hXb T | exact hDb T


lemma gs_inv_sq_row (u v : ℕ) :
    1 / ((u : ℝ) + v + 1) ^ 2 ≤
      2 * (((u : ℝ) + v + 1)⁻¹ - ((u : ℝ) + (v + 1 : ℕ) + 1)⁻¹) := by
  have h : 0 < (u : ℝ) + v + 1 := by positivity
  have h' : 0 < (u : ℝ) + (v + 1 : ℕ) + 1 := by positivity
  push_cast at h' ⊢
  field_simp [h.ne', h'.ne']
  nlinarith

lemma gs_hankel_trace_bound (W : ℝ) (h : ℕ) :
    (gsH0 W h * (gsH0 W h).transpose).trace ≤ 2 * (Real.log (h + 1 : ℕ) + 1) := by
  rw [gs_sq_trace]
  have hr (u : Fin h) : (∑ v : Fin h, (gsH0 W h u v) ^ 2) ≤ 2 * ((u.val : ℝ) + 1)⁻¹ := by
    calc
      _ ≤ ∑ v : Fin h, 1 / ((u.val : ℝ) + v.val + 1) ^ 2 := by
        apply Finset.sum_le_sum
        intro v _
        have ne : (u : ℤ) + (v : ℤ) + 1 ≠ 0 := by omega
        simpa [gsH0, Int.cast_add, abs_of_nonneg (show 0 ≤ (u.val : ℝ) + v.val + 1 by positivity)]
          using gs_decay W _ ne
      _ ≤ ∑ v : Fin h, 2 * (((u.val : ℝ) + v.val + 1)⁻¹ -
          ((u.val : ℝ) + (v.val + 1 : ℕ) + 1)⁻¹) :=
        Finset.sum_le_sum (fun v _ => gs_inv_sq_row u.val v.val)
      _ ≤ _ := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun v : ℕ =>
          ((u.val : ℝ) + v + 1)⁻¹ - ((u.val : ℝ) + (v + 1 : ℕ) + 1)⁻¹), Finset.sum_range_sub']
        push_cast
        simp only [add_zero]
        have hp : 0 ≤ ((u.val : ℝ) + h + 1)⁻¹ := by positivity
        linarith
  refine (Finset.sum_le_sum (fun u _ => hr u)).trans ?_
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun u : ℕ => ((u : ℝ) + 1)⁻¹)]
  have eq : (∑ u ∈ Finset.range h, ((u : ℝ) + 1)⁻¹) =
      ∑ t ∈ Finset.Ico 1 (h + 1), (t : ℝ)⁻¹ := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp [Nat.cast_add, add_comm]
  rw [eq]
  have H := (abs_le.mp (SphereLib.Internal.Interval.SeparatedIntegerProductBound.harmonic_bound (h + 1) (by omega))).2
  linarith

lemma gs_gram_square_bound {ι κ : Type} [Fintype ι] (X : ι → κ → ℝ)
    (hX : ∀ i j, Summable (fun k => X i k * X j k)) (T : Finset κ) :
    (∑ i, ∑ k ∈ T, X i k ^ 2) ≤ (gsGramInf X).trace := by
  apply Finset.sum_le_sum
  intro i _
  change (∑ k ∈ T, X i k ^ 2) ≤ ∑' k, X i k * X i k
  simpa only [pow_two] using (hX i i).sum_le_tsum T (fun _ _ => mul_self_nonneg _)


lemma gs_window_perturb {p h : ℕ} (W : ℝ) (hW : 0 ≤ W) (hWh : W < 1 / 2)
    (S : Finset ℤ) (l r : Fin p → ℤ) (hh : 2 ≤ h)
    (hw : ∀ i, 2 * (h : ℤ) ≤ r i - l i) (hg : ∀ i j, i < j → 2 * (h : ℤ) ≤ l j - r i)
    (hmS : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i) (n : ℕ) (hn : 1 ≤ n)
    (L R : ℝ) (hL : (gsCCM h S l r W).trace ≤ L)
    (hR : (S.card : ℝ) * (2 / ((h : ℝ) - 1)) ≤ R) :
    let A : Matrix S S ℝ := fun x y => gsK W ((x : ℤ) - (y : ℤ))
    |((A - A * A) ^ n).trace - ((gsCCM h S l r W) ^ n).trace| ≤
      2 * (n : ℝ) * Real.sqrt R * Real.sqrt (L + R) := by
  classical
  intro A
  let κ := {z : ℤ // z ∉ S}
  let X (x : S) (m : κ) := gsK W ((x : ℤ) - m.val)
  let D (x : S) (m : κ) := gsDm h l r W (x : ℤ) m.val
  let e : Fin h × (Fin p × Bool) ↪ κ :=
    ⟨fun q => ⟨gsOutJ l r q.2 q.1.val, gs_outJ_notMem l r hw hg S hmS q⟩,
     fun q q' he => gs_inj_outJ l r hw hg (congrArg Subtype.val he)⟩
  let E := Finset.univ.map e
  have hzero (x : S) (m : κ) (hm : m ∉ E) : D x m = 0 := by
    apply gsDm_of_ne l r W hw hg
    intro q he
    exact hm (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, Subtype.ext he.symm⟩)
  have hD_at (x : S) (q : Fin h × (Fin p × Bool)) : D x (e q) = gsDv l r W q x.val :=
    gsDm_out l r W hw hg x.val q
  have hX (x y : S) : Summable (fun m => X x m * X y m) :=
    (gs_parseval W hW hWh x.val y.val).summable.subtype _
  have hD (x y : S) : Summable (fun m => D x m * D y m) := by
    exact summable_of_ne_finset_zero (s := E) (fun m hm => by simp only [hzero x m hm, zero_mul])
  have hB : A - A * A = gsGramInf X := gs_gram W hW hWh S
  have hC : gsGramInf D = gsCCM h S l r W := by
    ext x y
    exact gsDm_sq_tsum l r W hw hg S hmS x y
  have hXc (T : Finset κ) (v : S → ℝ) :
      (∑ m ∈ T, (∑ x : S, X x m * v x) ^ 2) ≤ ∑ x, v x ^ 2 := by
    let s : S ↪ ℤ := ⟨Subtype.val, Subtype.val_injective⟩
    let t : T ↪ ℤ := ⟨fun m => m.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
    rw [← Finset.sum_coe_sort T (fun m => (∑ x : S, X x m * v x) ^ 2)]
    exact gs_finite_cross W hW hWh s t v
  have hDc (T : Finset κ) (v : S → ℝ) :
      (∑ m ∈ T, (∑ x : S, D x m * v x) ^ 2) ≤ ∑ x, v x ^ 2 := by
    let f (m : κ) := (∑ x : S, D x m * v x) ^ 2
    have hs (m : κ) (hm : m ∉ E) : f m = 0 := by simp [f, hzero _ m hm]
    calc
      _ ≤ ∑' m, f m := (summable_of_ne_finset_zero hs).sum_le_tsum T (fun _ _ => sq_nonneg _)
      _ = ∑ q : Fin h × (Fin p × Bool), (∑ x : S, gsDv l r W q x.val * v x) ^ 2 := by
        rw [tsum_eq_sum hs]
        change (∑ m ∈ Finset.univ.map e, f m) = _
        rw [Finset.sum_map]
        simp only [f, hD_at]
      _ ≤ _ := gs_D0_form W hW hWh S l r hw hg hmS v
  have hU : (gsGramInf X).trace ≤ L + R := by
    have hone := gs_one_bound W hW hWh l r h hh S hmS hw hg
    change |(A - A * A).trace - 2 * (p : ℝ) * (gsH0 W h * (gsH0 W h).transpose).trace| ≤ _ at hone
    have h1 := gsCC_trace_pow W S l r hw hg hmS 1 (by decide)
    simp only [pow_one] at h1
    rw [← h1, hB] at hone
    linarith [(abs_le.mp hone).2]
  have hfar (T : Finset κ) : (∑ x : S, ∑ m ∈ T, (X x m - D x m) ^ 2) ≤ R := by
    apply le_trans _ hR
    have hrow (x : S) : (∑ m ∈ T, (X x m - D x m) ^ 2) ≤ 2 / ((h : ℝ) - 1) := by
      let f (m : ℤ) := if (h : ℤ) ≤ |x.val - m| then gsK W (x.val - m) ^ 2 else 0
      have htail := gs_tail W h hh x.val
      have hf (m : κ) : (X x m - D x m) ^ 2 ≤ f m.val := by
        by_cases hm : (h : ℤ) ≤ |x.val - m.val|
        · have ho := gsOm_abs_le l r W hw hg S x.val m.val
          rw [gsOm_of_notMem l r W S x.val m.val m.property] at ho
          simp [f, hm]
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ho 2
        · obtain ⟨j,u,v,hu,hv⟩ := gs_near (h := h) l r ((hmS _).mp x.property)
            (fun hm => m.property ((hmS _).mpr hm)) (lt_of_not_ge hm)
          have hv' : m = e (v,j) := Subtype.ext hv
          have hz : D x m = X x m := by
            rw [hv', hD_at]
            change gsDv l r W (v,j) x.val = gsK W (x.val - gsOutJ l r j v.val)
            rw [show x.val = gsInJ l r j u.val from hu, gsDv_in]
          simp [hz, f, hm]
      refine (Finset.sum_le_sum (fun m _ => hf m)).trans ?_
      let em : T ↪ ℤ := ⟨fun m => m.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
      rw [← Finset.sum_coe_sort T (fun m => f m.val)]
      exact (gs_sum_image_le_tsum em f htail.1 (fun m => by dsimp [f]; split <;> positivity)).trans htail.2
    simpa [Fintype.card_coe, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (x : S) _ => hrow x))
  rw [hB, ← hC]
  refine (gs_cyc_limit X D n hn (L + R) L R hX hD hXc hDc
    (fun T => (gs_gram_square_bound X hX T).trans hU)
    (fun T => (gs_gram_square_bound D hD T).trans (hC.symm ▸ hL)) hfar).trans ?_
  have hpos : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hs := Real.sqrt_le_sqrt (show L ≤ L + R by linarith)
  calc
    _ ≤ (n : ℝ) * Real.sqrt R * (Real.sqrt (L + R) + Real.sqrt (L + R)) := by gcongr
    _ = _ := by ring


theorem main : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c → (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ n : ℕ, 1 ≤ n → ∀ η > 0, ∀ᶠ N : ℕ in Filter.atTop,
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  let h : ℕ := ⌊c * N⌋₊ - 1
  let H : Matrix (Fin h) (Fin h) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  |((A - A * A) ^ n).trace - 2 * p * ((H * H.transpose) ^ n).trace| ≤ η * Real.log N := by
  intro W hW hWh p a b c hp hc ha hb hw hg n hn η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (6 / c) 1 : ℝ)
  let R : ℝ := 8 / c
  obtain ⟨M, hM⟩ := SphereLib.Slepian.Internal.CapComparison.Proof.capcmp_o_log
    η (2 * (n : ℝ) * Real.sqrt R) (4 * (p : ℝ)) (4 * (p : ℝ) + R)
    hη (by positivity) (by positivity) (by dsimp [R]; positivity)
  filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop M,
    Filter.eventually_ge_atTop (2 : ℕ)] with N hn0 hNM hN2
  have hnR : (N₀ : ℝ) ≤ N := by exact_mod_cast hn0
  have hN : (1 : ℝ) ≤ N := (le_max_right _ _).trans (hN₀.trans hnR)
  have hcN : 6 ≤ c * (N : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_left _ _).trans (hN₀.trans hnR))
  let h := ⌊c * (N : ℝ)⌋₊ - 1
  have hfloor : 5 ≤ ⌊c * (N : ℝ)⌋₊ := by apply Nat.le_floor; norm_num; linarith
  have hge : 2 ≤ h := by dsimp [h]; omega
  have hhr : (c * (N : ℝ)) / 2 ≤ (h : ℝ) - 1 := by
    have hf := Nat.lt_floor_add_one (c * (N : ℝ))
    dsimp [h]
    rw [Nat.cast_sub (show 1 ≤ ⌊c * (N : ℝ)⌋₊ by omega)]
    norm_num
    linarith
  have hhN : h + 1 ≤ N := by
    let i : Fin p := ⟨0, by omega⟩
    have hc1 : c ≤ 1 := by linarith [ha i, hb i, hw i]
    have hfl := Nat.floor_le (show 0 ≤ c * (N : ℝ) by positivity)
    have h1 : (⌊c * (N : ℝ)⌋₊ : ℝ) ≤ N :=
      hfl.trans (by simpa using mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N))
    have h2 : ⌊c * (N : ℝ)⌋₊ ≤ N := by exact_mod_cast h1
    dsimp only [h]
    omega
  let S := gsS a b N
  have hcard : S.card ≤ N + 1 := by
    have hle := Finset.card_filter_le (s := Finset.Icc (0 : ℤ) (N : ℤ))
      (fun z => ∃ i, a i * (N : ℝ) ≤ z ∧ (z : ℝ) < b i * N)
    simpa [S, gsS, Int.card_Icc, ← Int.natCast_add] using hle
  have hcardR : (S.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hcard
  have hR : (S.card : ℝ) * (2 / ((h : ℝ) - 1)) ≤ R := by
    calc (S.card : ℝ) * (2 / ((h : ℝ) - 1))
        ≤ ((N : ℝ) + 1) * (2 / ((c * (N : ℝ)) / 2)) := by
          have hd : 0 < (h : ℝ) - 1 := lt_of_lt_of_le (by positivity) hhr
          gcongr
      _ ≤ 8 / c := by
        have hpos : 0 < c * (N : ℝ) := by positivity
        field_simp
        nlinarith
  let l := gsLo a N
  let r := gsLo b N
  have hw' (i : Fin p) : 2 * (h : ℤ) ≤ r i - l i := gs_width hc.le (hw i)
  have hg' (i j : Fin p) (hij : i < j) : 2 * (h : ℤ) ≤ l j - r i := gs_width hc.le (hg i j hij)
  have hmem : ∀ z, z ∈ S ↔ ∃ i, l i ≤ z ∧ z < r i := gs_memS a b N ha hb
  have hlog : Real.log (h + 1 : ℕ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hhN)
  have hL : (gsCCM h S l r W).trace ≤ 4 * (p : ℝ) * (Real.log N + 1) := by
    have he := gsCC_trace_pow W S l r hw' hg' hmem 1 (by decide)
    rw [pow_one, pow_one] at he
    rw [he]
    have hb := (gs_hankel_trace_bound W h).trans (show
      2 * (Real.log (h + 1 : ℕ) + 1) ≤ 2 * (Real.log N + 1) by linarith)
    calc _ ≤ 2 * (p : ℝ) * (2 * (Real.log N + 1)) := by gcongr
         _ = _ := by ring
  have hpert := gs_window_perturb W hW.le hWh S l r hge hw' hg' hmem n hn _ R hL hR
  have he := gsCC_trace_pow W S l r hw' hg' hmem n hn
  dsimp only at hpert ⊢
  rw [he] at hpert
  refine hpert.trans ?_
  rw [show 4 * (p : ℝ) * (Real.log N + 1) + R =
      4 * (p : ℝ) * Real.log N + (4 * (p : ℝ) + R) by ring]
  exact hM N hNM hN2



end SphereLib.Internal.Interval.SeparatedSpectrumMomentSplit.SeparatedSpectrumMomentDecomposition
