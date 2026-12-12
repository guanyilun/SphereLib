import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity
import SphereLib.Internal.Interval.ExponentialFrequencyCorrelation.FrequencyCorrelationKernelIdentity

/-! leaf ECCELL_whole of blueprint ECCELL -/

namespace SphereLib.Internal.Interval.ExponentialCellTraceFormula.ExponentialCellTraceRepresentation


-- Cell compression and the cyclic quadrature.
-- `ec_matrix W m K` averages a kernel `K` over the `m × m` grid of cells of step `2 * W / m`
-- covering `(-W, W) ^ 2`.  `main` is the cyclic quadrature rule: for continuous kernels `A`,
-- `B` and `1 ≤ n`, the trace of `(C A * C B) ^ n` converges, as the grid is refined, to the
-- integral over `(-W, W) ^ (2 * n)` of `∏ i, A (w.2 (i - 1)) (w.1 i) * B (w.1 i) (w.2 i)`.
-- The argument: the trace of a matrix power is a sum over closed index walks
-- (`KFORM_whole.kform_trace_cyclic`) and cell-indicator integrals factorise
-- (`ECFC_whole.ecfc_prod_split`), so the trace is the integral of the piecewise-constant
-- `ec_cyclicProdStep`; this is uniformly close to the integrand (uniform continuity of `A`,
-- `B` on the compact box, telescoping over the `n` factors, error `n * (2 * M * e) *
-- (M ^ 2) ^ (n - 1)`); and uniform convergence on a set of finite measure converges the
-- integrals.

noncomputable def ec_cellLo (W : ℝ) (m : ℕ) (i : ℕ) : ℝ := -W + 2 * W * (i : ℝ) / m
noncomputable def ec_cellHi (W : ℝ) (m : ℕ) (i : ℕ) : ℝ := -W + 2 * W * ((i : ℝ) + 1) / m

/-- The matrix `C` of the statement: the kernel `K` integrated over the grid cells. -/
noncomputable def ec_matrix (W : ℝ) (m : ℕ) (K : ℝ → ℝ → ℂ) : Matrix (Fin m) (Fin m) ℂ := fun i j =>
  ((m / (2 * W) : ℝ) : ℂ) *
    ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
      ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y

/-- The half-open cell of the index `p`. -/
noncomputable def ec_cell (W : ℝ) (m : ℕ) (p : Fin m) : Set ℝ :=
  Set.Ico (ec_cellLo W m p.val) (ec_cellHi W m p.val)

/-- The complex indicator of a cell. -/
noncomputable def ec_cellIndicator (W : ℝ) (m : ℕ) (p : Fin m) : ℝ → ℂ :=
  (ec_cell W m p).indicator (fun _ => (1 : ℂ))

/-- `K` averaged over one cell of the grid. -/
noncomputable def ec_cellAvg (W : ℝ) (m : ℕ) (K : ℝ → ℝ → ℂ) (p q : Fin m) : ℂ :=
  ((m / (2 * W) : ℝ) : ℂ) ^ 2 *
    ∫ x in ec_cellLo W m p.val..ec_cellHi W m p.val,
      ∫ y in ec_cellLo W m q.val..ec_cellHi W m q.val, K x y

/-- The box `(-W, W) ^ (2 * n)` of `n` positions and `n` momenta. -/
noncomputable def ec_box (W : ℝ) (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
    (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W))

/-- The cyclic product `∏ i, A (p (i - 1)) (q i) * B (q i) (p i)` — the integrand of `main`. -/
noncomputable def ec_cyclicProd (n : ℕ) (A B : ℝ → ℝ → ℂ) : (Fin n → ℝ) × (Fin n → ℝ) → ℂ :=
  fun w => ∏ i : Fin n, A (w.2 ((finRotate n).symm i)) (w.1 i) * B (w.1 i) (w.2 i)

/-- The cell-constant approximation of `ec_cyclicProd`: the same product with cell averages. -/
noncomputable def ec_cyclicProdStep (W : ℝ) (m n : ℕ) (A B : ℝ → ℝ → ℂ) : (Fin n → ℝ) × (Fin n → ℝ) → ℂ :=
  fun w => ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
    (∏ i : Fin n, ec_cellAvg W m A (u i) (v i) * ec_cellAvg W m B (v i) (u (finRotate n i))) *
      ((∏ i : Fin n, ec_cellIndicator W m (v i) (w.1 i)) *
        (∏ i : Fin n, ec_cellIndicator W m (u (finRotate n i)) (w.2 i)))

/-! ## The grid cells -/

theorem ec_cellHi_eq (W : ℝ) (m : ℕ) (i : ℕ) : ec_cellHi W m i = ec_cellLo W m i + 2 * W / m := by
  unfold ec_cellLo ec_cellHi; rw [mul_add, add_div]; ring

theorem ec_cellLo_le_cellHi {W : ℝ} (hW : 0 ≤ W) (m : ℕ) (i : ℕ) : ec_cellLo W m i ≤ ec_cellHi W m i := by
  rw [ec_cellHi_eq]; have h : (0:ℝ) ≤ 2 * W / m := (by positivity); linarith

theorem ec_cellLo_ge {W : ℝ} (hW : 0 ≤ W) (m : ℕ) (i : ℕ) : -W ≤ ec_cellLo W m i := by
  unfold ec_cellLo; have h : (0:ℝ) ≤ 2 * W * (i : ℝ) / m := (by positivity); linarith

theorem ec_cellHi_le {W : ℝ} (hW : 0 ≤ W) {m : ℕ} (i : ℕ) (hi : i + 1 ≤ m) : ec_cellHi W m i ≤ W := by
  have hm : (0:ℝ) < m := by norm_cast; omega
  have h2 : 2 * W * ((i : ℝ) + 1) / m ≤ 2 * W := by
    rw [div_le_iff₀ hm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
  unfold ec_cellHi; linarith

theorem ec_cell_subset {W : ℝ} (hW : 0 ≤ W) {m : ℕ} (p : Fin m) : ec_cell W m p ⊆ Set.Ico (-W) W :=
  Set.Ico_subset_Ico (ec_cellLo_ge hW m p.val) (ec_cellHi_le hW p.val (by omega))

theorem ec_cellHi_le_cellLo {W : ℝ} (hW : 0 ≤ W) (m : ℕ) {i j : ℕ} (hij : i < j) :
    ec_cellHi W m i ≤ ec_cellLo W m j := by
  have hj : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hmul := mul_le_mul_of_nonneg_left hj (by positivity : (0:ℝ) ≤ 2 * W / m); rw [mul_add, mul_one] at hmul
  have e1 : (2 * W / m : ℝ) * (i : ℝ) = 2 * W * (i : ℝ) / m := div_mul_eq_mul_div _ _ _
  have e2 : (2 * W / m : ℝ) * (j : ℝ) = 2 * W * (j : ℝ) / m := div_mul_eq_mul_div _ _ _
  rw [e1, e2] at hmul; rw [ec_cellHi_eq]; unfold ec_cellLo; linarith

theorem ec_cell_mem_unique {W : ℝ} (hW : 0 ≤ W) {m : ℕ} (p q : Fin m) (t : ℝ)
    (hp : t ∈ ec_cell W m p) (hq : t ∈ ec_cell W m q) : p = q := by
  by_contra hne
  rcases hp with ⟨hp1, hp2⟩; rcases hq with ⟨hq1, hq2⟩
  have hpn : p.val ≠ q.val := fun he => hne (Fin.eq_of_val_eq he)
  by_cases hlt : p.val < q.val
  · linarith [ec_cellHi_le_cellLo hW m hlt]
  · have hlt' : q.val < p.val := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hpn)
    linarith [ec_cellHi_le_cellLo hW m hlt']

/-- Every point of `(-W, W)` lies in exactly one cell (the cells tile the interval). -/
theorem ec_exists_cell {W : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m) (t : ℝ) (ht : t ∈ Set.Ioo (-W) W) :
    ∃ q : Fin m, t ∈ ec_cell W m q := by
  rcases ht with ⟨hlo, hhi⟩; have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  set a : ℝ := m * (t + W) / (2 * W); have ha0 : 0 < a := by
    have : (0:ℝ) < t + W := by linarith
    unfold a; positivity
  have ha1 : a < m := by
    unfold a; rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 * W)]
    nlinarith [hlo, hhi, hm0]
  have hfl : Nat.floor a < m := by
    have h1 : (Nat.floor a : ℝ) ≤ a := Nat.floor_le (le_of_lt ha0); exact_mod_cast lt_of_le_of_lt h1 ha1
  refine ⟨⟨Nat.floor a, hfl⟩, ?_⟩; have ha_eq : -W + 2 * W * a / m = t := by
    unfold a; field_simp [hW.ne', ne_of_gt hm0]
    ring
  have h1 : 2 * W * (Nat.floor a : ℝ) / m ≤ 2 * W * a / m :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (le_of_lt ha0)) (by positivity)) (Nat.cast_nonneg m)
  have h2 : 2 * W * a / m < 2 * W * ((Nat.floor a : ℝ) + 1) / m :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one a) (by positivity)) hm0
  unfold ec_cell ec_cellLo ec_cellHi; exact ⟨by linarith, by linarith⟩

theorem ec_cell_mem_box {W : ℝ} (hW : 0 < W) {m : ℕ} (p : Fin m) {x : ℝ}
    (hx : x ∈ Set.Icc (ec_cellLo W m p.val) (ec_cellHi W m p.val)) : x ∈ Set.Icc (-W) W :=
  ⟨(ec_cellLo_ge hW.le m p.val).trans hx.1, hx.2.trans (ec_cellHi_le hW.le p.val p.isLt)⟩

theorem ec_cell_dist {W : ℝ} {m : ℕ} (p : Fin m) {x y : ℝ}
    (hx : x ∈ Set.Icc (ec_cellLo W m p.val) (ec_cellHi W m p.val)) (hy : y ∈ ec_cell W m p) :
    |x - y| ≤ 2 * W / m := by
  change ec_cellLo W m p.val ≤ y ∧ y < ec_cellHi W m p.val at hy; rw [abs_le]; have h := ec_cellHi_eq W m p.val
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-! ## Cell indicators -/

theorem ec_cellIndicator_measurable (W : ℝ) (m : ℕ) (p : Fin m) : Measurable (ec_cellIndicator W m p) := by
  change Measurable ((ec_cell W m p).indicator (fun _ => (1 : ℂ)))
  exact Measurable.indicator measurable_const measurableSet_Ico

theorem ec_cellIndicator_norm_le_one (W : ℝ) (m : ℕ) (p : Fin m) (t : ℝ) : ‖ec_cellIndicator W m p t‖ ≤ 1 := by
  change ‖(ec_cell W m p).indicator (fun _ => (1 : ℂ)) t‖ ≤ 1
  by_cases h : t ∈ ec_cell W m p
  · rw [Set.indicator_of_mem h (fun _ => (1 : ℂ))]; simp
  · rw [Set.indicator_of_notMem h (fun _ => (1 : ℂ))]; simp

/-- Each indicator integrates over the box to the cell width `2 * W / m`. -/
theorem ec_cellIndicator_integral (W : ℝ) (m : ℕ) (p : Fin m) (hW : 0 ≤ W) :
    ∫ x in Set.Ioo (-W) W, ec_cellIndicator W m p x = ((2 * W / m : ℝ) : ℂ) := by
  have hiv : MeasurableSet (ec_cell W m p) := measurableSet_Ico
  have hconv : (∫ x in Set.Ioo (-W) W, ec_cellIndicator W m p x)
      = ∫ x in Set.Ico (-W) W, ec_cellIndicator W m p x :=
    MeasureTheory.setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ico (a := -W) (b := W))
  rw [hconv]; change (∫ x in Set.Ico (-W) W, (ec_cell W m p).indicator (fun _ => (1 : ℂ)) x)
    = ((2 * W / m : ℝ) : ℂ)
  rw [MeasureTheory.setIntegral_indicator hiv,
    Set.inter_eq_right.mpr (ec_cell_subset hW p), MeasureTheory.setIntegral_const,
    Complex.real_smul, mul_one]
  change ((MeasureTheory.volume.real
      (Set.Ico (ec_cellLo W m p.val) (ec_cellHi W m p.val)) : ℝ) : ℂ) = ((2 * W / m : ℝ) : ℂ)
  rw [Real.volume_real_Ico_of_le (ec_cellLo_le_cellHi hW m p.val), ec_cellHi_eq]
  push_cast; ring

theorem ec_prod_ite {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (∏ i : Fin n, (if P i then (1 : ℂ) else 0)) = (if ∀ i, P i then (1 : ℂ) else 0) := by
  by_cases h : ∀ i, P i
  · have h1 : (∏ i : Fin n, (if P i then (1 : ℂ) else 0)) = (∏ i : Fin n, (1 : ℂ)) :=
      Finset.prod_congr rfl (fun i _ => if_pos (h i))
    rw [h1, Finset.prod_const, if_pos h]; simp
  · rw [if_neg h]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp h; rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)]

/-- A product of cell indicators at a point is `1` exactly for the tuple it belongs to. -/
theorem ec_cellIndicator_prod_eq_ite {n m : ℕ} (W : ℝ) (hW : 0 < W) {x : Fin n → ℝ}
    (v₀ v : Fin n → Fin m) (hv : ∀ i : Fin n, x i ∈ ec_cell W m (v₀ i)) :
    (∏ i : Fin n, ec_cellIndicator W m (v i) (x i)) = if v = v₀ then (1 : ℂ) else 0 := by
  have hterm : ∀ i : Fin n, ec_cellIndicator W m (v i) (x i) = if v i = v₀ i then (1 : ℂ) else 0 := by
    intro i; change (ec_cell W m (v i)).indicator (fun _ => (1 : ℂ)) (x i) = _
    by_cases hp : v i = v₀ i
    · rw [if_pos hp, hp]
      exact Set.indicator_of_mem (hv i) (fun _ => (1 : ℂ))
    · have hne : ¬ x i ∈ ec_cell W m (v i) :=
        fun hh => hp (ec_cell_mem_unique (le_of_lt hW) (v i) (v₀ i) (x i) hh (hv i))
      rw [if_neg hp]
      exact Set.indicator_of_notMem hne (fun _ => (1 : ℂ))
  rw [Finset.prod_congr rfl (fun i _ => hterm i), ec_prod_ite]; have hiff : (∀ i : Fin n, v i = v₀ i) ↔ (v = v₀) :=
    ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp only [hiff]

/-! ## Norms of products -/

theorem ec_norm_prod_le {k : ℕ} (f : Fin k → ℂ) (M : ℝ) (hM : ∀ i, ‖f i‖ ≤ M) : ‖∏ i : Fin k, f i‖ ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, norm_mul, pow_succ']
    exact mul_le_mul (hM 0) (ih (fun i => f i.succ) fun i => hM i.succ)
      (norm_nonneg _) (le_trans (norm_nonneg _) (hM 0))

/-- Telescoping bound: `‖∏ f - ∏ g‖ ≤ k * δ * M ^ (k - 1)` if `‖f i - g i‖ ≤ δ`, `‖f i‖, ‖g i‖ ≤ M`. -/
theorem ec_norm_prod_sub_prod_le {k : ℕ} (f g : Fin k → ℂ) (δ M : ℝ) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hd : ∀ i, ‖f i - g i‖ ≤ δ) (hf : ∀ i, ‖f i‖ ≤ M) (hg : ∀ i, ‖g i‖ ≤ M) :
    ‖(∏ i : Fin k, f i) - (∏ i : Fin k, g i)‖ ≤ (k : ℝ) * δ * M ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have key : f 0 * (∏ i : Fin k, f i.succ) - g 0 * (∏ i : Fin k, g i.succ)
        = f 0 * ((∏ i : Fin k, f i.succ) - (∏ i : Fin k, g i.succ))
          + (f 0 - g 0) * (∏ i : Fin k, g i.succ) := by ring
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, key]
    have h1 : ‖f 0 * ((∏ i : Fin k, f i.succ) - (∏ i : Fin k, g i.succ))‖
        ≤ M * ((k : ℝ) * δ * M ^ (k - 1)) := by
      rw [norm_mul]
      exact mul_le_mul (hf 0) (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hd i.succ)
        (fun i => hf i.succ) (fun i => hg i.succ)) (norm_nonneg _) (le_trans (norm_nonneg _) (hf 0))
    have h2 : ‖(f 0 - g 0) * (∏ i : Fin k, g i.succ)‖ ≤ δ * M ^ k := by
      rw [norm_mul]
      exact mul_le_mul (hd 0) (ec_norm_prod_le (fun i => g i.succ) M (fun i => hg i.succ))
        (norm_nonneg _) hδ
    refine le_trans (norm_add_le _ _) (le_trans (add_le_add h1 h2) ?_)
    have hpow : M * ((k : ℝ) * δ * M ^ (k - 1)) + δ * M ^ k
        = ((k : ℝ) + 1) * δ * M ^ ((k + 1) - 1) := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      · have hkk : M * M ^ (k - 1) = M ^ k := by
          rw [mul_comm, ← pow_succ, show (k - 1) + 1 = k by omega]
        rw [show M * ((k : ℝ) * δ * M ^ (k - 1)) = ((k : ℝ) * δ) * (M * M ^ (k - 1)) by ring, hkk]
        rw [show ((k + 1) - 1 : ℕ) = k by omega]; ring
    rw [hpow]; exact_mod_cast le_rfl

theorem ec_norm_mul_sub_le (a b c d : ℂ) {M e : ℝ} (he : 0 ≤ e)
    (ha : ‖a‖ ≤ M) (hd : ‖d‖ ≤ M) (hac : ‖a - c‖ ≤ e) (hbd : ‖b - d‖ ≤ e) : ‖a * b - c * d‖ ≤ 2 * M * e := by
  rw [show a * b - c * d = a * (b - d) + (a - c) * d by ring]; refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ M * e + e * M := add_le_add
      (mul_le_mul ha hbd (norm_nonneg _) ((norm_nonneg a).trans ha))
      (mul_le_mul hac hd (norm_nonneg _) he)
    _ = _ := by ring

/-! ## The exact quadrature identity -/

theorem ec_trace_exp (W : ℝ) (m n : ℕ) (hn : 1 ≤ n) (A B : ℝ → ℝ → ℂ) :
    (((ec_matrix W m A) * (ec_matrix W m B)) ^ n).trace =
      ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
        (∏ i : Fin n, ec_matrix W m A (u i) (v i)) *
          (∏ i : Fin n, ec_matrix W m B (v i) (u (finRotate n i))) :=
  SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity.kform_matrix_match
    (fun i j => ec_matrix W m A i j) (fun i j => ec_matrix W m B i j)
    (ec_matrix W m A) (ec_matrix W m B) (fun _ _ => rfl) (fun _ _ => rfl) n
    (SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity.kform_trace_cyclic
      (ec_matrix W m A * ec_matrix W m B) n hn)

theorem ec_matrix_eq_cellAvg (W : ℝ) (hW : 0 < W) (m : ℕ) (K : ℝ → ℝ → ℂ) (p q : Fin m) :
    ec_matrix W m K p q = ((2 * W / m : ℝ) : ℂ) * ec_cellAvg W m K p q := by
  have heqR : (m / (2 * W) : ℝ) = (2 * W / m : ℝ) * ((m / (2 * W) : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp [hW.ne', hm0]; try ring
  have heq : ((m / (2 * W) : ℝ) : ℂ) = ((2 * W / m : ℝ) : ℂ) * ((m / (2 * W) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]; exact_mod_cast heqR
  unfold ec_cellAvg ec_matrix ec_cellLo ec_cellHi; rw [← mul_assoc, ← heq]

/-- The integral of one indicator product over the box: `(2 * W / m) ^ (2 * n)`. -/
theorem ec_indicatorProd_integral (W : ℝ) (hW : 0 ≤ W) (m n : ℕ) (u v : Fin n → Fin m) :
    ∫ w in ec_box W n, (∏ i : Fin n, ec_cellIndicator W m (v i) (w.1 i)) *
        (∏ i : Fin n, ec_cellIndicator W m (u (finRotate n i)) (w.2 i)) =
      ((2 * W / m : ℝ) : ℂ) ^ (2 * n) := by
  have hdom : ec_box W n = (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) := rfl
  rw [hdom, ← SphereLib.Internal.Interval.ExponentialFrequencyCorrelation.FrequencyCorrelationKernelIdentity.ecfc_prod_split (s := Set.Ioo (-W) W)
    (t := Set.Ioo (-W) W) (fun i : Fin n => ec_cellIndicator W m (v i))
    (fun i : Fin n => ec_cellIndicator W m (u (finRotate n i)))]
  have h1 : (∏ i : Fin n, ∫ x in Set.Ioo (-W) W, ec_cellIndicator W m (v i) x)
      = ((2 * W / m : ℝ) : ℂ) ^ n := by
    simp only [ec_cellIndicator_integral W m _ hW, Finset.prod_const, Finset.card_fin]
  have h2 : (∏ i : Fin n, ∫ y in Set.Ioo (-W) W, ec_cellIndicator W m (u (finRotate n i)) y)
      = ((2 * W / m : ℝ) : ℂ) ^ n := by
    simp only [ec_cellIndicator_integral W m _ hW, Finset.prod_const, Finset.card_fin]
  rw [h1, h2, ← pow_add]; congr 1; omega

/-! ## Evaluation of the cell-constant function at a point -/

theorem ec_cyclicProdStep_eval (W : ℝ) (hW : 0 < W) (m : ℕ) (n : ℕ)
    (A B : ℝ → ℝ → ℂ) (w : (Fin n → ℝ) × (Fin n → ℝ)) (hw : w ∈ ec_box W n)
    (u v : Fin n → Fin m)
    (hu : ∀ i : Fin n, w.2 i ∈ ec_cell W m (u (finRotate n i)))
    (hv : ∀ i : Fin n, w.1 i ∈ ec_cell W m (v i)) : ec_cyclicProdStep W m n A B w =
      ∏ i : Fin n, ec_cellAvg W m A (u i) (v i) * ec_cellAvg W m B (v i) (u (finRotate n i)) := by
  have hP : ∀ v' : Fin n → Fin m,
      (∏ i : Fin n, ec_cellIndicator W m (v' i) (w.1 i)) = if v' = v then (1 : ℂ) else 0 :=
    fun v' => ec_cellIndicator_prod_eq_ite W hW v v' hv
  have hQ : ∀ u' : Fin n → Fin m,
      (∏ i : Fin n, ec_cellIndicator W m (u' (finRotate n i)) (w.2 i)) = if u' = u then (1 : ℂ) else 0 := by
    intro u'; rw [show (∏ i : Fin n, ec_cellIndicator W m (u' (finRotate n i)) (w.2 i))
        = (∏ j : Fin n, ec_cellIndicator W m (u' j) (w.2 ((finRotate n).symm j))) from
      Eq.trans (Finset.prod_congr rfl (fun i _ =>
        congrArg (fun t : ℝ => ec_cellIndicator W m (u' (finRotate n i)) t)
          (congrArg w.2 (Equiv.symm_apply_apply (finRotate n) i)).symm))
        (Equiv.prod_comp (finRotate n)
          (fun j : Fin n => ec_cellIndicator W m (u' j) (w.2 ((finRotate n).symm j))))]
    refine ec_cellIndicator_prod_eq_ite W hW u u' ?_; intro j
    have := hu ((finRotate n).symm j); rwa [Equiv.apply_symm_apply] at this
  unfold ec_cyclicProdStep
  rw [Finset.sum_congr rfl (fun u' _ => Finset.sum_congr rfl (fun v' _ => by rw [hP, hQ]))]
  rw [Fintype.sum_eq_single u]
  · rw [Fintype.sum_eq_single v]
    · rw [if_pos rfl, if_pos rfl]; ring
    · intro v' hv'; rw [if_neg hv']; ring
  · intro u' hu'
    rw [if_neg hu']; exact Finset.sum_eq_zero fun v' _ => by ring

/-! ## Cell averages approximate kernel values -/

theorem ec_uniformContinuousOn_box {W : ℝ} (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x x' y y' : ℝ,
      x ∈ Set.Icc (-W) W → x' ∈ Set.Icc (-W) W → y ∈ Set.Icc (-W) W → y' ∈ Set.Icc (-W) W →
      |x - x'| < δ → |y - y'| < δ → ‖K x y - K x' y'‖ < ε := by
  intro ε hε; have hcompact : IsCompact (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (Function.uncurry K) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) :=
    hcompact.uniformContinuousOn_of_continuous hK.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc; obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  refine ⟨δ, hδpos, ?_⟩; intro x x' y y' hx hx' hy hy' hxx' hyy'
  have hdist : dist (x, y) (x', y') < δ := by
    simp only [Prod.dist_eq, Real.dist_eq]; exact max_lt hxx' hyy'
  simpa [Function.uncurry, dist_eq_norm] using
    hδ (x, y) (Set.mem_prod.mpr ⟨hx, hy⟩) (x', y') (Set.mem_prod.mpr ⟨hx', hy'⟩) hdist

theorem ec_integral_sub_const (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K))
    (a b c d : ℝ) (z : ℂ) : (∫ x in a..b, ∫ y in c..d, (K x y - z)) =
      (∫ x in a..b, ∫ y in c..d, K x y) - ((b - a : ℝ) : ℂ) * (((d - c : ℝ) : ℂ) * z) := by
  have hslice (x : ℝ) : Continuous (K x) := hK.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun x : ℝ => ∫ y in c..d, K x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK c d
  have hconst (u v : ℝ) (s : ℂ) : (∫ _ in u..v, s) = ((v - u : ℝ) : ℂ) * s := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
  have heq : (fun x : ℝ => ∫ y in c..d, (K x y - z)) =
      (fun x : ℝ => (∫ y in c..d, K x y) - ((d - c : ℝ) : ℂ) * z) := by
    funext x; rw [intervalIntegral.integral_sub ((hslice x).intervalIntegrable c d)
      (continuous_const.intervalIntegrable c d), hconst]
  rw [heq, intervalIntegral.integral_sub (hc.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), hconst]

theorem ec_integral_norm_le (K : ℝ → ℝ → ℂ) {a b c d e : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (he : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ‖K x y‖ ≤ e) :
    ‖∫ x in a..b, ∫ y in c..d, K x y‖ ≤ (e * (d - c)) * (b - a) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]; apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx; rw [Set.uIoc_of_le hab] at hx
  rw [← abs_of_nonneg (sub_nonneg.mpr hcd)]; apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy; rw [Set.uIoc_of_le hcd] at hy
  exact he x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩

/-- If `K` is within `e` of `z` on a cell rectangle, the cell average of `K` is within `e`
of `z`: averaging a constant loses nothing. -/
theorem ec_cellAvg_close {W : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m)
    (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K)) (p q : Fin m) (z : ℂ) (e : ℝ)
    (he : ∀ x ∈ Set.Icc (ec_cellLo W m p.val) (ec_cellHi W m p.val),
          ∀ y ∈ Set.Icc (ec_cellLo W m q.val) (ec_cellHi W m q.val), ‖K x y - z‖ ≤ e) :
    ‖ec_cellAvg W m K p q - z‖ ≤ e := by
  let h : ℝ := 2 * W / m; let r : ℝ := m / (2 * W)
  have hp : ec_cellHi W m p.val - ec_cellLo W m p.val = h := by rw [ec_cellHi_eq]; ring
  have hq : ec_cellHi W m q.val - ec_cellLo W m q.val = h := by rw [ec_cellHi_eq]; ring
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hh : r * h = 1 := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm); have hw' : 2 * W ≠ 0 := by positivity
    dsimp [r, h]; field_simp
  have hc : (r : ℂ) * (h : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hh, Complex.ofReal_one]
  have hid (w : ℂ) : (r : ℂ)^2 * ((h : ℂ) * ((h : ℂ) * w)) = w := by
    calc
      _ = ((r : ℂ) * (h : ℂ))^2 * w := by ring
      _ = w := by rw [hc, one_pow, one_mul]
  have hsub : ec_cellAvg W m K p q - z = (r : ℂ)^2 *
      (∫ x in ec_cellLo W m p.val..ec_cellHi W m p.val,
        ∫ y in ec_cellLo W m q.val..ec_cellHi W m q.val, (K x y - z)) := by
    rw [ec_integral_sub_const K hK, hp, hq, mul_sub, hid]; rfl
  rw [hsub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hb := ec_integral_norm_le (fun x y => K x y - z)
    (ec_cellLo_le_cellHi hW.le m p.val) (ec_cellLo_le_cellHi hW.le m q.val) he
  rw [hp, hq] at hb
  calc
    _ ≤ r^2 * ((e * h) * h) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (r * h)^2 * e := by ring
    _ = e := by rw [hh, one_pow, one_mul]

/-- A cell average is close to the kernel value at any point of the cell, once the cell
step `2 * W / m` is smaller than the modulus of uniform continuity. -/
theorem ec_cellAvg_near {W : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m)
    (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K)) (e d : ℝ)
    (huc : ∀ x x' y y' : ℝ,
      x ∈ Set.Icc (-W) W → x' ∈ Set.Icc (-W) W → y ∈ Set.Icc (-W) W → y' ∈ Set.Icc (-W) W →
      |x - x'| < d → |y - y'| < d → ‖K x y - K x' y'‖ < e)
    (hd : 2 * W / (m : ℝ) < d) (p q : Fin m) {x y : ℝ}
    (hx : x ∈ ec_cell W m p) (hy : y ∈ ec_cell W m q) : ‖ec_cellAvg W m K p q - K x y‖ ≤ e := by
  apply ec_cellAvg_close hW hm K hK p q (K x y) e; intro s hs t ht
  exact (huc s x t y (ec_cell_mem_box hW p hs) (ec_cell_mem_box hW p ⟨hx.1, hx.2.le⟩)
    (ec_cell_mem_box hW q ht) (ec_cell_mem_box hW q ⟨hy.1, hy.2.le⟩)
    ((ec_cell_dist p hs hx).trans_lt hd) ((ec_cell_dist q ht hy).trans_lt hd)).le

/-- Cell averages are bounded by the kernel bound on the box. -/
theorem ec_cellAvg_bound {W M : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m)
    (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K))
    (hM : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W, ‖K x y‖ ≤ M)
    (p q : Fin m) : ‖ec_cellAvg W m K p q‖ ≤ M := by
  simpa only [sub_zero] using ec_cellAvg_close hW hm K hK p q 0 M
    (fun x hx y hy => by
      simpa only [sub_zero] using hM x (ec_cell_mem_box hW p hx) y (ec_cell_mem_box hW q hy))

/-! ## Uniform approximation of the integrand -/

/-- Uniform error bound: `‖ec_cyclicProdStep - ec_cyclicProd‖ ≤ n * (2 * M * e) * (M ^ 2) ^ (n - 1)`. -/
theorem ec_cyclicProdStep_error {W : ℝ} (hW : 0 < W) (n : ℕ) (A B : ℝ → ℝ → ℂ)
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    (M : ℝ) (hM : 0 ≤ M)
    (hMA : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W, ‖A x y‖ ≤ M)
    (hMB : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W, ‖B x y‖ ≤ M)
    (e : ℝ) (he : 0 < e) : ∀ᶠ m : ℕ in Filter.atTop, ∀ w ∈ ec_box W n,
      ‖ec_cyclicProdStep W m n A B w - ec_cyclicProd n A B w‖
        ≤ (n : ℝ) * (2 * M * e) * (M * M) ^ (n - 1) := by
  classical
  obtain ⟨da, hda, hucA⟩ := ec_uniformContinuousOn_box (W := W) A hA e he
  obtain ⟨db, hdb, hucB⟩ := ec_uniformContinuousOn_box (W := W) B hB e he
  have hh : Filter.Tendsto (fun m : ℕ => 2 * W / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * W)
  filter_upwards [Filter.eventually_gt_atTop 0, hh.eventually_lt_const (lt_min hda hdb)]
    with m hm hd w hw
  have ha : 2 * W / (m : ℝ) < da := hd.trans_le (min_le_left _ _)
  have hb : 2 * W / (m : ℝ) < db := hd.trans_le (min_le_right _ _)
  have hx (i : Fin n) : w.1 i ∈ Set.Ioo (-W) W := Set.mem_pi.mp hw.1 i (Set.mem_univ i)
  have hy (i : Fin n) : w.2 i ∈ Set.Ioo (-W) W := Set.mem_pi.mp hw.2 i (Set.mem_univ i)
  choose v hv using fun i : Fin n => ec_exists_cell hW hm (w.1 i) (hx i)
  choose u hu using fun i : Fin n => ec_exists_cell hW hm (w.2 ((finRotate n).symm i))
    (hy ((finRotate n).symm i))
  have hu' (i : Fin n) : w.2 i ∈ ec_cell W m (u (finRotate n i)) := by
    simpa only [Equiv.symm_apply_apply] using hu (finRotate n i)
  rw [ec_cyclicProdStep_eval W hW m n A B w hw u v hu' hv]; unfold ec_cyclicProd
  have havA := ec_cellAvg_bound hW hm A hA hMA; have havB := ec_cellAvg_bound hW hm B hB hMB
  apply ec_norm_prod_sub_prod_le _ _ (2 * M * e) (M * M) (by positivity) (by positivity)
  · intro i
    exact ec_norm_mul_sub_le _ _ _ _ he.le (havA (u i) (v i))
      (hMB _ (Set.Ioo_subset_Icc_self (hx i)) _ (Set.Ioo_subset_Icc_self (hy i)))
      (ec_cellAvg_near hW hm A hA e da hucA ha _ _ (hu i) (hv i))
      (ec_cellAvg_near hW hm B hB e db hucB hb _ _ (hv i) (hu' i))
  · intro i
    rw [norm_mul]; exact mul_le_mul (havA _ _) (havB _ _) (norm_nonneg _) hM
  · intro i
    rw [norm_mul]; exact mul_le_mul
      (hMA _ (Set.Ioo_subset_Icc_self (hy _)) _ (Set.Ioo_subset_Icc_self (hx i)))
      (hMB _ (Set.Ioo_subset_Icc_self (hx i)) _ (Set.Ioo_subset_Icc_self (hy i)))
      (norm_nonneg _) hM

/-! ## Integrability and the limit -/

theorem ec_box_measurable (W : ℝ) (n : ℕ) : MeasurableSet (ec_box W n) :=
  (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo))

theorem ec_box_finite (W : ℝ) (n : ℕ) : MeasureTheory.volume (ec_box W n) ≠ ⊤ := by
  have hdom : ec_box W n = (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) := rfl
  have hF : (MeasureTheory.volume : MeasureTheory.Measure ((Fin n → ℝ) × (Fin n → ℝ))) =
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)).prod
        (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))) := rfl
  rw [hdom, hF, MeasureTheory.Measure.prod_prod, MeasureTheory.volume_pi_pi]; refine ENNReal.mul_ne_top ?_ ?_
  all_goals
    exact ENNReal.prod_ne_top (fun i _ => ne_of_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))

/-- One summand of `ec_cyclicProdStep` — a constant times a product of cell indicators —
is integrable over the box: measurable and bounded by `1` on a set of finite measure. -/
theorem ec_indicatorProd_integrable {n m : ℕ} (W : ℝ) (u v : Fin n → Fin m) : MeasureTheory.IntegrableOn
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        (∏ i : Fin n, ec_cellIndicator W m (v i) (w.1 i)) *
          (∏ i : Fin n, ec_cellIndicator W m (u (finRotate n i)) (w.2 i)))
      (ec_box W n) MeasureTheory.volume := by
  have hmeas : Measurable fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      (∏ i : Fin n, ec_cellIndicator W m (v i) (w.1 i)) *
        (∏ i : Fin n, ec_cellIndicator W m (u (finRotate n i)) (w.2 i)) := by
    refine Measurable.mul ?_ ?_
    · exact Finset.measurable_prod Finset.univ fun i _ =>
        (ec_cellIndicator_measurable W m (v i)).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact Finset.measurable_prod Finset.univ fun i _ =>
        (ec_cellIndicator_measurable W m (u (finRotate n i))).comp
          ((measurable_pi_apply i).comp measurable_snd)
  have hnorm : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
      ‖(∏ i : Fin n, ec_cellIndicator W m (v i) (w.1 i)) *
        (∏ i : Fin n, ec_cellIndicator W m (u (finRotate n i)) (w.2 i))‖ ≤ 1 := by
    intro w; rw [norm_mul]
    have h1 : ‖∏ i : Fin n, ec_cellIndicator W m (v i) (w.1 i)‖ ≤ 1 :=
      (ec_norm_prod_le (fun i => ec_cellIndicator W m (v i) (w.1 i)) 1
        (fun i => ec_cellIndicator_norm_le_one W m (v i) (w.1 i))).trans_eq (by simp)
    have h2 : ‖∏ i : Fin n, ec_cellIndicator W m (u (finRotate n i)) (w.2 i)‖ ≤ 1 :=
      (ec_norm_prod_le (fun i => ec_cellIndicator W m (u (finRotate n i)) (w.2 i)) 1
        (fun i => ec_cellIndicator_norm_le_one W m (u (finRotate n i)) (w.2 i))).trans_eq (by simp)
    nlinarith [norm_nonneg (∏ i : Fin n, ec_cellIndicator W m (v i) (w.1 i)),
      norm_nonneg (∏ i : Fin n, ec_cellIndicator W m (u (finRotate n i)) (w.2 i))]
  haveI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (ec_box W n)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (ec_box_finite W n)
  exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hnorm)

/-- Integrating the cell-constant function term by term: the exact quadrature formula
`∫ ec_cyclicProdStep = ∑ (products of cell averages) * (2 * W / m) ^ (2 * n)`. -/
theorem ec_stepIntegral_eq_sum (W : ℝ) (hW : 0 < W) (m n : ℕ) (A B : ℝ → ℝ → ℂ) :
    ∫ w in ec_box W n, ec_cyclicProdStep W m n A B w =
      ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
        (∏ i : Fin n, ec_cellAvg W m A (u i) (v i) * ec_cellAvg W m B (v i) (u (finRotate n i))) *
          ((2 * W / m : ℝ) : ℂ) ^ (2 * n) := by
  have hInt : ∀ (u v : Fin n → Fin m), MeasureTheory.Integrable
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        (∏ i : Fin n, ec_cellAvg W m A (u i) (v i) * ec_cellAvg W m B (v i) (u (finRotate n i))) *
          ((∏ i : Fin n, ec_cellIndicator W m (v i) (w.1 i)) *
            (∏ i : Fin n, ec_cellIndicator W m (u (finRotate n i)) (w.2 i))))
      (MeasureTheory.volume.restrict (ec_box W n)) :=
    fun u v => (ec_indicatorProd_integrable W u v).const_mul _
  have hbody : (∫ w in ec_box W n, ec_cyclicProdStep W m n A B w)
      = (∫ w in ec_box W n, ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
          (∏ i : Fin n, ec_cellAvg W m A (u i) (v i) * ec_cellAvg W m B (v i) (u (finRotate n i))) *
            ((∏ i : Fin n, ec_cellIndicator W m (v i) (w.1 i)) *
              (∏ i : Fin n, ec_cellIndicator W m (u (finRotate n i)) (w.2 i)))) :=
    MeasureTheory.setIntegral_congr_fun (ec_box_measurable W n) (fun _ _ => rfl)
  rw [hbody, MeasureTheory.integral_finsetSum Finset.univ
    (fun u _ => MeasureTheory.integrable_finsetSum Finset.univ (fun v _ => hInt u v))]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun v _ => hInt u v)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [MeasureTheory.integral_const_mul, ec_indicatorProd_integral W (le_of_lt hW) m n u v]

/-- The exact quadrature identity: the trace of `(C A * C B) ^ n` is the integral of the
piecewise-constant `ec_cyclicProdStep` over the box. -/
theorem ec_trace_eq_stepIntegral (W : ℝ) (hW : 0 < W) (m n : ℕ) (hn : 1 ≤ n)
    (A B : ℝ → ℝ → ℂ) : ((ec_matrix W m A * ec_matrix W m B)^n).trace
      = ∫ w in ec_box W n, ec_cyclicProdStep W m n A B w := by
  rw [ec_trace_exp W m n hn, ec_stepIntegral_eq_sum W hW]
  simp only [ec_matrix_eq_cellAvg W hW, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [show 2 * n = n + n by omega, pow_add]; ring

theorem ec_cyclicProdStep_integrable (W : ℝ) (m n : ℕ) (A B : ℝ → ℝ → ℂ) :
    MeasureTheory.IntegrableOn (ec_cyclicProdStep W m n A B) (ec_box W n) MeasureTheory.volume := by
  apply MeasureTheory.integrable_finsetSum Finset.univ; intro u _
  apply MeasureTheory.integrable_finsetSum Finset.univ; intro v _
  exact (ec_indicatorProd_integrable W u v).const_mul _

theorem ec_cyclicProd_integrable (W : ℝ) (n : ℕ) (A B : ℝ → ℝ → ℂ)
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B)) :
    MeasureTheory.IntegrableOn (ec_cyclicProd n A B) (ec_box W n) MeasureTheory.volume := by
  have hF : Continuous (ec_cyclicProd n A B) := by
    unfold ec_cyclicProd; refine continuous_finsetProd _ (fun i _ => ?_)
    have hf (j : Fin n) : Continuous (fun w : (Fin n → ℝ) × (Fin n → ℝ) => w.1 j) :=
      (continuous_apply j).comp continuous_fst
    have hs (j : Fin n) : Continuous (fun w : (Fin n → ℝ) × (Fin n → ℝ) => w.2 j) :=
      (continuous_apply j).comp continuous_snd
    exact (hA.comp ((hs ((finRotate n).symm i)).prodMk (hf i))).mul
      (hB.comp ((hf i).prodMk (hs i)))
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-W) W)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-W) W))
  have hc : IsCompact S := (isCompact_univ_pi (fun _ => isCompact_Icc)).prod
    (isCompact_univ_pi (fun _ => isCompact_Icc))
  apply (hF.continuousOn.integrableOn_compact hc).mono_set; intro w hw
  exact ⟨Set.pi_mono (fun _ _ => Set.Ioo_subset_Icc_self) hw.1,
    Set.pi_mono (fun _ _ => Set.Ioo_subset_Icc_self) hw.2⟩

/-- Uniform convergence on a set of finite measure gives convergence of the integrals:
the integrals of `ec_cyclicProdStep` tend to the integral of `ec_cyclicProd`. -/
theorem ec_stepIntegrals_tendsto (W : ℝ) (hW : 0 < W) (n : ℕ) (A B : ℝ → ℝ → ℂ)
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B)) :
    Filter.Tendsto (fun m : ℕ => ∫ w in ec_box W n, ec_cyclicProdStep W m n A B w) Filter.atTop
      (nhds (∫ w in ec_box W n, ec_cyclicProd n A B w)) := by
  have hc : IsCompact (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn hB.continuousOn; let M := max 0 (max a b)
  have hMA (x : ℝ) (hx : x ∈ Set.Icc (-W) W) (y : ℝ) (hy : y ∈ Set.Icc (-W) W) :
      ‖A x y‖ ≤ M := (ha (x,y) ⟨hx, hy⟩).trans ((le_max_left a b).trans (le_max_right 0 _))
  have hMB (x : ℝ) (hx : x ∈ Set.Icc (-W) W) (y : ℝ) (hy : y ∈ Set.Icc (-W) W) :
      ‖B x y‖ ≤ M := (hb (x,y) ⟨hx, hy⟩).trans ((le_max_right a b).trans (le_max_right 0 _))
  let μ := MeasureTheory.volume.restrict (ec_box W n)
  letI : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.mpr
    (ec_box_finite W n)
  let C : ℝ := (n : ℝ) * (2 * M) * (M * M) ^ (n - 1) * μ.real Set.univ; have hC : 0 ≤ C := by dsimp [C]; positivity
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_); let e := ε / (C + 1)
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [ec_cyclicProdStep_error hW n A B hA hB M (le_max_left 0 _) hMA hMB e he] with m hm
  rw [dist_eq_norm, ← MeasureTheory.integral_sub (ec_cyclicProdStep_integrable W m n A B)
    (ec_cyclicProd_integrable W n A B hA hB)]
  have hae : ∀ᵐ w ∂μ, ‖ec_cyclicProdStep W m n A B w - ec_cyclicProd n A B w‖
      ≤ (n : ℝ) * (2 * M * e) * (M * M) ^ (n - 1) :=
    (MeasureTheory.ae_restrict_mem (ec_box_measurable W n)).mono hm
  calc
    _ ≤ ((n : ℝ) * (2 * M * e) * (M * M) ^ (n - 1)) * μ.real Set.univ :=
      MeasureTheory.norm_integral_le_of_norm_le_const hae
    _ = e * C := by dsimp only [C]; ring
    _ < ε := by
      have heq : e * (C + 1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith

theorem main : ∀ (W : ℝ), 0 < W → ∀ (n : ℕ), 1 ≤ n → ∀ (A B : ℝ → ℝ → ℂ),
  Continuous (fun p : ℝ × ℝ => A p.1 p.2) → Continuous (fun p : ℝ × ℝ => B p.1 p.2) →
  let C : (m : ℕ) → (ℝ → ℝ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun m K i j =>
    ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
        ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y
  Filter.Tendsto (fun m : ℕ => ((C m A * C m B) ^ n).trace) Filter.atTop
    (nhds (∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
      ∏ i : Fin n, A (w.2 ((finRotate n).symm i)) (w.1 i) * B (w.1 i) (w.2 i))) := by
  intro W hW n hn A B hA hB; change Filter.Tendsto (fun m : ℕ => ((ec_matrix W m A * ec_matrix W m B) ^ n).trace)
    Filter.atTop (nhds (∫ w in ec_box W n, ec_cyclicProd n A B w))
  refine (ec_stepIntegrals_tendsto W hW n A B hA hB).congr' ?_
  exact Filter.Eventually.of_forall (fun m => (ec_trace_eq_stepIntegral W hW m n hn A B).symm)

end SphereLib.Internal.Interval.ExponentialCellTraceFormula.ExponentialCellTraceRepresentation
