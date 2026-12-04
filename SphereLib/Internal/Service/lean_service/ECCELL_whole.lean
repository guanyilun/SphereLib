import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Service.lean_service.KFORM_whole
import SphereLib.Internal.Service.lean_service.ECFC_whole

/-! leaf ECCELL_whole of blueprint ECCELL -/

namespace SphereLib.Internal.Service.lean_service.ECCELL_whole

-- Helpers for ECCELL_whole: cell compression and the cyclic quadrature.
-- All names fully qualified; no namespace/open/instance/attribute.

noncomputable def ec_lo (W : ℝ) (m : ℕ) (i : ℕ) : ℝ := -W + 2 * W * (i : ℝ) / m
noncomputable def ec_hi (W : ℝ) (m : ℕ) (i : ℕ) : ℝ := -W + 2 * W * ((i : ℝ) + 1) / m

noncomputable def ec_C (W : ℝ) (m : ℕ) (K : ℝ → ℝ → ℂ) : Matrix (Fin m) (Fin m) ℂ := fun i j =>
  ((m / (2 * W) : ℝ) : ℂ) *
    ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
      ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y

noncomputable def ec_iv (W : ℝ) (m : ℕ) (p : Fin m) : Set ℝ :=
  Set.Ico (ec_lo W m p.val) (ec_hi W m p.val)

noncomputable def ec_ind (W : ℝ) (m : ℕ) (p : Fin m) : ℝ → ℂ :=
  (ec_iv W m p).indicator (fun _ => (1 : ℂ))

noncomputable def ec_avg (W : ℝ) (m : ℕ) (K : ℝ → ℝ → ℂ) (p q : Fin m) : ℂ :=
  ((m / (2 * W) : ℝ) : ℂ) ^ 2 *
    ∫ x in ec_lo W m p.val..ec_hi W m p.val, ∫ y in ec_lo W m q.val..ec_hi W m q.val, K x y

noncomputable def ec_dom (W : ℝ) (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
    (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W))

noncomputable def ec_F (W : ℝ) (n : ℕ) (A B : ℝ → ℝ → ℂ) : (Fin n → ℝ) × (Fin n → ℝ) → ℂ := fun w =>
  ∏ i : Fin n, A (w.2 ((finRotate n).symm i)) (w.1 i) * B (w.1 i) (w.2 i)

noncomputable def ec_Fm (W : ℝ) (m n : ℕ) (A B : ℝ → ℝ → ℂ) : (Fin n → ℝ) × (Fin n → ℝ) → ℂ :=
  fun w => ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
    (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i))) *
      ((∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
        (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i)))

/-! ## Basic cell arithmetic -/

theorem ec_hi_eq (W : ℝ) (m : ℕ) (i : ℕ) : ec_hi W m i = ec_lo W m i + 2 * W / m := by
  unfold ec_lo ec_hi
  rw [mul_add, add_div]
  ring

theorem ec_lo_le_hi {W : ℝ} (hW : 0 ≤ W) (m : ℕ) (i : ℕ) : ec_lo W m i ≤ ec_hi W m i := by
  rw [ec_hi_eq]
  have h : (0:ℝ) ≤ 2 * W / m := by positivity
  linarith

theorem ec_lo_ge {W : ℝ} (hW : 0 ≤ W) (m : ℕ) (i : ℕ) : -W ≤ ec_lo W m i := by
  unfold ec_lo
  have h : (0:ℝ) ≤ 2 * W * (i : ℝ) / m := by positivity
  linarith

theorem ec_hi_le {W : ℝ} (hW : 0 ≤ W) {m : ℕ} (i : ℕ) (hi : i + 1 ≤ m) : ec_hi W m i ≤ W := by
  have hm : (0:ℝ) < m := by
    norm_cast
    omega
  have h1' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  have hnn : (0:ℝ) ≤ 2 * W := by positivity
  have h2 : 2 * W * ((i : ℝ) + 1) / m ≤ 2 * W := by
    rw [div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left h1' hnn
  unfold ec_hi
  linarith

theorem ec_iv_subset {W : ℝ} (hW : 0 ≤ W) {m : ℕ} (p : Fin m) : ec_iv W m p ⊆ Set.Ico (-W) W :=
  Set.Ico_subset_Ico (ec_lo_ge hW m p.val) (ec_hi_le hW p.val (by omega))

theorem ec_iv_mem_unique {W : ℝ} (hW : 0 ≤ W) {m : ℕ} (p q : Fin m) (t : ℝ)
    (hp : t ∈ ec_iv W m p) (hq : t ∈ ec_iv W m q) : p = q := by
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  by_contra hne
  have hpn : p.val ≠ q.val := fun he => hne (Fin.eq_of_val_eq he)
  have key : ∀ (i j : ℕ), i < j → ec_hi W m i ≤ ec_lo W m j := by
    intro i j hij
    have hj : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hnn : (0:ℝ) ≤ 2 * W / m := by positivity
    have hmul := mul_le_mul_of_nonneg_left hj hnn
    rw [mul_add, mul_one] at hmul
    have e1 : (2 * W / m : ℝ) * (i : ℝ) = 2 * W * (i : ℝ) / m := div_mul_eq_mul_div _ _ _
    have e2 : (2 * W / m : ℝ) * (j : ℝ) = 2 * W * (j : ℝ) / m := div_mul_eq_mul_div _ _ _
    rw [e1, e2] at hmul
    rw [ec_hi_eq]
    unfold ec_lo
    linarith
  by_cases hlt : p.val < q.val
  · have hkey := key p.val q.val hlt
    linarith
  · have hlt' : q.val < p.val := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hpn)
    have hkey := key q.val p.val hlt'
    linarith

theorem ec_smul_one (r : ℝ) : (r : ℝ) • (1 : ℂ) = ((r : ℝ) : ℂ) := by
  rw [Complex.real_smul, mul_one]

theorem ec_iv_integral (W : ℝ) (m : ℕ) (p : Fin m) (hW : 0 ≤ W) :
    ∫ x in Set.Ioo (-W) W, ec_ind W m p x = ((2 * W / m : ℝ) : ℂ) := by
  have hiv : MeasurableSet (ec_iv W m p) := by
    change MeasurableSet (Set.Ico (ec_lo W m p.val) (ec_hi W m p.val))
    exact measurableSet_Ico
  have hsm : MeasurableSet (Set.Ico (-W) W) := measurableSet_Ico
  have hsub : ec_iv W m p ⊆ Set.Ico (-W) W := ec_iv_subset hW p
  have hconv : (∫ x in Set.Ioo (-W) W, ec_ind W m p x) = (∫ x in Set.Ico (-W) W, ec_ind W m p x) :=
    MeasureTheory.setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ico (a := -W) (b := W))
  rw [hconv]
  change (∫ x in Set.Ico (-W) W, (ec_iv W m p).indicator (fun _ => (1 : ℂ)) x) = ((2 * W / m : ℝ) : ℂ)
  rw [MeasureTheory.setIntegral_indicator hiv,
    Set.inter_eq_right.mpr hsub, MeasureTheory.setIntegral_const, ec_smul_one]
  change ((MeasureTheory.volume.real
      (Set.Ico (ec_lo W m p.val) (ec_hi W m p.val)) : ℝ) : ℂ) = ((2 * W / m : ℝ) : ℂ)
  rw [Real.volume_real_Ico_of_le (ec_lo_le_hi hW m p.val), ec_hi_eq]
  push_cast
  ring

theorem ec_ind_sum_one {W : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.Ioo (-W) W) :
    ∑ p : Fin m, ec_ind W m p t = 1 := by
  have hex : ∃ q : Fin m, t ∈ ec_iv W m q := by
    have hW0 : (0:ℝ) < 2 * W := by positivity
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
    let a : ℝ := m * (t + W) / (2 * W)
    have ha0 : 0 < a := by
      have : (0:ℝ) < t + W := by rcases ht with ⟨h1, _⟩; linarith
      unfold a
      positivity
    have ha1 : a < m := by
      have h1 : t + W < 2 * W := by rcases ht with ⟨_, h2⟩; linarith
      unfold a
      rw [div_lt_iff₀ hW0]
      exact mul_lt_mul_of_pos_left h1 hm0
    have hfl : Nat.floor a < m := by
      have h1 : (Nat.floor a : ℝ) ≤ a := Nat.floor_le (le_of_lt ha0)
      have h2 : (Nat.floor a : ℝ) < m := lt_of_le_of_lt h1 ha1
      exact_mod_cast h2
    refine ⟨⟨Nat.floor a, hfl⟩, ?_⟩
    change t ∈ Set.Ico (ec_lo W m (Nat.floor a)) (ec_hi W m (Nat.floor a))
    have hle : (-W + 2 * W * (Nat.floor a : ℝ) / m : ℝ) ≤ t := by
      have h1 : 2 * W * (Nat.floor a : ℝ) ≤ 2 * W * a :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (le_of_lt ha0)) (by positivity)
      have h2 : 2 * W * (Nat.floor a : ℝ) / m ≤ 2 * W * a / m :=
        div_le_div_of_nonneg_right h1 (Nat.cast_nonneg m)
      have heq : (-W + 2 * W * a / m : ℝ) = t := by
        unfold a
        field_simp [hW.ne', ne_of_gt hm0]
        ring
      linarith
    have hlt : t < -W + 2 * W * ((Nat.floor a : ℝ) + 1) / m := by
      have h1 : 2 * W * a < 2 * W * ((Nat.floor a : ℝ) + 1) :=
        mul_lt_mul_of_pos_left (Nat.lt_floor_add_one a) (by positivity)
      have h2 : 2 * W * a / m < 2 * W * ((Nat.floor a : ℝ) + 1) / m :=
        div_lt_div_of_pos_right h1 (Nat.cast_pos.mpr hm)
      have heq : (-W + 2 * W * a / m : ℝ) = t := by
        unfold a
        field_simp [hW.ne', ne_of_gt hm0]
        ring
      linarith
    unfold ec_lo ec_hi
    exact ⟨hle, hlt⟩
  rcases hex with ⟨q, hq⟩
  have hterm : ∀ p : Fin m, ec_ind W m p t = if p = q then (1 : ℂ) else 0 := by
    intro p
    by_cases hp : p = q
    · have hmem : t ∈ ec_iv W m p := by rw [hp]; exact hq
      change (ec_iv W m p).indicator (fun _ => (1 : ℂ)) t = if p = q then (1 : ℂ) else 0
      rw [Set.indicator_of_mem hmem, hp]
      simp
    · have hne : ¬ t ∈ ec_iv W m p := fun hh => hp (ec_iv_mem_unique (le_of_lt hW) p q t hh hq)
      change (ec_iv W m p).indicator (fun _ => (1 : ℂ)) t = if p = q then (1 : ℂ) else 0
      rw [Set.indicator_of_notMem hne]
      simp [hp]
  have hconv : (∑ p : Fin m, ec_ind W m p t) = (∑ p : Fin m, (if p = q then (1 : ℂ) else 0)) :=
    Finset.sum_congr rfl (fun p _ => hterm p)
  rw [hconv, Fintype.sum_eq_single q (fun p hp => if_neg hp), if_pos rfl]

/-! ## Stage 2: trace expansion and cell-box integrals -/

theorem ec_trace_exp (W : ℝ) (m n : ℕ) (hn : 1 ≤ n) (A B : ℝ → ℝ → ℂ) :
    (((ec_C W m A) * (ec_C W m B)) ^ n).trace =
      ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
        (∏ i : Fin n, ec_C W m A (u i) (v i)) *
          (∏ i : Fin n, ec_C W m B (v i) (u (finRotate n i))) :=
  SphereLib.Internal.Service.lean_service.KFORM_whole.kform_matrix_match
    (fun i j => ec_C W m A i j) (fun i j => ec_C W m B i j) (ec_C W m A) (ec_C W m B)
    (fun _ _ => rfl) (fun _ _ => rfl) n
    (SphereLib.Internal.Service.lean_service.KFORM_whole.kform_trace_cyclic (ec_C W m A * ec_C W m B) n hn)

theorem ec_C_eq_avg (W : ℝ) (hW : 0 < W) (m : ℕ) (K : ℝ → ℝ → ℂ) (p q : Fin m) :
    ec_C W m K p q = ((2 * W / m : ℝ) : ℂ) * ec_avg W m K p q := by
  have heqR : (m / (2 * W) : ℝ) = (2 * W / m : ℝ) * ((m / (2 * W) : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    · have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hW0 : (2 * W : ℝ) ≠ 0 := by positivity
      field_simp [hW.ne', hm0, hW0]
      try ring
  have heq : ((m / (2 * W) : ℝ) : ℂ) = ((2 * W / m : ℝ) : ℂ) * ((m / (2 * W) : ℝ) : ℂ) ^ 2 := by
    have h1 : ((2 * W / m : ℝ) : ℂ) * ((m / (2 * W) : ℝ) : ℂ) ^ 2
        = (((2 * W / m : ℝ) * ((m / (2 * W) : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [h1]
    exact congrArg (fun t : ℝ => (t : ℂ)) heqR
  unfold ec_avg ec_C ec_lo ec_hi
  rw [← mul_assoc, ← heq]

theorem ec_box_integral (W : ℝ) (hW : 0 ≤ W) (m n : ℕ) (u v : Fin n → Fin m) :
    ∫ w in ec_dom W n, (∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
        (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i)) =
      ((2 * W / m : ℝ) : ℂ) ^ (2 * n) := by
  have hdom : ec_dom W n = (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) := rfl
  rw [hdom]
  rw [← SphereLib.Internal.Service.lean_service.ECFC_whole.ecfc_prod_split (s := Set.Ioo (-W) W)
    (t := Set.Ioo (-W) W) (fun i : Fin n => ec_ind W m (v i))
    (fun i : Fin n => ec_ind W m (u (finRotate n i)))]
  have h1 : (∏ i : Fin n, ∫ x in Set.Ioo (-W) W, ec_ind W m (v i) x) = ((2 * W / m : ℝ) : ℂ) ^ n := by
    have h1' : ∀ i : Fin n, ∫ x in Set.Ioo (-W) W, ec_ind W m (v i) x = ((2 * W / m : ℝ) : ℂ) :=
      fun i => ec_iv_integral W m (v i) hW
    rw [Finset.prod_congr rfl (fun i _ => h1' i), Finset.prod_const, Finset.card_fin]
  have h2 : (∏ i : Fin n, ∫ y in Set.Ioo (-W) W, ec_ind W m (u (finRotate n i)) y) =
      ((2 * W / m : ℝ) : ℂ) ^ n := by
    have h2' : ∀ i : Fin n, ∫ y in Set.Ioo (-W) W, ec_ind W m (u (finRotate n i)) y =
        ((2 * W / m : ℝ) : ℂ) := fun i => ec_iv_integral W m (u (finRotate n i)) hW
    rw [Finset.prod_congr rfl (fun i _ => h2' i), Finset.prod_const, Finset.card_fin]
  rw [h1, h2, ← pow_add]
  congr 1
  omega

/-! ## Stage 3: pointwise evaluation of the cell sum -/

theorem ec_ind_eq_ite {W : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.Ioo (-W) W)
    (q : Fin m) (hq : t ∈ ec_iv W m q) (p : Fin m) :
    ec_ind W m p t = if p = q then (1 : ℂ) else 0 := by
  change (ec_iv W m p).indicator (fun _ => (1 : ℂ)) t = if p = q then (1 : ℂ) else 0
  by_cases hp : p = q
  · have hmem : t ∈ ec_iv W m p := by rw [hp]; exact hq
    rw [Set.indicator_of_mem hmem (fun _ => (1 : ℂ))]
    simp [hp]
  · have hne : ¬ t ∈ ec_iv W m p := fun hh => hp (ec_iv_mem_unique (le_of_lt hW) p q t hh hq)
    rw [Set.indicator_of_notMem hne (fun _ => (1 : ℂ))]
    simp [hp]

theorem ec_prod_ite {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (∏ i : Fin n, (if P i then (1 : ℂ) else 0)) = (if ∀ i, P i then (1 : ℂ) else 0) := by
  by_cases h : ∀ i, P i
  · have h1 : (∏ i : Fin n, (if P i then (1 : ℂ) else 0)) = (∏ i : Fin n, (1 : ℂ)) :=
      Finset.prod_congr rfl (fun i _ => if_pos (h i))
    rw [h1, Finset.prod_const, if_pos h]
    simp
  · rcases not_forall.mp h with ⟨i₀, hi₀⟩
    have hz : (∏ i : Fin n, (if P i then (1 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
    rw [hz, if_neg h]

theorem ec_norm_prod_le {k : ℕ} (f : Fin k → ℂ) (M : ℝ) (hM : ∀ i, ‖f i‖ ≤ M) :
    ‖∏ i : Fin k, f i‖ ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, norm_mul]
    have h1 : ‖∏ i : Fin k, f i.succ‖ ≤ M ^ k := ih (fun i => f i.succ) (fun i => hM i.succ)
    have h2 : ‖f 0‖ * ‖∏ i : Fin k, f i.succ‖ ≤ M * M ^ k :=
      mul_le_mul (hM 0) h1 (norm_nonneg _) (le_trans (norm_nonneg _) (hM 0))
    refine le_trans h2 ?_
    rw [pow_succ, mul_comm]

theorem ec_prod_diff {k : ℕ} (f g : Fin k → ℂ) (δ M : ℝ) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hd : ∀ i, ‖f i - g i‖ ≤ δ) (hf : ∀ i, ‖f i‖ ≤ M) (hg : ∀ i, ‖g i‖ ≤ M) :
    ‖(∏ i : Fin k, f i) - (∏ i : Fin k, g i)‖ ≤ (k : ℝ) * δ * M ^ (k - 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hfs : (∏ i : Fin (k + 1), f i) = f 0 * (∏ i : Fin k, f i.succ) := by
      rw [Fin.prod_univ_succ]
    have hgs : (∏ i : Fin (k + 1), g i) = g 0 * (∏ i : Fin k, g i.succ) := by
      rw [Fin.prod_univ_succ]
    rw [hfs, hgs]
    have h1 : ‖f 0 * (∏ i : Fin k, f i.succ) - f 0 * (∏ i : Fin k, g i.succ)‖ ≤
        M * ((k : ℝ) * δ * M ^ (k - 1)) := by
      have e : f 0 * (∏ i : Fin k, f i.succ) - f 0 * (∏ i : Fin k, g i.succ)
          = f 0 * ((∏ i : Fin k, f i.succ) - (∏ i : Fin k, g i.succ)) := by ring
      rw [e, norm_mul]
      exact mul_le_mul (hf 0)
        (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hd i.succ)
          (fun i => hf i.succ) (fun i => hg i.succ))
        (norm_nonneg _) (le_trans (norm_nonneg _) (hf 0))
    have h2 : ‖f 0 * (∏ i : Fin k, g i.succ) - g 0 * (∏ i : Fin k, g i.succ)‖ ≤ δ * M ^ k := by
      have e : f 0 * (∏ i : Fin k, g i.succ) - g 0 * (∏ i : Fin k, g i.succ)
          = (f 0 - g 0) * (∏ i : Fin k, g i.succ) := by ring
      rw [e, norm_mul]
      have hb := ec_norm_prod_le (fun i : Fin k => g i.succ) M (fun i => hg i.succ)
      exact mul_le_mul (hd 0) hb (norm_nonneg _) hδ
    have hsum : ‖f 0 * (∏ i : Fin k, f i.succ) - g 0 * (∏ i : Fin k, g i.succ)‖ ≤
        ‖f 0 * (∏ i : Fin k, f i.succ) - f 0 * (∏ i : Fin k, g i.succ)‖ +
        ‖f 0 * (∏ i : Fin k, g i.succ) - g 0 * (∏ i : Fin k, g i.succ)‖ :=
      calc
        ‖f 0 * (∏ i : Fin k, f i.succ) - g 0 * (∏ i : Fin k, g i.succ)‖
            = ‖(f 0 * (∏ i : Fin k, f i.succ) - f 0 * (∏ i : Fin k, g i.succ)) +
                (f 0 * (∏ i : Fin k, g i.succ) - g 0 * (∏ i : Fin k, g i.succ))‖ := by
                congr 1
                ring
        _ ≤ ‖f 0 * (∏ i : Fin k, f i.succ) - f 0 * (∏ i : Fin k, g i.succ)‖ +
            ‖f 0 * (∏ i : Fin k, g i.succ) - g 0 * (∏ i : Fin k, g i.succ)‖ := norm_add_le _ _
    refine le_trans hsum (le_trans (add_le_add h1 h2) ?_)
    have hpow : M * ((k : ℝ) * δ * M ^ (k - 1)) + δ * M ^ k
        = ((k : ℝ) + 1) * δ * M ^ ((k + 1) - 1) := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp
      · have hkk : M * M ^ (k - 1) = M ^ k := by
          rw [mul_comm, ← pow_succ, show (k - 1) + 1 = k by omega]
        have e1 : M * ((k : ℝ) * δ * M ^ (k - 1)) = ((k : ℝ) * δ) * (M * M ^ (k - 1)) := by ring
        rw [e1, hkk]
        have e2 : ((k + 1) - 1 : ℕ) = k := by omega
        rw [e2]
        ring
    rw [hpow]
    exact_mod_cast le_rfl

/-! ## Stage 4: the integral of the cell-constant function -/

theorem ec_ind_measurable (W : ℝ) (m : ℕ) (p : Fin m) : Measurable (ec_ind W m p) := by
  have hiv : MeasurableSet (ec_iv W m p) := by
    change MeasurableSet (Set.Ico (ec_lo W m p.val) (ec_hi W m p.val))
    exact measurableSet_Ico
  change Measurable (Set.indicator (ec_iv W m p) (fun _ => (1 : ℂ)))
  exact Measurable.indicator measurable_const hiv

theorem ec_ind_norm_le_one (W : ℝ) (m : ℕ) (p : Fin m) (t : ℝ) : ‖ec_ind W m p t‖ ≤ 1 := by
  change ‖(ec_iv W m p).indicator (fun _ => (1 : ℂ)) t‖ ≤ 1
  by_cases h : t ∈ ec_iv W m p
  · rw [Set.indicator_of_mem h (fun _ => (1 : ℂ))]
    simp
  · rw [Set.indicator_of_notMem h (fun _ => (1 : ℂ))]
    simp

theorem ec_indProd_measurable {n m : ℕ} (W : ℝ) (u v : Fin n → Fin m) :
    Measurable (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      (∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
        (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i))) := by
  apply Measurable.mul
  · refine Finset.measurable_prod Finset.univ (fun i _ => ?_)
    exact (ec_ind_measurable W m (v i)).comp
      ((measurable_pi_apply i).comp measurable_fst)
  · refine Finset.measurable_prod Finset.univ (fun i _ => ?_)
    exact (ec_ind_measurable W m (u (finRotate n i))).comp
      ((measurable_pi_apply i).comp measurable_snd)

theorem ec_indProd_norm_le_one {n m : ℕ} (W : ℝ) (u v : Fin n → Fin m)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    ‖(∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
      (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i))‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖∏ i : Fin n, ec_ind W m (v i) (w.1 i)‖ ≤ 1 :=
    (ec_norm_prod_le (fun i => ec_ind W m (v i) (w.1 i)) 1
      (fun i => ec_ind_norm_le_one W m (v i) (w.1 i))).trans_eq (by simp)
  have h2 : ‖∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i)‖ ≤ 1 :=
    (ec_norm_prod_le (fun i => ec_ind W m (u (finRotate n i)) (w.2 i)) 1
      (fun i => ec_ind_norm_le_one W m (u (finRotate n i)) (w.2 i))).trans_eq (by simp)
  nlinarith [norm_nonneg (∏ i : Fin n, ec_ind W m (v i) (w.1 i)),
    norm_nonneg (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i))]

theorem ec_indProd_integrable {n m : ℕ} (W : ℝ) (u v : Fin n → Fin m) :
    MeasureTheory.IntegrableOn
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        (∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
          (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i)))
      (ec_dom W n) MeasureTheory.volume := by
  have hfin : MeasureTheory.volume (ec_dom W n) ≠ ⊤ := by
    have hF : (MeasureTheory.volume : MeasureTheory.Measure ((Fin n → ℝ) × (Fin n → ℝ))) =
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)).prod
          (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))) := rfl
    have hdom : ec_dom W n = (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) := rfl
    rw [hdom, hF, MeasureTheory.Measure.prod_prod, MeasureTheory.volume_pi_pi]
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.prod_ne_top (fun i _ => ne_of_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
    · exact ENNReal.prod_ne_top (fun i _ => ne_of_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
  haveI hIF : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (ec_dom W n)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr hfin
  refine MeasureTheory.Integrable.of_bound (ec_indProd_measurable W u v).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => ?_)
  exact ec_indProd_norm_le_one W u v z

theorem ec_dom_finite (W : ℝ) (n : ℕ) : MeasureTheory.volume (ec_dom W n) ≠ ⊤ := by
  have hF : (MeasureTheory.volume : MeasureTheory.Measure ((Fin n → ℝ) × (Fin n → ℝ))) =
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)).prod
        (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))) := rfl
  have hdom : ec_dom W n = (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) := rfl
  rw [hdom, hF, MeasureTheory.Measure.prod_prod, MeasureTheory.volume_pi_pi]
  refine ENNReal.mul_ne_top ?_ ?_
  · exact ENNReal.prod_ne_top (fun i _ => ne_of_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
  · exact ENNReal.prod_ne_top (fun i _ => ne_of_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))

theorem ec_Fm_integral (W : ℝ) (hW : 0 < W) (m n : ℕ) (A B : ℝ → ℝ → ℂ) :
    ∫ w in ec_dom W n, ec_Fm W m n A B w = ((2 * W / m : ℝ) : ℂ) ^ (2 * n) *
      ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
        (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i))) := by
  haveI hIF : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (ec_dom W n)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (ec_dom_finite W n)
  have hInt : ∀ (u v : Fin n → Fin m), MeasureTheory.Integrable
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i))) *
          ((∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
            (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i))))
      (MeasureTheory.volume.restrict (ec_dom W n)) := by
    intro u v
    exact (ec_indProd_integrable W u v).const_mul
      (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i)))
  have hSum : (∫ w in ec_dom W n, ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
        (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i))) *
          ((∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
            (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i)))) =
      (∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
        ∫ w in ec_dom W n,
          (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i))) *
            ((∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
              (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i)))) := by
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (fun u _ => MeasureTheory.integrable_finsetSum Finset.univ (fun v _ => hInt u v))]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun v _ => hInt u v)]
  have hbody : (∫ w in ec_dom W n, ec_Fm W m n A B w) =
      (∫ w in ec_dom W n, ∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
        (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i))) *
          ((∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
            (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i)))) := by
    refine MeasureTheory.setIntegral_congr_fun ?_ (fun w _ => ?_)
    · exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod
        (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo))
    · rfl
  rw [hbody, hSum]
  have hterm : ∀ u v : Fin n → Fin m,
      (∫ w in ec_dom W n,
          (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i))) *
            ((∏ i : Fin n, ec_ind W m (v i) (w.1 i)) *
              (∏ i : Fin n, ec_ind W m (u (finRotate n i)) (w.2 i)))) =
        (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i))) *
          ((2 * W / m : ℝ) : ℂ) ^ (2 * n) := by
    intro u v
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact ec_box_integral W (le_of_lt hW) m n u v
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hterm u v))]
  have hA : ((∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
      (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i)))) *
      ((2 * W / m : ℝ) : ℂ) ^ (2 * n)) =
      (∑ u : Fin n → Fin m, ∑ v : Fin n → Fin m,
      (∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i))) *
        ((2 * W / m : ℝ) : ℂ) ^ (2 * n)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_mul]
  rw [← hA, mul_comm]

/-! ## Stage 5: evaluation of the cell-constant function at a point -/

theorem ec_ind_prod_ite {n m : ℕ} (W : ℝ) (hW : 0 < W) (hm : 0 < m) (x : Fin n → ℝ)
    (v₀ v : Fin n → Fin m) (hx : ∀ i : Fin n, x i ∈ Set.Ioo (-W) W)
    (hv : ∀ i : Fin n, x i ∈ ec_iv W m (v₀ i)) :
    (∏ i : Fin n, ec_ind W m (v i) (x i)) = if v = v₀ then (1 : ℂ) else 0 := by
  have h1 : (∏ i : Fin n, ec_ind W m (v i) (x i)) =
      (∏ i : Fin n, (if v i = v₀ i then (1 : ℂ) else 0)) :=
    Finset.prod_congr rfl (fun i _ => ec_ind_eq_ite hW hm (hx i) (v₀ i) (hv i) (v i))
  rw [h1, ec_prod_ite]
  have hiff : (∀ i : Fin n, v i = v₀ i) ↔ (v = v₀) :=
    ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp only [hiff]

theorem ec_Fm_eval (W : ℝ) (hW : 0 < W) (m : ℕ) (hm : 0 < m) (n : ℕ) (A B : ℝ → ℝ → ℂ)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) (hw : w ∈ ec_dom W n)
    (u v : Fin n → Fin m)
    (hu : ∀ i : Fin n, w.2 i ∈ ec_iv W m (u (finRotate n i)))
    (hv : ∀ i : Fin n, w.1 i ∈ ec_iv W m (v i)) :
    ec_Fm W m n A B w =
      ∏ i : Fin n, ec_avg W m A (u i) (v i) * ec_avg W m B (v i) (u (finRotate n i)) := by
  have hmem1 : ∀ i : Fin n, w.1 i ∈ Set.Ioo (-W) W := fun i => (Set.mem_pi.mp hw.1) i (Set.mem_univ i)
  have hmem2 : ∀ i : Fin n, w.2 i ∈ Set.Ioo (-W) W := fun i => (Set.mem_pi.mp hw.2) i (Set.mem_univ i)
  have hP : ∀ v' : Fin n → Fin m,
      (∏ i : Fin n, ec_ind W m (v' i) (w.1 i)) = if v' = v then (1 : ℂ) else 0 :=
    fun v' => ec_ind_prod_ite W hW hm (fun i => w.1 i) v v' hmem1 hv
  have hQ : ∀ u' : Fin n → Fin m,
      (∏ i : Fin n, ec_ind W m (u' (finRotate n i)) (w.2 i)) = if u' = u then (1 : ℂ) else 0 := by
    intro u'
    have h2 : (∏ i : Fin n, ec_ind W m (u' (finRotate n i)) (w.2 i)) =
        (∏ j : Fin n, ec_ind W m (u' j) (w.2 ((finRotate n).symm j))) := by
      refine Eq.trans (Finset.prod_congr rfl (fun i _ => ?_)) (Equiv.prod_comp (finRotate n)
        (fun j : Fin n => ec_ind W m (u' j) (w.2 ((finRotate n).symm j))))
      exact congrArg (fun t : ℝ => ec_ind W m (u' (finRotate n i)) t)
        (congrArg w.2 (Equiv.symm_apply_apply (finRotate n) i).symm)
    rw [h2]
    refine ec_ind_prod_ite W hW hm (fun j => w.2 ((finRotate n).symm j)) u u' ?_ ?_
    · intro j
      have := hmem2 ((finRotate n).symm j)
      simpa using this
    · intro j
      have := hu ((finRotate n).symm j)
      have hkey : (finRotate n) ((finRotate n).symm j) = j := Equiv.apply_symm_apply _ _
      rwa [hkey] at this
  unfold ec_Fm
  rw [Finset.sum_congr rfl (fun u' _ => Finset.sum_congr rfl (fun v' _ => by rw [hP, hQ]))]
  have hinner : ∀ u' : Fin n → Fin m,
      (∑ v' : Fin n → Fin m,
        (∏ i : Fin n, ec_avg W m A (u' i) (v' i) * ec_avg W m B (v' i) (u' (finRotate n i))) *
          ((if v' = v then (1 : ℂ) else 0) * (if u' = u then (1 : ℂ) else 0)))
        = (if u' = u then (1 : ℂ) else 0) *
          (∏ i : Fin n, ec_avg W m A (u' i) (v i) * ec_avg W m B (v i) (u' (finRotate n i))) := by
    intro u'
    rw [Fintype.sum_eq_single v]
    · rw [if_pos rfl]
      ring
    · intro v' hv'
      rw [if_neg hv']
      ring
  rw [Finset.sum_congr rfl (fun u' _ => hinner u')]
  rw [Fintype.sum_eq_single u]
  · rw [if_pos rfl]
    ring
  · intro u' hu'
    rw [if_neg hu']
    ring

/-! ## Stage 6: uniform continuity and cell-average approximation -/

theorem ec_ex_cell {W : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m) (t : ℝ) (ht : t ∈ Set.Ioo (-W) W) :
    ∃ q : Fin m, t ∈ ec_iv W m q := by
    have hW0 : (0:ℝ) < 2 * W := by positivity
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
    let a : ℝ := m * (t + W) / (2 * W)
    have ha0 : 0 < a := by
      have : (0:ℝ) < t + W := by rcases ht with ⟨h1, _⟩; linarith
      unfold a
      positivity
    have ha1 : a < m := by
      have h1 : t + W < 2 * W := by rcases ht with ⟨_, h2⟩; linarith
      unfold a
      rw [div_lt_iff₀ hW0]
      exact mul_lt_mul_of_pos_left h1 hm0
    have hfl : Nat.floor a < m := by
      have h1 : (Nat.floor a : ℝ) ≤ a := Nat.floor_le (le_of_lt ha0)
      have h2 : (Nat.floor a : ℝ) < m := lt_of_le_of_lt h1 ha1
      exact_mod_cast h2
    refine ⟨⟨Nat.floor a, hfl⟩, ?_⟩
    change t ∈ Set.Ico (ec_lo W m (Nat.floor a)) (ec_hi W m (Nat.floor a))
    have hle : (-W + 2 * W * (Nat.floor a : ℝ) / m : ℝ) ≤ t := by
      have h1 : 2 * W * (Nat.floor a : ℝ) ≤ 2 * W * a :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (le_of_lt ha0)) (by positivity)
      have h2 : 2 * W * (Nat.floor a : ℝ) / m ≤ 2 * W * a / m :=
        div_le_div_of_nonneg_right h1 (Nat.cast_nonneg m)
      have heq : (-W + 2 * W * a / m : ℝ) = t := by
        unfold a
        field_simp [hW.ne', ne_of_gt hm0]
        ring
      linarith
    have hlt : t < -W + 2 * W * ((Nat.floor a : ℝ) + 1) / m := by
      have h1 : 2 * W * a < 2 * W * ((Nat.floor a : ℝ) + 1) :=
        mul_lt_mul_of_pos_left (Nat.lt_floor_add_one a) (by positivity)
      have h2 : 2 * W * a / m < 2 * W * ((Nat.floor a : ℝ) + 1) / m :=
        div_lt_div_of_pos_right h1 (Nat.cast_pos.mpr hm)
      have heq : (-W + 2 * W * a / m : ℝ) = t := by
        unfold a
        field_simp [hW.ne', ne_of_gt hm0]
        ring
      linarith
    unfold ec_lo ec_hi
    exact ⟨hle, hlt⟩

theorem ec_uc {W : ℝ} (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x x' y y' : ℝ,
      x ∈ Set.Icc (-W) W → x' ∈ Set.Icc (-W) W → y ∈ Set.Icc (-W) W → y' ∈ Set.Icc (-W) W →
      |x - x'| < δ → |y - y'| < δ → ‖K x y - K x' y'‖ < ε := by
  intro ε hε
  have hcompact : IsCompact (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (Function.uncurry K) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := hK.continuousOn
  have huc : UniformContinuousOn (Function.uncurry K) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) :=
    hcompact.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  refine ⟨δ, hδpos, ?_⟩
  intro x x' y y' hx hx' hy hy' hxx' hyy'
  have hmem : (x, y) ∈ Set.Icc (-W) W ×ˢ Set.Icc (-W) W := Set.mem_prod.mpr ⟨hx, hy⟩
  have hmem' : (x', y') ∈ Set.Icc (-W) W ×ˢ Set.Icc (-W) W := Set.mem_prod.mpr ⟨hx', hy'⟩
  have hdist : dist (x, y) (x', y') < δ := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt hxx' hyy'
  simpa [Function.uncurry, dist_eq_norm] using hδ (x, y) hmem (x', y') hmem' hdist


theorem ec_rect_sub_const (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K))
    (a b c d : ℝ) (z : ℂ) :
    (∫ x in a..b, ∫ y in c..d, (K x y - z)) =
      (∫ x in a..b, ∫ y in c..d, K x y) - ((b - a : ℝ) : ℂ) * (((d - c : ℝ) : ℂ) * z) := by
  have hslice (x : ℝ) : Continuous (K x) := hK.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun x : ℝ => ∫ y in c..d, K x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK c d
  have hconst (u v : ℝ) (s : ℂ) : (∫ _ in u..v, s) = ((v - u : ℝ) : ℂ) * s := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
  have heq : (fun x : ℝ => ∫ y in c..d, (K x y - z)) =
      (fun x : ℝ => (∫ y in c..d, K x y) - ((d - c : ℝ) : ℂ) * z) := by
    funext x
    rw [intervalIntegral.integral_sub ((hslice x).intervalIntegrable c d)
      (continuous_const.intervalIntegrable c d), hconst]
  rw [heq]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), hconst]

theorem ec_rect_norm (K : ℝ → ℝ → ℂ) {a b c d e : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (he : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ‖K x y‖ ≤ e) :
    ‖∫ x in a..b, ∫ y in c..d, K x y‖ ≤ (e * (d - c)) * (b - a) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  rw [← abs_of_nonneg (sub_nonneg.mpr hcd)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [Set.uIoc_of_le hcd] at hy
  exact he x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩

theorem ec_avg_close {W : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m)
    (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K)) (p q : Fin m) (z : ℂ) (e : ℝ)
    (he : ∀ x ∈ Set.Icc (ec_lo W m p.val) (ec_hi W m p.val),
          ∀ y ∈ Set.Icc (ec_lo W m q.val) (ec_hi W m q.val), ‖K x y - z‖ ≤ e) :
    ‖ec_avg W m K p q - z‖ ≤ e := by
  let h : ℝ := 2 * W / m
  let r : ℝ := m / (2 * W)
  have hp : ec_hi W m p.val - ec_lo W m p.val = h := by rw [ec_hi_eq]; ring
  have hq : ec_hi W m q.val - ec_lo W m q.val = h := by rw [ec_hi_eq]; ring
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hh : r * h = 1 := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hw' : 2 * W ≠ 0 := by positivity
    dsimp [r, h]
    field_simp
  have hc : (r : ℂ) * (h : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hh, Complex.ofReal_one]
  have hid (w : ℂ) : (r : ℂ)^2 * ((h : ℂ) * ((h : ℂ) * w)) = w := by
    calc
      _ = ((r : ℂ) * (h : ℂ))^2 * w := by ring
      _ = w := by rw [hc, one_pow, one_mul]
  have hsub : ec_avg W m K p q - z = (r : ℂ)^2 *
      (∫ x in ec_lo W m p.val..ec_hi W m p.val,
        ∫ y in ec_lo W m q.val..ec_hi W m q.val, (K x y - z)) := by
    rw [ec_rect_sub_const K hK, hp, hq, mul_sub, hid]
    rfl
  rw [hsub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hb := ec_rect_norm (fun x y => K x y - z)
    (ec_lo_le_hi hW.le m p.val) (ec_lo_le_hi hW.le m q.val) he
  rw [hp, hq] at hb
  calc
    _ ≤ r^2 * ((e * h) * h) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (r * h)^2 * e := by ring
    _ = e := by rw [hh, one_pow, one_mul]

theorem ec_trace_integral (W : ℝ) (hW : 0 < W) (m n : ℕ) (hn : 1 ≤ n)
    (A B : ℝ → ℝ → ℂ) :
    ((ec_C W m A * ec_C W m B)^n).trace = ∫ w in ec_dom W n, ec_Fm W m n A B w := by
  rw [ec_trace_exp W m n hn, ec_Fm_integral W hW]
  simp only [ec_C_eq_avg W hW, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [show 2 * n = n + n by omega, pow_add]
  ring

theorem ec_cell_mem {W : ℝ} (hW : 0 < W) {m : ℕ} (p : Fin m) {x : ℝ}
    (hx : x ∈ Set.Icc (ec_lo W m p.val) (ec_hi W m p.val)) : x ∈ Set.Icc (-W) W :=
  ⟨(ec_lo_ge hW.le m p.val).trans hx.1, hx.2.trans (ec_hi_le hW.le p.val p.isLt)⟩

theorem ec_cell_dist {W : ℝ} {m : ℕ} (p : Fin m) {x y : ℝ}
    (hx : x ∈ Set.Icc (ec_lo W m p.val) (ec_hi W m p.val)) (hy : y ∈ ec_iv W m p) :
    |x - y| ≤ 2 * W / m := by
  change ec_lo W m p.val ≤ y ∧ y < ec_hi W m p.val at hy
  rw [abs_le]
  have h := ec_hi_eq W m p.val
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem ec_avg_near {W : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m)
    (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K)) (e d : ℝ)
    (huc : ∀ x x' y y' : ℝ,
      x ∈ Set.Icc (-W) W → x' ∈ Set.Icc (-W) W → y ∈ Set.Icc (-W) W → y' ∈ Set.Icc (-W) W →
      |x - x'| < d → |y - y'| < d → ‖K x y - K x' y'‖ < e)
    (hd : 2 * W / (m : ℝ) < d) (p q : Fin m) {x y : ℝ}
    (hx : x ∈ ec_iv W m p) (hy : y ∈ ec_iv W m q) : ‖ec_avg W m K p q - K x y‖ ≤ e := by
  apply ec_avg_close hW hm K hK p q (K x y) e
  intro s hs t ht
  exact (huc s x t y (ec_cell_mem hW p hs) (ec_cell_mem hW p ⟨hx.1, hx.2.le⟩)
    (ec_cell_mem hW q ht) (ec_cell_mem hW q ⟨hy.1, hy.2.le⟩)
    ((ec_cell_dist p hs hx).trans_lt hd) ((ec_cell_dist q ht hy).trans_lt hd)).le

theorem ec_avg_bound {W M : ℝ} (hW : 0 < W) {m : ℕ} (hm : 0 < m)
    (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K))
    (hM : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W, ‖K x y‖ ≤ M)
    (p q : Fin m) : ‖ec_avg W m K p q‖ ≤ M := by
  simpa only [sub_zero] using ec_avg_close hW hm K hK p q 0 M
    (fun x hx y hy => by simpa only [sub_zero] using hM x (ec_cell_mem hW p hx) y (ec_cell_mem hW q hy))

theorem ec_mul_diff (a b c d : ℂ) {M e : ℝ} (he : 0 ≤ e)
    (ha : ‖a‖ ≤ M) (hd : ‖d‖ ≤ M) (hac : ‖a - c‖ ≤ e) (hbd : ‖b - d‖ ≤ e) :
    ‖a * b - c * d‖ ≤ 2 * M * e := by
  rw [show a * b - c * d = a * (b - d) + (a - c) * d by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ M * e + e * M := add_le_add
      (mul_le_mul ha hbd (norm_nonneg _) ((norm_nonneg a).trans ha))
      (mul_le_mul hac hd (norm_nonneg _) he)
    _ = _ := by ring

theorem ec_Fm_bound_error {W : ℝ} (hW : 0 < W) (n : ℕ) (A B : ℝ → ℝ → ℂ)
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    (M : ℝ) (hM : 0 ≤ M)
    (hMA : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W, ‖A x y‖ ≤ M)
    (hMB : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W, ‖B x y‖ ≤ M)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ w ∈ ec_dom W n,
      ‖ec_Fm W m n A B w - ec_F W n A B w‖ ≤ (n : ℝ) * (2 * M * e) * (M * M) ^ (n - 1) := by
  classical
  obtain ⟨da, hda, hucA⟩ := ec_uc (W := W) A hA e he
  obtain ⟨db, hdb, hucB⟩ := ec_uc (W := W) B hB e he
  have hh : Filter.Tendsto (fun m : ℕ => 2 * W / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * W)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, 0 < m := Filter.eventually_gt_atTop 0
  filter_upwards [hev, hh.eventually_lt_const (lt_min hda hdb)] with m hm hd w hw
  have ha : 2 * W / (m : ℝ) < da := hd.trans_le (min_le_left _ _)
  have hb : 2 * W / (m : ℝ) < db := hd.trans_le (min_le_right _ _)
  have hx (i : Fin n) : w.1 i ∈ Set.Ioo (-W) W := Set.mem_pi.mp hw.1 i (Set.mem_univ i)
  have hy (i : Fin n) : w.2 i ∈ Set.Ioo (-W) W := Set.mem_pi.mp hw.2 i (Set.mem_univ i)
  choose v hv using fun i : Fin n => ec_ex_cell hW hm (w.1 i) (hx i)
  choose u hu using fun i : Fin n => ec_ex_cell hW hm (w.2 ((finRotate n).symm i))
    (hy ((finRotate n).symm i))
  have hu' (i : Fin n) : w.2 i ∈ ec_iv W m (u (finRotate n i)) := by
    simpa only [Equiv.symm_apply_apply] using hu (finRotate n i)
  rw [ec_Fm_eval W hW m hm n A B w hw u v hu' hv]
  unfold ec_F
  have havA := ec_avg_bound hW hm A hA hMA
  have havB := ec_avg_bound hW hm B hB hMB
  apply ec_prod_diff _ _ (2 * M * e) (M * M) (by positivity) (by positivity)
  · intro i
    exact ec_mul_diff _ _ _ _ he.le (havA (u i) (v i))
      (hMB _ (Set.Ioo_subset_Icc_self (hx i)) _ (Set.Ioo_subset_Icc_self (hy i)))
      (ec_avg_near hW hm A hA e da hucA ha _ _ (hu i) (hv i))
      (ec_avg_near hW hm B hB e db hucB hb _ _ (hv i) (hu' i))
  · intro i
    rw [norm_mul]
    exact mul_le_mul (havA _ _) (havB _ _) (norm_nonneg _) hM
  · intro i
    rw [norm_mul]
    exact mul_le_mul
      (hMA _ (Set.Ioo_subset_Icc_self (hy _)) _ (Set.Ioo_subset_Icc_self (hx i)))
      (hMB _ (Set.Ioo_subset_Icc_self (hx i)) _ (Set.Ioo_subset_Icc_self (hy i)))
      (norm_nonneg _) hM

theorem ec_Fm_integrable (W : ℝ) (m n : ℕ) (A B : ℝ → ℝ → ℂ) :
    MeasureTheory.IntegrableOn (ec_Fm W m n A B) (ec_dom W n) MeasureTheory.volume := by
  apply MeasureTheory.integrable_finsetSum Finset.univ
  intro u _
  apply MeasureTheory.integrable_finsetSum Finset.univ
  intro v _
  exact (ec_indProd_integrable W u v).const_mul _

theorem ec_dom_measurable (W : ℝ) (n : ℕ) : MeasurableSet (ec_dom W n) :=
  (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo))

theorem ec_F_integrable (W : ℝ) (n : ℕ) (A B : ℝ → ℝ → ℂ)
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B)) :
    MeasureTheory.IntegrableOn (ec_F W n A B) (ec_dom W n) MeasureTheory.volume := by
  have hF : Continuous (ec_F W n A B) := by
    unfold ec_F
    refine continuous_finsetProd _ (fun i _ => ?_)
    let T := (Fin n → ℝ) × (Fin n → ℝ)
    have hf (j : Fin n) : Continuous (fun w : T => w.1 j) :=
      (continuous_apply j).comp continuous_fst
    have hs (j : Fin n) : Continuous (fun w : T => w.2 j) :=
      (continuous_apply j).comp continuous_snd
    have h1 : Continuous (fun w : T => A (w.2 ((finRotate n).symm i)) (w.1 i)) :=
      hA.comp ((hs ((finRotate n).symm i)).prodMk (hf i))
    have h2 : Continuous (fun w : T => B (w.1 i) (w.2 i)) :=
      hB.comp ((hf i).prodMk (hs i))
    exact h1.mul h2
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-W) W)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-W) W))
  have hc : IsCompact S := (isCompact_univ_pi (fun _ => isCompact_Icc)).prod
    (isCompact_univ_pi (fun _ => isCompact_Icc))
  apply (hF.continuousOn.integrableOn_compact hc).mono_set
  intro w hw
  exact ⟨Set.pi_mono (fun _ _ => Set.Ioo_subset_Icc_self) hw.1,
    Set.pi_mono (fun _ _ => Set.Ioo_subset_Icc_self) hw.2⟩

theorem ec_integrals_tendsto (W : ℝ) (hW : 0 < W) (n : ℕ) (A B : ℝ → ℝ → ℂ)
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B)) :
    Filter.Tendsto (fun m : ℕ => ∫ w in ec_dom W n, ec_Fm W m n A B w) Filter.atTop
      (nhds (∫ w in ec_dom W n, ec_F W n A B w)) := by
  have hc : IsCompact (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn hB.continuousOn
  let M := max 0 (max a b)
  have hM : 0 ≤ M := le_max_left _ _
  have hMA (x : ℝ) (hx : x ∈ Set.Icc (-W) W) (y : ℝ) (hy : y ∈ Set.Icc (-W) W) :
      ‖A x y‖ ≤ M := (ha (x,y) ⟨hx, hy⟩).trans ((le_max_left a b).trans (le_max_right 0 _))
  have hMB (x : ℝ) (hx : x ∈ Set.Icc (-W) W) (y : ℝ) (hy : y ∈ Set.Icc (-W) W) :
      ‖B x y‖ ≤ M := (hb (x,y) ⟨hx, hy⟩).trans ((le_max_right a b).trans (le_max_right 0 _))
  let μ := MeasureTheory.volume.restrict (ec_dom W n)
  letI : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.mpr
    (ec_dom_finite W n)
  let C : ℝ := (n : ℝ) * (2 * M) * (M * M) ^ (n - 1) * μ.real Set.univ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let e := ε / (C + 1)
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [ec_Fm_bound_error hW n A B hA hB M hM hMA hMB e he] with m hm
  rw [dist_eq_norm, ← MeasureTheory.integral_sub (ec_Fm_integrable W m n A B)
    (ec_F_integrable W n A B hA hB)]
  have hae : ∀ᵐ w ∂μ,
      ‖ec_Fm W m n A B w - ec_F W n A B w‖ ≤ (n : ℝ) * (2 * M * e) * (M * M) ^ (n - 1) :=
    (MeasureTheory.ae_restrict_mem (ec_dom_measurable W n)).mono hm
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
  intro W hW n hn A B hA hB
  change Filter.Tendsto (fun m : ℕ => ((ec_C W m A * ec_C W m B) ^ n).trace)
    Filter.atTop (nhds (∫ w in ec_dom W n, ec_F W n A B w))
  refine (ec_integrals_tendsto W hW n A B hA hB).congr' ?_
  exact Filter.Eventually.of_forall (fun m => (ec_trace_integral W hW m n hn A B).symm)


end SphereLib.Internal.Service.lean_service.ECCELL_whole
