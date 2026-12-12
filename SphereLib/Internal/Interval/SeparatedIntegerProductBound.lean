import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude

/-! leaf LEMMAV_whole of blueprint LEMMAV -/

namespace SphereLib.Internal.Interval.SeparatedIntegerProductBound

-- LEMMAV_whole: helper development (chunks 1-2)

noncomputable def kk (W : ℝ) : ℤ → ℝ := fun d => if d = 0 then 2 * W else
  Real.sin (2 * Real.pi * W * d) / (Real.pi * d)

lemma kk_zero (W : ℝ) : kk W 0 = 2 * W := by
  simp [kk]

lemma kk_of_ne_zero (W : ℝ) {d : ℤ} (hd : d ≠ 0) :
    kk W d = Real.sin (2 * Real.pi * W * d) / (Real.pi * d) := by
  simp [kk, hd]

lemma kk_even (W : ℝ) (d : ℤ) : kk W (-d) = kk W d := by
  by_cases hd : d = 0
  · simp [hd]
  · have hdn : -d ≠ 0 := by simp [hd]
    rw [kk_of_ne_zero W hd, kk_of_ne_zero W hdn]
    push_cast
    rw [mul_neg, mul_neg, Real.sin_neg]
    rw [neg_div_neg_eq]

lemma kk_sq (W : ℝ) (d : ℤ) (hd : d ≠ 0) :
    (kk W d) ^ 2 = (1 - Real.cos (2 * Real.pi * W * d * 2)) / (2 * Real.pi ^ 2 * (d : ℝ) ^ 2) := by
  rw [kk_of_ne_zero W hd, div_pow]
  have h1 : Real.sin (2 * Real.pi * W * d) ^ 2
      = (1 - Real.cos (2 * (2 * Real.pi * W * d))) / 2 := by
    rw [Real.sin_sq, Real.cos_two_mul]
    ring
  rw [h1]
  have h2 : (Real.pi * d) ^ 2 = Real.pi ^ 2 * (d : ℝ) ^ 2 := by ring
  rw [h2]
  field_simp

noncomputable def P2 (W : ℝ) (r : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico 1 r, (((r - t : ℕ) : ℝ) * (kk W t) ^ 2)

noncomputable def Gg (W : ℝ) (r : ℤ) : ℝ :=
  2 * W ^ 2 * ((r.toNat : ℕ) : ℝ) + P2 W r.toNat

noncomputable def Dtil (W : ℝ) (r : ℤ) : ℝ :=
  2 * P2 W r.toNat - 2 * (W - 2 * W ^ 2) * ((r.toNat : ℕ) : ℝ)

lemma Dtil_eq (W : ℝ) (r : ℤ) : Dtil W r = 2 * Gg W r - 2 * W * ((r.toNat : ℕ) : ℝ) := by
  simp only [Dtil, Gg]
  ring

lemma P2_succ (W : ℝ) (r : ℕ) :
    P2 W (r + 1) = P2 W r + ∑ t ∈ Finset.Ico 1 (r + 1), (kk W t) ^ 2 := by
  have hsplit : ∀ t ∈ Finset.Ico 1 (r + 1),
      (((r + 1 - t : ℕ) : ℝ) * (kk W t) ^ 2)
        = (((r - t : ℕ) : ℝ) * (kk W t) ^ 2) + (kk W t) ^ 2 := by
    intro t ht
    simp only [Finset.mem_Ico] at ht
    have hst : (r + 1 - t : ℕ) = (r - t : ℕ) + 1 := by omega
    rw [hst]
    push_cast
    ring
  rw [P2, P2, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  by_cases hr : r = 0
  · simp [hr]
  · have h1r : 1 ≤ r := by omega
    have hdrop : ∑ t ∈ Finset.Ico 1 (r + 1), (((r - t : ℕ) : ℝ) * (kk W t) ^ 2)
        = ∑ t ∈ Finset.Ico 1 r, (((r - t : ℕ) : ℝ) * (kk W t) ^ 2) := by
      rw [Finset.sum_Ico_succ_top h1r]
      have hterm : (((r - r : ℕ) : ℝ) * (kk W r) ^ 2) = 0 := by
        simp
      rw [hterm, add_zero]
    rw [hdrop]

lemma Gg_succ (W : ℝ) (r : ℤ) (hr : 0 ≤ r) :
    Gg W (r + 1) - Gg W r = 2 * W ^ 2 + ∑ t ∈ Finset.Ico 1 (r.toNat + 1), (kk W t) ^ 2 := by
  have htn : (r + 1).toNat = r.toNat + 1 := by omega
  simp only [Gg, htn]
  rw [P2_succ]
  push_cast
  ring

lemma sum_slice (f : ℤ → ℝ) (w z v : ℤ) :
    ∑ a ∈ Finset.Ico w z, f (v - a) = ∑ t ∈ Finset.Ico (v - z + 1) (v - w + 1), f t := by
  refine Finset.sum_bij (fun a _ => v - a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Ico] at ha ⊢
    omega
  · intro a1 _ a2 _ h
    omega
  · intro t ht
    simp only [Finset.mem_Ico] at ht
    refine ⟨v - t, ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      omega
    · show v - (v - t) = t
      omega
  · intro a ha
    rfl

lemma sum_Ico_nat_cast (f : ℤ → ℝ) (a b : ℤ) (ha : 0 ≤ a) :
    ∑ t ∈ Finset.Ico a b, f t = ∑ n ∈ Finset.Ico a.toNat b.toNat, f n := by
  refine Finset.sum_bij (fun t _ => t.toNat) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_Ico] at ht ⊢
    have e : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (le_trans ha ht.1)
    have ea : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
    by_cases hb : 0 ≤ b
    · have eb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
      omega
    · omega
  · intro t1 h1 t2 h2 h
    have e1 : (t1.toNat : ℤ) = t1 :=
      Int.toNat_of_nonneg (le_trans ha (Finset.mem_Ico.mp h1).1)
    have e2 : (t2.toNat : ℤ) = t2 :=
      Int.toNat_of_nonneg (le_trans ha (Finset.mem_Ico.mp h2).1)
    omega
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    refine ⟨(n : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      have ea : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
      by_cases hb : 0 ≤ b
      · have eb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
        omega
      · omega
    · simp
  · intro t ht
    simp [Int.toNat_of_nonneg (le_trans ha (Finset.mem_Ico.mp ht).1)]


lemma P2_zero (W : ℝ) : P2 W 0 = 0 := by
  simp [P2]

lemma sum_Ico_succ (f : ℤ → ℝ) (a : ℤ) (L : ℕ) :
    ∑ t ∈ Finset.Ico a (a + ((L + 1 : ℕ) : ℤ)), f t = ∑ t ∈ Finset.Ico a (a + L), f t + f (a + L) := by
  have h : Finset.Ico a (a + ((L + 1 : ℕ) : ℤ)) = Finset.Ico a (a + L) ∪ {a + L} := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
    omega
  have hd : Disjoint (Finset.Ico a (a + L)) {a + L} := by
    simp only [Finset.disjoint_left, Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [h, Finset.sum_union hd, Finset.sum_singleton]

lemma sum_Ico_one (f : ℤ → ℝ) (L : ℕ) :
    ∑ t ∈ Finset.Ico 1 ((L : ℤ) + 1), f t = ∑ n ∈ Finset.Ico 1 (L + 1), f n := by
  have h := sum_Ico_nat_cast f 1 ((L : ℤ) + 1) (by norm_num)
  have e1 : ((1 : ℤ).toNat : ℕ) = 1 := by norm_num
  have e2 : (((L : ℤ) + 1).toNat : ℕ) = L + 1 := by omega
  rw [h, e1, e2]

lemma sum_Ico_diff (f : ℕ → ℝ) (q p : ℕ) (h : q ≤ p) :
    ∑ t ∈ Finset.Ico 1 (p + 1), f t - ∑ t ∈ Finset.Ico 1 (q + 1), f t
      = ∑ t ∈ Finset.Ico (q + 1) (p + 1), f t := by
  have hcon : (∑ t ∈ Finset.Ico 1 (q + 1), f t) + (∑ t ∈ Finset.Ico (q + 1) (p + 1), f t)
      = ∑ t ∈ Finset.Ico 1 (p + 1), f t :=
    Finset.sum_Ico_consecutive f (by omega) (by omega)
  linarith

lemma sum_sq_interval (W : ℝ) (L : ℕ) (u : ℤ) :
    ∑ a ∈ Finset.Ico u (u + L), ∑ b ∈ Finset.Ico u (u + L), (kk W (b - a)) ^ 2
      = (L : ℝ) * (kk W 0) ^ 2 + 2 * P2 W L := by
  induction L with
  | zero =>
    simp [P2_zero]
  | succ L ih =>
    have hout : ∑ a ∈ Finset.Ico u (u + ((L + 1 : ℕ) : ℤ)),
          ∑ b ∈ Finset.Ico u (u + ((L + 1 : ℕ) : ℤ)), (kk W (b - a)) ^ 2
        = ∑ a ∈ Finset.Ico u (u + L), ∑ b ∈ Finset.Ico u (u + ((L + 1 : ℕ) : ℤ)), (kk W (b - a)) ^ 2
          + ∑ b ∈ Finset.Ico u (u + ((L + 1 : ℕ) : ℤ)), (kk W (b - (u + L))) ^ 2 :=
      sum_Ico_succ (fun a => ∑ b ∈ Finset.Ico u (u + ((L + 1 : ℕ) : ℤ)), (kk W (b - a)) ^ 2) u L
    have hinn : ∀ a ∈ Finset.Ico u (u + L),
        ∑ b ∈ Finset.Ico u (u + ((L + 1 : ℕ) : ℤ)), (kk W (b - a)) ^ 2
          = ∑ b ∈ Finset.Ico u (u + L), (kk W (b - a)) ^ 2 + (kk W (u + L - a)) ^ 2 := by
      intro a ha
      exact sum_Ico_succ (fun b => (kk W (b - a)) ^ 2) u L
    have htop : ∑ b ∈ Finset.Ico u (u + ((L + 1 : ℕ) : ℤ)), (kk W (b - (u + L))) ^ 2
        = ∑ b ∈ Finset.Ico u (u + L), (kk W (b - (u + L))) ^ 2 + (kk W 0) ^ 2 := by
      have h1 := sum_Ico_succ (fun b => (kk W (b - (u + L))) ^ 2) u L
      have h2 : (kk W ((u + L) - (u + L))) ^ 2 = (kk W 0) ^ 2 := by
        rw [sub_self]
      exact h1.trans (by rw [h2])
    have hcross1 : ∑ a ∈ Finset.Ico u (u + L), (kk W (u + L - a)) ^ 2
        = ∑ t ∈ Finset.Ico 1 (L + 1), (kk W t) ^ 2 := by
      have hs := sum_slice (fun t => (kk W t) ^ 2) u (u + ↑L) (u + ↑L)
      have hset : Finset.Ico (u + ↑L - (u + ↑L) + 1) (u + ↑L - u + 1)
          = Finset.Ico 1 ((L : ℤ) + 1) := by
        ext t
        simp only [Finset.mem_Ico]
        omega
      rw [hset] at hs
      have h2 := sum_Ico_one (fun t => (kk W t) ^ 2) L
      exact hs.trans h2
    have hcross2 : ∑ b ∈ Finset.Ico u (u + L), (kk W (b - (u + L))) ^ 2
        = ∑ t ∈ Finset.Ico 1 (L + 1), (kk W t) ^ 2 := by
      have h2 : ∑ b ∈ Finset.Ico u (u + L), (kk W (b - (u + L))) ^ 2
          = ∑ b ∈ Finset.Ico u (u + L), (kk W (u + L - b)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [← kk_even W (u + L - b)]
        congr 1
        ring
      rw [h2]
      exact hcross1
    rw [hout, htop, Finset.sum_congr rfl hinn, Finset.sum_add_distrib]
    rw [hcross1, hcross2, P2_succ, ih]
    push_cast
    ring

lemma sum_rect (W : ℝ) (w z u : ℤ) (L : ℕ) (hwz : w ≤ z) (hzu : z ≤ u) :
    ∑ a ∈ Finset.Ico w z, ∑ b ∈ Finset.Ico u (u + L), (kk W (b - a)) ^ 2
      = Gg W (u + L - w) - Gg W (u + L - z) - Gg W (u - w) + Gg W (u - z) := by
  induction L with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty,
      Finset.sum_const_zero]
    ring
  | succ L ih =>
    have hinn : ∀ a ∈ Finset.Ico w z,
        ∑ b ∈ Finset.Ico u (u + ((L + 1 : ℕ) : ℤ)), (kk W (b - a)) ^ 2
          = ∑ b ∈ Finset.Ico u (u + L), (kk W (b - a)) ^ 2 + (kk W (u + L - a)) ^ 2 := by
      intro a ha
      exact sum_Ico_succ (fun b => (kk W (b - a)) ^ 2) u L
    have hsplit : ∑ a ∈ Finset.Ico w z,
          ∑ b ∈ Finset.Ico u (u + ((L + 1 : ℕ) : ℤ)), (kk W (b - a)) ^ 2
        = (∑ a ∈ Finset.Ico w z, ∑ b ∈ Finset.Ico u (u + L), (kk W (b - a)) ^ 2)
          + ∑ a ∈ Finset.Ico w z, (kk W (u + L - a)) ^ 2 := by
      rw [Finset.sum_congr rfl hinn, Finset.sum_add_distrib]
    have hgain : ∑ a ∈ Finset.Ico w z, (kk W (u + L - a)) ^ 2
        = ∑ t ∈ Finset.Ico (u + ↑L - z + 1) (u + ↑L - w + 1), (kk W t) ^ 2 :=
      sum_slice (fun t => (kk W t) ^ 2) w z (u + ↑L)
    have hargw : (u + ((L + 1 : ℕ) : ℤ) - w : ℤ) = (u + ↑L - w) + 1 := by push_cast; ring
    have hargz : (u + ((L + 1 : ℕ) : ℤ) - z : ℤ) = (u + ↑L - z) + 1 := by push_cast; ring
    have hnpos : 0 ≤ (u + ↑L - w : ℤ) := by omega
    have hzpos0 : 0 ≤ (u + ↑L - z : ℤ) := by omega
    have hsw := Gg_succ W (u + ↑L - w) hnpos
    have hsz := Gg_succ W (u + ↑L - z) hzpos0
    have hpq : (u + ↑L - z).toNat ≤ (u + ↑L - w).toNat := by
      have e1 : (u + ↑L - z : ℤ) ≤ u + ↑L - w := by omega
      have e2 : 0 ≤ (u + ↑L - z : ℤ) := by omega
      omega
    have hzpos : 0 ≤ (u + ↑L - z + 1 : ℤ) := by omega
    have hzz : ((u + ↑L - z + 1 : ℤ).toNat : ℕ) = (u + ↑L - z).toNat + 1 := by
      have h : ((u + ↑L - z + 1 : ℤ).toNat : ℤ) = u + ↑L - z + 1 :=
        Int.toNat_of_nonneg (by omega)
      omega
    have hww : ((u + ↑L - w + 1 : ℤ).toNat : ℕ) = (u + ↑L - w).toNat + 1 := by
      have h : ((u + ↑L - w + 1 : ℤ).toNat : ℤ) = u + ↑L - w + 1 :=
        Int.toNat_of_nonneg (by omega)
      omega
    rw [hsplit, hgain, ih, hargw, hargz]
    rw [sum_Ico_nat_cast (fun t => (kk W t) ^ 2) _ _ hzpos, hzz, hww]
    have hrew : ∑ t ∈ Finset.Ico ((u + ↑L - z).toNat + 1) ((u + ↑L - w).toNat + 1), (kk W t) ^ 2
        = (∑ t ∈ Finset.Ico 1 ((u + ↑L - w).toNat + 1), (kk W t) ^ 2)
          - ∑ t ∈ Finset.Ico 1 ((u + ↑L - z).toNat + 1), (kk W t) ^ 2 := by
      have h := sum_Ico_diff (fun t => (kk W (t : ℤ)) ^ 2)
        (u + ↑L - z).toNat (u + ↑L - w).toNat hpq
      linarith
    rw [hrew]
    have hgoal : (Gg W ((u + ↑L - w) + 1) - Gg W ((u + ↑L - z) + 1)
          - Gg W (u - w) + Gg W (u - z))
        - (Gg W (u + ↑L - w) - Gg W (u + ↑L - z) - Gg W (u - w) + Gg W (u - z))
        = (∑ t ∈ Finset.Ico 1 ((u + ↑L - w).toNat + 1), (kk W t) ^ 2)
          - ∑ t ∈ Finset.Ico 1 ((u + ↑L - z).toNat + 1), (kk W t) ^ 2 := by
      linarith [hsw, hsz]
    linarith


-- the index sets
def sFin (p : ℕ) (x : ℕ → ℤ) : Finset ℤ :=
  (Finset.Ico (x 0) (x (2 * p - 1))).filter
    (fun z => ∃ i ∈ Finset.range p, x (2 * i) ≤ z ∧ z < x (2 * i + 1))

def uFin (m : ℕ) (x : ℕ → ℤ) : Finset ℤ :=
  (Finset.range m).biUnion (fun i => Finset.Ico (x (2 * i)) (x (2 * i + 1)))

noncomputable def matOf (W : ℝ) (s : Finset ℤ) : Matrix s s ℝ :=
  fun a b => kk W ((a : ℤ) - (b : ℤ))

lemma uFin_succ (m : ℕ) (x : ℕ → ℤ) :
    uFin (m + 1) x = (uFin m x) ∪ (Finset.Ico (x (2 * m)) (x (2 * m + 1))) := by
  ext z
  simp only [uFin, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  constructor
  · intro h
    obtain ⟨i, hi, hz⟩ := h
    by_cases hi' : i < m
    · exact Or.inl ⟨i, hi', hz⟩
    · right
      have hi2 : i = m := by omega
      subst hi2
      exact hz
  · intro h
    rcases h with h | h
    · obtain ⟨i, hi, hz⟩ := h
      exact ⟨i, by omega, hz⟩
    · exact ⟨m, by omega, h⟩

lemma uFin_disjoint (m : ℕ) (x : ℕ → ℤ) (hx : StrictMono x) :
    Disjoint (uFin m x) (Finset.Ico (x (2 * m)) (x (2 * m + 1))) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  simp only [uFin, Finset.mem_biUnion, Finset.mem_range] at hz
  obtain ⟨i, hi, hzi⟩ := hz
  simp only [Finset.mem_Ico] at hz' hzi
  have h1 : x (2 * i + 1) ≤ x (2 * m - 1) := by
    apply hx.monotone
    omega
  have h2 : x (2 * m - 1) < x (2 * m) := by
    apply hx
    omega
  omega

lemma card_Ico_toNat (a b : ℤ) : (Finset.Ico a b).card = (b - a).toNat := by
  by_cases h : a < b
  · have hpos : 0 ≤ b - a := by omega
    refine (Finset.card_bij (fun t _ => (t - a).toNat) ?_ ?_ ?_).trans (Finset.card_range _)
    · intro t ht
      simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢
      have e : ((t - a).toNat : ℤ) = t - a := Int.toNat_of_nonneg (by omega)
      omega
    · intro t1 h1 t2 h2 hh
      simp only [Finset.mem_Ico] at h1 h2
      have e1 : ((t1 - a).toNat : ℤ) = t1 - a := Int.toNat_of_nonneg (by omega)
      have e2 : ((t2 - a).toNat : ℤ) = t2 - a := Int.toNat_of_nonneg (by omega)
      omega
    · intro n hn
      simp only [Finset.mem_range] at hn
      refine ⟨a + n, ?_, ?_⟩
      · simp only [Finset.mem_Ico]
        have e : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
        omega
      · simp
  · have hle : b ≤ a := by omega
    rw [Finset.Ico_eq_empty_of_le hle]
    simp
    omega

lemma sum_coe_bridge {s : Finset ℤ} (G : ↥s → ℝ) (g : ℤ → ℝ)
    (hg : ∀ i : ↥s, G i = g (i : ℤ)) :
    ∑ i : ↥s, G i = ∑ a ∈ s, g a := by
  refine Finset.sum_bij (fun i _ => (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    exact i.2
  · intro i1 _ i2 _ hh
    exact Subtype.ext hh
  · intro a ha
    refine ⟨⟨a, ha⟩, by simp, rfl⟩
  · intro i hi
    exact hg i

lemma uFin_card_succ (m : ℕ) (x : ℕ → ℤ) (hx : StrictMono x) :
    (uFin (m + 1) x).card = (uFin m x).card + (x (2 * m + 1) - x (2 * m)).toNat := by
  rw [uFin_succ, Finset.card_union_of_disjoint (uFin_disjoint m x hx)]
  rw [card_Ico_toNat]

lemma sFin_eq_uFin (p : ℕ) (x : ℕ → ℤ) (hx : StrictMono x) : sFin p x = uFin p x := by
  ext z
  simp only [sFin, uFin, Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion,
    Finset.mem_range]
  constructor
  · intro h
    obtain ⟨⟨hz1, hz2⟩, i, hi, hzi⟩ := h
    exact ⟨i, hi, hzi⟩
  · intro h
    obtain ⟨i, hi, hzi⟩ := h
    have hx0 : x 0 ≤ x (2 * i) := hx.monotone (by omega : 0 ≤ 2 * i)
    have hxp : x (2 * i + 1) ≤ x (2 * p - 1) := hx.monotone (by omega : 2 * i + 1 ≤ 2 * p - 1)
    exact ⟨⟨by omega, by omega⟩, i, hi, hzi⟩

lemma trace_matOf (W : ℝ) (s : Finset ℤ) :
    ((matOf W s - matOf W s * matOf W s).trace)
      = 2 * W * s.card - ∑ a ∈ s, ∑ b ∈ s, (kk W (b - a)) ^ 2 := by
  have hdiag : ∀ i : ↥s, (matOf W s) i i = 2 * W := by
    intro i
    simp [matOf, kk_zero]
  have hmul : ∀ i j : ↥s,
      (matOf W s) i j * (matOf W s) j i = (kk W ((i : ℤ) - (j : ℤ))) ^ 2 := by
    intro i j
    change kk W ((i : ℤ) - (j : ℤ)) * kk W ((j : ℤ) - (i : ℤ))
      = (kk W ((i : ℤ) - (j : ℤ))) ^ 2
    have h2 : (j : ℤ) - (i : ℤ) = -((i : ℤ) - (j : ℤ)) := by ring
    rw [h2, kk_even, pow_two]
  have hterm : ∀ i : ↥s,
      (matOf W s - matOf W s * matOf W s) i i
        = 2 * W - ∑ j : ↥s, (kk W ((i : ℤ) - (j : ℤ))) ^ 2 := by
    intro i
    rw [Matrix.sub_apply, Matrix.mul_apply, hdiag i]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hmul i j)
  have h1 : ((matOf W s - matOf W s * matOf W s).trace)
      = ∑ i : ↥s, (matOf W s - matOf W s * matOf W s) i i := by
    simp only [Matrix.trace, Matrix.diag_apply]
  have h2s : (∑ i : ↥s, (matOf W s - matOf W s * matOf W s) i i)
      = ∑ i : ↥s, (2 * W - ∑ j : ↥s, (kk W ((i : ℤ) - (j : ℤ))) ^ 2) :=
    Finset.sum_congr rfl (fun i _ => hterm i)
  have h3s : (∑ i : ↥s, (2 * W - ∑ j : ↥s, (kk W ((i : ℤ) - (j : ℤ))) ^ 2))
      = (∑ i : ↥s, (2 * W)) - (∑ i : ↥s, ∑ j : ↥s, (kk W ((i : ℤ) - (j : ℤ))) ^ 2) :=
    Finset.sum_sub_distrib _ _
  have hinner : ∀ i : ↥s,
      (∑ j : ↥s, (kk W ((i : ℤ) - (j : ℤ))) ^ 2)
        = ∑ b ∈ s, (kk W ((i : ℤ) - (b : ℤ))) ^ 2 := by
    intro i
    exact sum_coe_bridge (fun j : ↥s => (kk W ((i : ℤ) - (j : ℤ))) ^ 2)
      (fun b => (kk W ((i : ℤ) - b)) ^ 2) (fun j => rfl)
  have hdouble : (∑ i : ↥s, ∑ j : ↥s, (kk W ((i : ℤ) - (j : ℤ))) ^ 2)
      = ∑ a ∈ s, ∑ b ∈ s, (kk W (b - a)) ^ 2 := by
    have h1 := sum_coe_bridge
      (fun i : ↥s => ∑ j : ↥s, (kk W ((i : ℤ) - (j : ℤ))) ^ 2)
      (fun a => ∑ b ∈ s, (kk W (a - b)) ^ 2) hinner
    rw [h1, Finset.sum_comm]
  have hconst : (∑ i : ↥s, (2 * W)) = 2 * W * s.card := by
    have h := sum_coe_bridge (fun _ : ↥s => (2 * W)) (fun _ => (2 * W)) (fun _ => rfl)
    rw [h, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1, h2s, h3s, hconst, hdouble]

lemma pair_sum (H : ℤ → ℝ) (x : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * H (x j)
      = ∑ i ∈ Finset.range m, (H (x (2 * i)) - H (x (2 * i + 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : (2 * (m + 1) : ℕ) = (2 * m + 1) + 1 := by ring
    rw [h2m, Finset.sum_range_succ]
    rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ]
    have hp1 : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
    have hp2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, hp1, one_mul]
    rw [hp1, hp2, one_mul, neg_one_mul, ih]
    ring

lemma alt_sum_zero (m : ℕ) : ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : (2 * (m + 1) : ℕ) = (2 * m + 1) + 1 := by ring
    rw [h2m, Finset.sum_range_succ]
    rw [Finset.sum_range_succ, ih]
    have hp1 : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
    have hp2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, hp1, one_mul]
    rw [hp1, hp2]
    ring

lemma sum2_union (g : ℤ → ℤ → ℝ) (s t : Finset ℤ) (hd : Disjoint s t) :
    ∑ a ∈ s ∪ t, ∑ b ∈ s ∪ t, g a b
      = (∑ a ∈ s, ∑ b ∈ s, g a b) + (∑ a ∈ s, ∑ b ∈ t, g a b)
        + (∑ a ∈ t, ∑ b ∈ s, g a b) + (∑ a ∈ t, ∑ b ∈ t, g a b) := by
  have hsplit : ∀ u : Finset ℤ, (∑ a ∈ u, ∑ b ∈ s ∪ t, g a b)
      = (∑ a ∈ u, ∑ b ∈ s, g a b) + (∑ a ∈ u, ∑ b ∈ t, g a b) := by
    intro u
    have hi : ∀ a ∈ u, (∑ b ∈ s ∪ t, g a b)
        = (∑ b ∈ s, g a b) + (∑ b ∈ t, g a b) := by
      intro a ha
      exact Finset.sum_union hd
    rw [Finset.sum_congr rfl hi, Finset.sum_add_distrib]
  rw [Finset.sum_union hd, hsplit s, hsplit t]
  ring

lemma sum2_swap (g : ℤ → ℤ → ℝ) (hsymm : ∀ a b, g a b = g b a) (s t : Finset ℤ) :
    ∑ a ∈ t, ∑ b ∈ s, g a b = ∑ a ∈ s, ∑ b ∈ t, g a b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  exact hsymm a b

lemma sum_uFin (F : ℤ → ℝ) (m : ℕ) (x : ℕ → ℤ) (hx : StrictMono x) :
    ∑ a ∈ uFin m x, F a
      = ∑ i ∈ Finset.range m, ∑ a ∈ Finset.Ico (x (2 * i)) (x (2 * i + 1)), F a := by
  induction m with
  | zero => simp [uFin]
  | succ m ih =>
    rw [uFin_succ, Finset.sum_union (uFin_disjoint m x hx), ih, Finset.sum_range_succ]

lemma sum_rect' (W : ℝ) (w z u v : ℤ) (hwz : w ≤ z) (hzu : z ≤ u) (huv : u ≤ v) :
    ∑ a ∈ Finset.Ico w z, ∑ b ∈ Finset.Ico u v, (kk W (b - a)) ^ 2
      = Gg W (v - w) - Gg W (v - z) - Gg W (u - w) + Gg W (u - z) := by
  have hto : ((v - u).toNat : ℤ) = v - u := Int.toNat_of_nonneg (by omega)
  have h : u + ((v - u).toNat : ℤ) = v := by omega
  have h1 := sum_rect W w z u (v - u).toNat hwz hzu
  rw [h] at h1
  exact h1

lemma neg_one_pow_two (e : ℕ) : (-1 : ℝ) ^ (2 * e) = 1 := by
  rw [pow_mul]
  norm_num

lemma neg_one_pow_two_succ (e : ℕ) : (-1 : ℝ) ^ (2 * e + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two, one_mul]

lemma neg_one_pow_add_two (a e : ℕ) : (-1 : ℝ) ^ (a + 2 * e) = (-1 : ℝ) ^ a := by
  rw [pow_add, neg_one_pow_two, mul_one]

lemma neg_one_pow_add_two_succ (a e : ℕ) : (-1 : ℝ) ^ (a + (2 * e + 1)) = -(-1 : ℝ) ^ a := by
  rw [pow_add, pow_succ, neg_one_pow_two, one_mul]
  ring

lemma pair_sum_gg (W : ℝ) (u v : ℤ) (x : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * (Gg W (u - x j) - Gg W (v - x j))
      = ∑ i ∈ Finset.range m,
          (Gg W (u - x (2 * i)) - Gg W (u - x (2 * i + 1))
            - Gg W (v - x (2 * i)) + Gg W (v - x (2 * i + 1))) := by
  have h := pair_sum (fun z => Gg W (u - z) - Gg W (v - z)) x m
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma lin_cancel (W : ℝ) (u v : ℤ) (x : ℕ → ℤ) (m : ℕ) (hx : StrictMono x)
    (hu : x (2 * m) = u) (hv : x (2 * m + 1) = v) :
    ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j *
        ((((u - x j).toNat : ℕ) : ℝ) - (((v - x j).toNat : ℕ) : ℝ)) = 0 := by
  have hh2 : ∀ j ∈ Finset.range (2 * m),
      ((((u - x j).toNat : ℕ) : ℝ) - (((v - x j).toNat : ℕ) : ℝ)) = (u : ℝ) - v := by
    intro j hj
    have hj2 : j < 2 * m := Finset.mem_range.mp hj
    have hjle : j ≤ 2 * m := by omega
    have hjle2 : j ≤ 2 * m + 1 := by omega
    have e1 : ((u - x j).toNat : ℤ) = u - x j :=
      Int.toNat_of_nonneg (by
        have := hx.monotone hjle
        omega)
    have e2 : ((v - x j).toNat : ℤ) = v - x j :=
      Int.toNat_of_nonneg (by
        have := hx.monotone hjle2
        omega)
    have c1 : (((u - x j).toNat : ℕ) : ℝ) = ((u - x j : ℤ) : ℝ) := by exact_mod_cast e1
    have c2 : (((v - x j).toNat : ℕ) : ℝ) = ((v - x j : ℤ) : ℝ) := by exact_mod_cast e2
    rw [c1, c2]
    push_cast
    ring
  have hh : ∀ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j *
      ((((u - x j).toNat : ℕ) : ℝ) - (((v - x j).toNat : ℕ) : ℝ))
        = (-1 : ℝ) ^ j * ((u : ℝ) - v) := by
    intro j hj
    rw [hh2 j hj]
  rw [Finset.sum_congr rfl hh, ← Finset.sum_mul, alt_sum_zero]
  ring


lemma sum_Ico_split2 (f : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ t ∈ Finset.Ico a (b + 2), f t = ∑ t ∈ Finset.Ico a b, f t + f b + f (b + 1) := by
  have e1 : (b + 2 : ℕ) = (b + 1) + 1 := by omega
  rw [e1, Finset.sum_Ico_succ_top (by omega : a ≤ b + 1), Finset.sum_Ico_succ_top h]

lemma sum_Ico_top (f : ℕ → ℝ) (b : ℕ) : ∑ t ∈ Finset.Ico (b + 1) (b + 2), f t = f (b + 1) := by
  have e1 : (b + 2 : ℕ) = (b + 1) + 1 := by omega
  rw [e1, Finset.sum_Ico_succ_top (by omega : b + 1 ≤ b + 1), Finset.Ico_self,
    Finset.sum_empty, zero_add]

noncomputable def gg (W : ℝ) (x : ℕ → ℤ) (j l : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j + l) * Dtil W (x l - x j)

noncomputable def QQ (W : ℝ) (m : ℕ) (x : ℕ → ℤ) : ℝ :=
  2 * W * (uFin m x).card - ∑ a ∈ uFin m x, ∑ b ∈ uFin m x, (kk W (b - a)) ^ 2

noncomputable def RR (W : ℝ) (m : ℕ) (x : ℕ → ℤ) : ℝ :=
  ∑ j ∈ Finset.range (2 * m), ∑ l ∈ Finset.Ico (j + 1) (2 * m), gg W x j l

lemma QQ_succ (W : ℝ) (x : ℕ → ℤ) (m : ℕ) (hx : StrictMono x) :
    QQ W (m + 1) x = QQ W m x - Dtil W (x (2 * m + 1) - x (2 * m))
      - 2 * ∑ a ∈ uFin m x, ∑ b ∈ Finset.Ico (x (2 * m)) (x (2 * m + 1)), (kk W (b - a)) ^ 2 := by
  set I : Finset ℤ := Finset.Ico (x (2 * m)) (x (2 * m + 1)) with hI
  have hsplit : ∑ a ∈ (uFin m x) ∪ I, ∑ b ∈ (uFin m x) ∪ I, (kk W (b - a)) ^ 2
      = (∑ a ∈ uFin m x, ∑ b ∈ uFin m x, (kk W (b - a)) ^ 2)
        + (∑ a ∈ uFin m x, ∑ b ∈ I, (kk W (b - a)) ^ 2)
        + (∑ a ∈ I, ∑ b ∈ uFin m x, (kk W (b - a)) ^ 2)
        + (∑ a ∈ I, ∑ b ∈ I, (kk W (b - a)) ^ 2) :=
    sum2_union (fun a b => (kk W (b - a)) ^ 2) (uFin m x) I (uFin_disjoint m x hx)
  have hswap : ∑ a ∈ I, ∑ b ∈ uFin m x, (kk W (b - a)) ^ 2
      = ∑ a ∈ uFin m x, ∑ b ∈ I, (kk W (b - a)) ^ 2 :=
    sum2_swap (fun a b => (kk W (b - a)) ^ 2)
      (fun a b => by
        have h : (b - a : ℤ) = -(a - b) := by ring
        rw [h, kk_even])
      (uFin m x) I
  have hcard : (uFin (m + 1) x).card = (uFin m x).card + (x (2 * m + 1) - x (2 * m)).toNat :=
    uFin_card_succ m x hx
  have hIcard : I.card = (x (2 * m + 1) - x (2 * m)).toNat := by
    rw [hI, card_Ico_toNat]
  have hdiag : 2 * W * ((x (2 * m + 1) - x (2 * m)).toNat : ℝ)
        - ∑ a ∈ I, ∑ b ∈ I, (kk W (b - a)) ^ 2
      = - Dtil W (x (2 * m + 1) - x (2 * m)) := by
    have hlt : x (2 * m) < x (2 * m + 1) := hx (Nat.lt_succ_self (2 * m))
    have h := sum_sq_interval W (x (2 * m + 1) - x (2 * m)).toNat (x (2 * m))
    have e : (((x (2 * m + 1) - x (2 * m)).toNat : ℕ) : ℤ) = x (2 * m + 1) - x (2 * m) :=
      Int.toNat_of_nonneg (by omega)
    have hi : I = Finset.Ico (x (2 * m)) (x (2 * m) + (((x (2 * m + 1) - x (2 * m)).toNat : ℕ) : ℤ)) := by
      rw [hI, e]
      congr 1
      omega
    rw [← hi] at h
    rw [h, kk_zero]
    simp only [Dtil]
    push_cast
    ring
  simp only [QQ]
  rw [uFin_succ, ← hI, Finset.card_union_of_disjoint (uFin_disjoint m x hx)]
  rw [hIcard]
  push_cast
  rw [hsplit, hswap]
  have halg : 2 * W * (((uFin m x).card : ℝ) + ((x (2 * m + 1) - x (2 * m)).toNat : ℝ))
      - ((∑ a ∈ uFin m x, ∑ b ∈ uFin m x, (kk W (b - a)) ^ 2)
        + (∑ a ∈ uFin m x, ∑ b ∈ I, (kk W (b - a)) ^ 2)
        + (∑ a ∈ uFin m x, ∑ b ∈ I, (kk W (b - a)) ^ 2)
        + (∑ a ∈ I, ∑ b ∈ I, (kk W (b - a)) ^ 2))
      = (2 * W * ((uFin m x).card : ℝ) - ∑ a ∈ uFin m x, ∑ b ∈ uFin m x, (kk W (b - a)) ^ 2)
        + (2 * W * ((x (2 * m + 1) - x (2 * m)).toNat : ℝ)
          - ∑ a ∈ I, ∑ b ∈ I, (kk W (b - a)) ^ 2)
        - 2 * ∑ a ∈ uFin m x, ∑ b ∈ I, (kk W (b - a)) ^ 2 := by
    ring
  rw [halg, hdiag]
  ring

lemma crossR (W : ℝ) (x : ℕ → ℤ) (m : ℕ) (hx : StrictMono x) :
    ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j *
        (Dtil W (x (2 * m) - x j) - Dtil W (x (2 * m + 1) - x j))
      = -2 * ∑ a ∈ uFin m x, ∑ b ∈ Finset.Ico (x (2 * m)) (x (2 * m + 1)), (kk W (b - a)) ^ 2 := by
  set I : Finset ℤ := Finset.Ico (x (2 * m)) (x (2 * m + 1)) with hI
  have hcross : ∑ a ∈ uFin m x, ∑ b ∈ I, (kk W (b - a)) ^ 2
      = ∑ i ∈ Finset.range m,
          (Gg W (x (2 * m + 1) - x (2 * i)) - Gg W (x (2 * m + 1) - x (2 * i + 1))
            - Gg W (x (2 * m) - x (2 * i)) + Gg W (x (2 * m) - x (2 * i + 1))) := by
    have h := sum_uFin (fun a => ∑ b ∈ I, (kk W (b - a)) ^ 2) m x hx
    rw [h]
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : i < m := Finset.mem_range.mp hi
    have hwz : x (2 * i) ≤ x (2 * i + 1) := le_of_lt (hx (by omega))
    have hzu : x (2 * i + 1) ≤ x (2 * m) := hx.monotone (by omega)
    have huv : x (2 * m) ≤ x (2 * m + 1) := le_of_lt (hx (by omega))
    have hI' : I = Finset.Ico (x (2 * m)) (x (2 * m + 1)) := hI
    have h2 := sum_rect' W (x (2 * i)) (x (2 * i + 1)) (x (2 * m)) (x (2 * m + 1))
      hwz hzu huv
    rw [← hI'] at h2
    rw [h2]
  have hD : ∀ j ∈ Finset.range (2 * m),
      (-1 : ℝ) ^ j * (Dtil W (x (2 * m) - x j) - Dtil W (x (2 * m + 1) - x j))
        = 2 * ((-1 : ℝ) ^ j * (Gg W (x (2 * m) - x j) - Gg W (x (2 * m + 1) - x j)))
          - 2 * W * ((-1 : ℝ) ^ j * ((((x (2 * m) - x j).toNat : ℕ) : ℝ) - (((x (2 * m + 1) - x j).toNat : ℕ) : ℝ))) := by
    intro j hj
    rw [Dtil_eq, Dtil_eq]
    ring
  rw [Finset.sum_congr rfl hD, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hpair := pair_sum_gg W (x (2 * m)) (x (2 * m + 1)) x m
  have hlin := lin_cancel W (x (2 * m)) (x (2 * m + 1)) x m hx rfl rfl
  rw [hpair, hlin, hcross]
  have hpoint : ∀ i ∈ Finset.range m,
      (Gg W (x (2 * m) - x (2 * i)) - Gg W (x (2 * m) - x (2 * i + 1))
        - Gg W (x (2 * m + 1) - x (2 * i)) + Gg W (x (2 * m + 1) - x (2 * i + 1)))
      = -(Gg W (x (2 * m + 1) - x (2 * i)) - Gg W (x (2 * m + 1) - x (2 * i + 1))
        - Gg W (x (2 * m) - x (2 * i)) + Gg W (x (2 * m) - x (2 * i + 1))) := by
    intro i hi
    ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_neg_distrib]
  ring

lemma RR_succ (W : ℝ) (x : ℕ → ℤ) (m : ℕ) :
    RR W (m + 1) x = RR W m x
      + ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j *
          (Dtil W (x (2 * m) - x j) - Dtil W (x (2 * m + 1) - x j))
      - Dtil W (x (2 * m + 1) - x (2 * m)) := by
  simp only [RR]
  have e0 : (2 * (m + 1) : ℕ) = (2 * m + 1) + 1 := by omega
  have hF : ∀ j ∈ Finset.range (2 * m),
      (∑ l ∈ Finset.Ico (j + 1) ((2 * m + 1) + 1), gg W x j l)
        = (∑ l ∈ Finset.Ico (j + 1) (2 * m), gg W x j l)
          + (gg W x j (2 * m) + gg W x j (2 * m + 1)) := by
    intro j hj
    have hj1 : j < 2 * m := Finset.mem_range.mp hj
    rw [Finset.sum_Ico_succ_top (by omega : j + 1 ≤ 2 * m + 1)]
    rw [Finset.sum_Ico_succ_top (by omega : j + 1 ≤ 2 * m)]
    ring
  rw [e0]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have htop : (∑ l ∈ Finset.Ico (2 * m + 1) ((2 * m + 1) + 1), gg W x (2 * m) l)
      = gg W x (2 * m) (2 * m + 1) := by
    rw [Finset.sum_Ico_succ_top (by omega : 2 * m + 1 ≤ 2 * m + 1), Finset.Ico_self,
      Finset.sum_empty, zero_add]
  have htope : (∑ l ∈ Finset.Ico ((2 * m + 1) + 1) ((2 * m + 1) + 1), gg W x (2 * m + 1) l) = 0 := by
    rw [Finset.Ico_self, Finset.sum_empty]
  rw [htop, htope, add_zero]
  rw [Finset.sum_congr rfl hF, Finset.sum_add_distrib]
  have hg1 : ∀ j ∈ Finset.range (2 * m),
      gg W x j (2 * m) = (-1 : ℝ) ^ j * Dtil W (x (2 * m) - x j) := by
    intro j hj
    simp only [gg]
    rw [neg_one_pow_add_two j m]
  have hg2 : ∀ j ∈ Finset.range (2 * m),
      gg W x j (2 * m + 1) = -(-1 : ℝ) ^ j * Dtil W (x (2 * m + 1) - x j) := by
    intro j hj
    simp only [gg]
    rw [neg_one_pow_add_two_succ j m]
  have hg3 : gg W x (2 * m) (2 * m + 1) = - Dtil W (x (2 * m + 1) - x (2 * m)) := by
    simp only [gg]
    have h : ((2 * m) + (2 * m + 1) : ℕ) = 2 * (2 * m) + 1 := by omega
    rw [h, neg_one_pow_two_succ (2 * m)]
    ring
  have hsum : (∑ j ∈ Finset.range (2 * m), (gg W x j (2 * m) + gg W x j (2 * m + 1)))
      = ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j *
          (Dtil W (x (2 * m) - x j) - Dtil W (x (2 * m + 1) - x j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hg1 j hj, hg2 j hj]
    ring
  rw [hsum, hg3]
  ring

lemma QQ_eq_RR (W : ℝ) (x : ℕ → ℤ) (m : ℕ) (hx : StrictMono x) : QQ W m x = RR W m x := by
  induction m with
  | zero => simp [QQ, RR, uFin]
  | succ m ih =>
    rw [QQ_succ W x m hx, RR_succ W x m, ih, crossR W x m hx]
    ring


-- ================= analytic part =================
-- Fourier identity (Parseval for the interval indicator): proven below via
-- Mathlib's `hasSum_sq_fourierCoeffOn`.
lemma a1_exp_val (n : ℤ) (hn : n ≠ 0) (W : ℝ) :
    ∫ x in (-W : ℝ)..W,
        Complex.exp (((((-(2 * Real.pi * ((n : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I)) * (x : ℂ))
      = ((Real.sin (2 * Real.pi * W * ((n : ℤ) : ℝ)) / (Real.pi * ((n : ℤ) : ℝ)) : ℝ) : ℂ) := by
  set θv : ℝ := 2 * Real.pi * W * ((n : ℤ) : ℝ) with hθ
  set uv : ℝ := -(2 * Real.pi * ((n : ℤ) : ℝ)) with hu
  set cv : ℂ := (((uv : ℝ) : ℂ) * Complex.I) with hc0
  have hn2 : ((n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnz : Real.pi * ((n : ℤ) : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero hn2
  have hcv : cv ≠ 0 := by
    rw [hc0]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn2)))
      Complex.I_ne_zero
  rw [integral_exp_mul_complex hcv]
  rw [div_eq_iff hcv]
  have hWc : cv * (W : ℂ) = (((uv * W : ℝ) : ℂ) * Complex.I) := by
    rw [hc0, Complex.ofReal_mul]
    ring
  have hNc : cv * ((-W : ℝ) : ℂ) = (((uv * (-W) : ℝ) : ℂ) * Complex.I) := by
    rw [hc0, Complex.ofReal_mul]
    ring
  have em : uv * W = -θv := by rw [hu, hθ]; ring
  have ep : uv * (-W) = θv := by rw [hu, hθ]; ring
  have hcos1 : Real.cos (uv * W) = Real.cos θv := by
    rw [em, Real.cos_neg]
  have hsin1 : Real.sin (uv * W) = -Real.sin θv := by
    rw [em, Real.sin_neg]
  have hcos2 : Real.cos (uv * (-W)) = Real.cos θv := by
    rw [ep]
  have hsin2 : Real.sin (uv * (-W)) = Real.sin θv := by
    rw [ep]
  have hE1 : Complex.exp (cv * (W : ℂ))
      = ((Real.cos θv : ℝ) : ℂ) - ((Real.sin θv : ℝ) : ℂ) * Complex.I := by
    rw [hWc, Complex.exp_ofReal_mul_I, hcos1, hsin1]
    push_cast
    ring
  have hE2 : Complex.exp (cv * ((-W : ℝ) : ℂ))
      = ((Real.cos θv : ℝ) : ℂ) + ((Real.sin θv : ℝ) : ℂ) * Complex.I := by
    rw [hNc, Complex.exp_ofReal_mul_I, hcos2, hsin2]
  have hval : (Real.sin θv / (Real.pi * ((n : ℤ) : ℝ)) * (uv))
      = -2 * Real.sin θv := by
    rw [hu]
    field_simp
  rw [hE1, hE2]
  have hL : (((Real.cos θv : ℝ) : ℂ) - ((Real.sin θv : ℝ) : ℂ) * Complex.I)
      - (((Real.cos θv : ℝ) : ℂ) + ((Real.sin θv : ℝ) : ℂ) * Complex.I)
      = (-2 : ℂ) * ((Real.sin θv : ℝ) : ℂ) * Complex.I := by ring
  rw [hL]
  have hR : (((Real.sin θv / (Real.pi * ((n : ℤ) : ℝ)) : ℝ) : ℂ))
      = (((Real.sin θv : ℝ) : ℂ)) / (((Real.pi * ((n : ℤ) : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
  have hR5 : ((((Real.sin θv : ℝ) : ℂ)) / (((Real.pi * ((n : ℤ) : ℝ)) : ℝ) : ℂ))
        * (((uv : ℝ) : ℂ))
      = (-2 : ℂ) * (((Real.sin θv : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul, hval]
    push_cast
    ring
  rw [hR, hc0, ← mul_assoc, hR5]

lemma a1_int_ind {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (W : ℝ) (hW : 0 ≤ W) (hW2 : W ≤ 1 / 2) :
    ∫ x in (-1/2 : ℝ)..(1/2), (Set.Ioc (-W) W).indicator g x
      = ∫ x in (-W : ℝ)..W, g x := by
  have hm : MeasurableSet (Set.Ioc (-W : ℝ) W) := measurableSet_Ioc
  have h1 : (∫ x in (-1/2 : ℝ)..(1/2), (Set.Ioc (-W) W).indicator g x)
      = ∫ x in Set.Ioc (-1/2 : ℝ) (1 / 2), (Set.Ioc (-W) W).indicator g x :=
    intervalIntegral.integral_of_le (by norm_num)
  have h2 : (∫ x in Set.Ioc (-1/2 : ℝ) (1 / 2), (Set.Ioc (-W) W).indicator g x)
      = ∫ x in (Set.Ioc (-1/2 : ℝ) (1 / 2)) ∩ Set.Ioc (-W) W, g x := by
    have hA : (∫ x in Set.Ioc (-1/2 : ℝ) (1 / 2), (Set.Ioc (-W) W).indicator g x)
        = ∫ x, (Set.Ioc (-1/2 : ℝ) (1 / 2)).indicator ((Set.Ioc (-W) W).indicator g) x :=
      (MeasureTheory.integral_indicator measurableSet_Ioc).symm
    have hB : (∫ x, (Set.Ioc (-1/2 : ℝ) (1 / 2)).indicator ((Set.Ioc (-W) W).indicator g) x)
        = ∫ x, ((Set.Ioc (-1/2 : ℝ) (1 / 2)) ∩ Set.Ioc (-W) W).indicator g x := by
      rw [Set.indicator_indicator]
    rw [hA, hB, MeasureTheory.integral_indicator (by measurability)]
  have h3 : (Set.Ioc (-1/2 : ℝ) (1 / 2)) ∩ Set.Ioc (-W) W = Set.Ioc (-W) W :=
    Set.inter_eq_self_of_subset_right
      (Set.Ioc_subset_Ioc (by linarith) (by linarith))
  have h4 : (∫ x in Set.Ioc (-W) W, g x) = ∫ x in (-W : ℝ)..W, g x :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  rw [h1, h2, h3, h4]

lemma a1_const_one (W : ℝ) : ∫ x in (-W : ℝ)..W, (1 : ℝ) = 2 * W := by
  rw [intervalIntegral.integral_const]
  push_cast
  ring

lemma a1_coef (W : ℝ) (n : ℤ) (hW : 0 ≤ W) (hW2 : W ≤ 1 / 2) :
    fourierCoeffOn (show (-1 / 2 : ℝ) < 1 / 2 by norm_num)
      ((Set.Ioc (-W : ℝ) W).indicator (fun _ : ℝ => (1 : ℂ))) n
      = ((kk W n : ℝ) : ℂ) := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  rw [fourierCoeffOn_eq_integral]
  have e : ((1 / 2 : ℝ) - (-1 / 2)) = 1 := by norm_num
  rw [e]
  simp only [Complex.ofReal_one, div_one, one_smul]
  have hi : ∀ x : ℝ,
      fourier (-n) (x : AddCircle (1 : ℝ)) • (Set.Ioc (-W) W).indicator (fun _ : ℝ => (1 : ℂ)) x
        = (Set.Ioc (-W) W).indicator (fun x : ℝ => fourier (-n) (x : AddCircle (1 : ℝ))) x := by
    intro x
    by_cases hx : x ∈ Set.Ioc (-W) W
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  have hc1 : (∫ x in (-1 / 2 : ℝ)..(1 / 2),
      fourier (-n) (x : AddCircle (1 : ℝ)) • (Set.Ioc (-W) W).indicator (fun _ : ℝ => (1 : ℂ)) x)
      = ∫ x in (-1 / 2 : ℝ)..(1 / 2),
          (Set.Ioc (-W) W).indicator (fun x : ℝ => fourier (-n) (x : AddCircle (1 : ℝ))) x :=
    intervalIntegral.integral_congr (fun x _ => hi x)
  rw [hc1, a1_int_ind (fun x : ℝ => fourier (-n) (x : AddCircle (1 : ℝ))) W hW hW2]
  have hc2 : (∫ x in (-W : ℝ)..W, fourier (-n) (x : AddCircle (1 : ℝ)))
      = ∫ x in (-W : ℝ)..W,
          Complex.exp (((((-(2 * Real.pi * ((n : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I)) * (x : ℂ)) := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [fourier_coe_apply]
    congr 1
    simp only [Complex.ofReal_one, div_one, Complex.ofReal_neg, Int.cast_neg]
    push_cast
    ring
  rw [hc2]
  by_cases hn : n = 0
  · subst hn
    have h1 : ∀ x : ℝ,
        (Complex.exp (((((-(2 * Real.pi * ((0 : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I)) * (x : ℂ)))
          = (1 : ℂ) := by
      intro x
      simp
    rw [intervalIntegral.integral_congr (fun x _ => h1 x),
      intervalIntegral.integral_const, kk_zero]
    simp only [Complex.real_smul, Complex.ofReal_one, mul_one]
    push_cast
    ring
  · rw [a1_exp_val n hn W, kk_of_ne_zero W hn]

lemma a1_norm_sq (W : ℝ) (i : ℤ) : ‖(((kk W i : ℝ) : ℂ))‖ ^ 2 = (kk W i) ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma a1_memlp (W : ℝ) (hW : 0 ≤ W) (hW2 : W ≤ 1 / 2) :
    MeasureTheory.MemLp ((Set.Ioc (-W : ℝ) W).indicator (fun _ : ℝ => (1 : ℂ))) 2
      (MeasureTheory.volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) := by
  have hm : MeasurableSet (Set.Ioc (-W : ℝ) W) := measurableSet_Ioc
  haveI : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
    (MeasureTheory.isFiniteMeasure_restrict).mpr (by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top)
  refine MeasureTheory.MemLp.of_bound ?_ 1 ?_
  · exact (MeasureTheory.StronglyMeasurable.indicator
      MeasureTheory.stronglyMeasurable_const hm).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    by_cases hx : x ∈ Set.Ioc (-W) W
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]

lemma a1_parseval (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) :
    (∑' i : ℤ, (kk W i) ^ 2) = 2 * W := by
  have hW : 0 ≤ W := le_of_lt hW0
  have hW2 : W ≤ 1 / 2 := le_of_lt hW1
  have hmem := a1_memlp W hW hW2
  have hab : ((-1 / 2 : ℝ) < 1 / 2) := by norm_num
  have hP := tsum_sq_fourierCoeffOn (a := (-1 / 2 : ℝ)) (b := 1 / 2) hab hmem
  have e : ((1 / 2 : ℝ) - (-1 / 2)) = 1 := by norm_num
  rw [e] at hP
  simp only [inv_one, one_smul] at hP
  have hp : ∀ x : ℝ, ‖((Set.Ioc (-W) W).indicator (fun _ : ℝ => (1 : ℂ))) x‖ ^ 2
      = (Set.Ioc (-W) W).indicator (fun _ : ℝ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioc (-W) W
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  have hnorm : (∫ x in (-1 / 2 : ℝ)..(1 / 2),
      ‖((Set.Ioc (-W) W).indicator (fun _ : ℝ => (1 : ℂ))) x‖ ^ 2) = 2 * W := by
    rw [intervalIntegral.integral_congr (fun x _ => hp x),
      a1_int_ind (fun _ : ℝ => (1 : ℝ)) W hW hW2, a1_const_one]
  rw [hnorm] at hP
  have hconv : (∑' i : ℤ,
      ‖fourierCoeffOn hab ((Set.Ioc (-W : ℝ) W).indicator (fun _ : ℝ => (1 : ℂ))) i‖ ^ 2)
      = ∑' i : ℤ, (kk W i) ^ 2 := by
    refine tsum_congr (fun i => ?_)
    have h2 : fourierCoeffOn hab ((Set.Ioc (-W : ℝ) W).indicator (fun _ : ℝ => (1 : ℂ))) i
        = ((kk W i : ℝ) : ℂ) := a1_coef W i hW hW2
    rw [h2]
    exact a1_norm_sq W i
  rw [hconv] at hP
  exact hP

lemma a1_ℤ_summable (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) :
    Summable (fun i : ℤ => (kk W i) ^ 2) := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hmem := a1_memlp W (le_of_lt hW0) (le_of_lt hW1)
  have hab : ((-1 / 2 : ℝ) < 1 / 2) := by norm_num
  have h := hasSum_sq_fourierCoeffOn (a := (-1 / 2 : ℝ)) (b := 1 / 2) hab hmem
  exact h.summable.congr (fun i => by
    have h2 : fourierCoeffOn hab ((Set.Ioc (-W : ℝ) W).indicator (fun _ : ℝ => (1 : ℂ))) i
        = ((kk W i : ℝ) : ℂ) := a1_coef W i (le_of_lt hW0) (le_of_lt hW1)
    rw [h2]
    exact a1_norm_sq W i)

lemma A1sum (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) :
    Summable (fun t : ℕ => (kk W ((t : ℕ) : ℤ)) ^ 2) :=
  (summable_int_iff_summable_nat_and_neg (f := fun i : ℤ => (kk W i) ^ 2)).mp
    (a1_ℤ_summable W hW0 hW1) |>.1

lemma A1 (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) :
    ∑' t : ℕ, (kk W ((t : ℕ) : ℤ)) ^ 2 = W + 2 * W ^ 2 := by
  have hp := a1_parseval W hW0 hW1
  have hs := A1sum W hW0 hW1
  have hsℤ := a1_ℤ_summable W hW0 hW1
  have hEven : Function.Even (fun i : ℤ => (kk W i) ^ 2) := by
    intro i
    show (kk W (-i)) ^ 2 = (kk W i) ^ 2
    rw [kk_even W i]
  have hk0 : (kk W (0 : ℤ)) ^ 2 = 4 * W ^ 2 := by
    rw [kk_zero]
    ring
  have h0n : (kk W ((0 : ℕ) : ℤ)) ^ 2 = (kk W (0 : ℤ)) ^ 2 := rfl
  have hsplit : (∑' i : ℤ, (kk W i) ^ 2)
      = (kk W (0 : ℤ)) ^ 2 + 2 * (∑' n : ℕ+, (kk W ((n : ℕ) : ℤ)) ^ 2) := by
    have h := tsum_int_eq_zero_add_two_mul_tsum_pnat (G := ℝ)
      (f := fun i : ℤ => (kk W i) ^ 2) hEven hsℤ
    have h2 : (2:ℝ) * (∑' n : ℕ+, (kk W ((n : ℕ) : ℤ)) ^ 2)
        = 2 • (∑' n : ℕ+, (kk W ((n : ℕ) : ℤ)) ^ 2) := by norm_num
    linarith
  have hpnat : (∑' n : ℕ+, (kk W ((n : ℕ) : ℤ)) ^ 2)
      = ∑' n : ℕ, (kk W (((n + 1 : ℕ) : ℕ) : ℤ)) ^ 2 := by
    exact tsum_pnat_eq_tsum_succ (f := fun k : ℕ => (kk W ((k : ℕ) : ℤ)) ^ 2)
  have hsum1 : (∑ i ∈ Finset.range 1, (kk W ((i : ℕ) : ℤ)) ^ 2)
      + (∑' i : ℕ, (kk W (((i + 1 : ℕ) : ℕ) : ℤ)) ^ 2)
      = ∑' t : ℕ, (kk W ((t : ℕ) : ℤ)) ^ 2 :=
    Summable.sum_add_tsum_nat_add 1 hs
  have hr1 : (∑ i ∈ Finset.range 1, (kk W ((i : ℕ) : ℤ)) ^ 2) = (kk W (0 : ℤ)) ^ 2 := by
    have : Finset.range 1 = {0} := by norm_num
    rw [this]
    simp
  have hS : (∑' n : ℕ, (kk W (((n + 1 : ℕ) : ℕ) : ℤ)) ^ 2) = W - 2 * W ^ 2 := by
    rw [hp, hk0, hpnat] at hsplit
    have h2 : (2:ℝ) * (W - 2 * W ^ 2) = 2 * W - 4 * W ^ 2 := by ring
    linarith
  rw [hr1, hk0] at hsum1
  linarith [hS, hsum1]

noncomputable def Tailk (W : ℝ) (r : ℕ) : ℝ := ∑' n : ℕ, (kk W ((n + r : ℕ) : ℤ)) ^ 2

lemma tsum_telesc (g : ℕ → ℝ) (hs : Summable (fun n => g n - g (n + 1)))
    (hconv : Filter.Tendsto g Filter.atTop (nhds 0)) :
    ∑' n : ℕ, (g n - g (n + 1)) = g 0 := by
  have hpartial : ∀ n : ℕ, ∑ i ∈ Finset.range n, (g i - g (i + 1)) = g 0 - g n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hT : Filter.Tendsto
      (fun n => ∑ i ∈ Finset.range n, (g i - g (i + 1))) Filter.atTop (nhds (g 0 - 0)) := by
    have e : (fun n => ∑ i ∈ Finset.range n, (g i - g (i + 1))) = (fun n => g 0 - g n) := by
      funext n
      exact hpartial n
    rw [e]
    have hc : Filter.Tendsto (fun _ : ℕ => g 0) Filter.atTop (nhds (g 0)) :=
      tendsto_const_nhds
    exact Filter.Tendsto.sub hc hconv
  have hsum : HasSum (fun n => g n - g (n + 1)) (g 0 - 0) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hs.norm).mpr hT
  rw [sub_zero] at hsum
  exact hsum.tsum_eq

lemma sum_Ico_telesc (f : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f t - f (t + 1)) = f a - f b := by
  induction b generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst this
    simp
  | succ b ih =>
    by_cases h1 : a ≤ b
    · rw [Finset.sum_Ico_succ_top h1, ih a h1]
      ring
    · have ha : a = b + 1 := by omega
      subst ha
      rw [Finset.Ico_self, Finset.sum_empty]
      ring

lemma inv_sq_le_telesc (n : ℕ) (hn : 1 ≤ n) :
    (((n : ℕ) : ℝ)⁻¹) ^ 2 ≤ 2 * ((((n : ℕ) : ℝ)⁻¹) - ((((n + 1 : ℕ) : ℝ)⁻¹))) := by
  have h1 : 0 < (n : ℝ) := by positivity
  have h2 : 0 < ((n : ℝ) + 1) := by positivity
  have h3 : (((n : ℕ) : ℝ)⁻¹) - ((((n + 1 : ℕ) : ℝ)⁻¹))
      = (((n : ℝ) * ((n : ℝ) + 1))⁻¹) := by
    have e : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by norm_cast
    rw [e]
    field_simp
    ring
  rw [h3]
  have h4 : (((n : ℕ) : ℝ)⁻¹) ^ 2 = (((n : ℝ) * (n : ℝ))⁻¹) := by
    rw [sq, mul_inv]
  rw [h4]
  have h5 : 0 < (n : ℝ) * (n : ℝ) := by positivity
  have h6 : 0 < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  rw [← one_div, ← one_div]
  have e5 : (2 : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1)))
      = 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by ring
  rw [e5, div_le_div_iff₀ h5 h6]
  nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
lemma tail_inv_sq_le (r : ℕ) (hr : 1 ≤ r) :
    (∑' t : ℕ, (((t + r : ℕ) : ℝ)⁻¹) ^ 2) ≤ 2 / ((r : ℕ) : ℝ) := by
  have hbase : Summable (fun n : ℕ => (((n : ℕ) : ℝ)⁻¹) ^ 2) := by
    have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    convert h using 1
    funext n
    rw [one_div, inv_pow]
  have hbase2 : Summable (fun n : ℕ => (((((n : ℝ) + 1))⁻¹) ^ 2)) := by
    convert (summable_nat_add_iff 1).mpr hbase using 1
    funext n
    simp only [Nat.cast_add, Nat.cast_one]
  have hg : ∀ t : ℕ, (((t + r : ℕ) : ℝ)⁻¹) ^ 2
      ≤ 2 * ((((t + r : ℕ) : ℝ)⁻¹) - ((((t + 1 + r : ℕ) : ℝ)⁻¹))) := by
    intro t
    have h1 : 1 ≤ t + r := by omega
    have h2 := inv_sq_le_telesc (t + r) h1
    have he : ((t + r : ℕ) + 1 : ℕ) = (t + 1 + r : ℕ) := by omega
    rw [he] at h2
    exact h2
  have hform : ∀ t : ℕ, (((t + r : ℕ) : ℝ)⁻¹) - ((((t + 1 + r : ℕ) : ℝ)⁻¹))
      = (((((t + r : ℕ) : ℝ) * (((t + r : ℕ) : ℝ) + 1)))⁻¹) := by
    intro t
    have e : (((t + 1 + r : ℕ) : ℝ)) = ((t + r : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [e]
    field_simp
    ring
  have hs : Summable (fun n => (((n + r : ℕ) : ℝ)⁻¹) - ((((n + 1 + r : ℕ) : ℝ)⁻¹))) := by
    have heq : (fun n => (((n + r : ℕ) : ℝ)⁻¹) - ((((n + 1 + r : ℕ) : ℝ)⁻¹)))
        = (fun n => (((((n + r : ℕ) : ℝ) * (((n + r : ℕ) : ℝ) + 1)))⁻¹)) := by
      funext n
      exact hform n
    rw [heq]
    have hbound : ∀ n : ℕ, (((((n + r : ℕ) : ℝ) * (((n + r : ℕ) : ℝ) + 1)))⁻¹)
        ≤ (((((n : ℝ) + 1))⁻¹) ^ 2) := by
      intro n
      have h4 : (((((n : ℝ) + 1))⁻¹) ^ 2 = ((((((n : ℝ) + 1) ^ 2)))⁻¹)) := by rw [sq, sq, ← mul_inv]
      rw [h4, inv_le_inv₀ (by positivity) (by positivity)]
      have e1 : (((n + r : ℕ) : ℝ)) = (n : ℝ) + ((r : ℕ) : ℝ) := by simp only [Nat.cast_add]
      rw [e1]
      have h5 : (1 : ℝ) ≤ ((r : ℕ) : ℝ) := by exact_mod_cast hr
      have h6 : ((n : ℝ) + 1) ≤ ((n : ℝ) + ((r : ℕ) : ℝ)) := by linarith
      have h7 : ((n : ℝ) + 1) ≤ ((n : ℝ) + ((r : ℕ) : ℝ) + 1) := by linarith
      have h8 : 0 ≤ ((n : ℝ) + 1) := by positivity
      rw [sq]
      exact mul_le_mul h6 h7 h8 (by positivity)
    have hpos : ∀ n : ℕ, (0 : ℝ) ≤ (((((n + r : ℕ) : ℝ) * (((n + r : ℕ) : ℝ) + 1)))⁻¹) := by
      intro n
      positivity
    exact Summable.of_nonneg_of_le hpos hbound hbase2
  have hconv : Filter.Tendsto (fun n : ℕ => (((n + r : ℕ) : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n + r : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      exact (Filter.tendsto_add_atTop_iff_nat r).2 h2
    convert h using 1
    funext n
    rw [one_div]
  have hsum := tsum_telesc (fun n => (((n + r : ℕ) : ℝ)⁻¹)) hs hconv
  have hz : (((0 + r : ℕ) : ℝ)⁻¹) = (((r : ℕ) : ℝ)⁻¹) := by simp
  have h2 : (∑' t : ℕ, 2 * ((((t + r : ℕ) : ℝ)⁻¹) - ((((t + 1 + r : ℕ) : ℝ)⁻¹))))
      = 2 / ((r : ℕ) : ℝ) := by
    rw [tsum_mul_left, hsum, hz]
    rw [show (2 / ((r : ℕ) : ℝ) : ℝ) = 2 * (((r : ℕ) : ℝ)⁻¹) by rw [div_eq_mul_inv]]
  have hsum1 : Summable (fun t : ℕ => (((t + r : ℕ) : ℝ)⁻¹) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) hbase2
    have e1 : (((t + r : ℕ) : ℝ)) = (t : ℝ) + ((r : ℕ) : ℝ) := by simp only [Nat.cast_add]
    rw [e1]
    have h5 : (1 : ℝ) ≤ ((r : ℕ) : ℝ) := by exact_mod_cast hr
    have h4 : (((((t : ℝ) + 1))⁻¹) ^ 2 = ((((((t : ℝ) + 1) ^ 2)))⁻¹)) := by rw [sq, sq, ← mul_inv]
    rw [h4, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
    have h6 : ((t : ℝ) + 1) ≤ ((t : ℝ) + ((r : ℕ) : ℝ)) := by linarith
    exact pow_le_pow_left₀ (by positivity) h6 2
  have hle : (∑' t : ℕ, (((t + r : ℕ) : ℝ)⁻¹) ^ 2)
      ≤ (∑' t : ℕ, 2 * ((((t + r : ℕ) : ℝ)⁻¹) - ((((t + 1 + r : ℕ) : ℝ)⁻¹)))) :=
    Summable.tsum_le_tsum (fun t => hg t) hsum1 (hs.mul_left 2)
  linarith

lemma kk_sq_le (W : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    (kk W ((t : ℕ) : ℤ)) ^ 2 ≤ 1 / (Real.pi ^ 2 * ((t : ℕ) : ℝ) ^ 2) := by
  have htz : ((t : ℕ) : ℤ) ≠ 0 := by
    have : (1 : ℤ) ≤ (t : ℕ) := by exact_mod_cast ht
    omega
  rw [kk_of_ne_zero W htz, div_pow]
  have hsin : Real.sin (2 * Real.pi * W * ((t : ℕ) : ℤ)) ^ 2 ≤ 1 := by
    have h1 : |Real.sin (2 * Real.pi * W * ((t : ℕ) : ℤ))| ≤ 1 := Real.abs_sin_le_one _
    have h2 : Real.sin (2 * Real.pi * W * ((t : ℕ) : ℤ)) ≤ 1 := le_trans (le_abs_self _) h1
    have h3 : -1 ≤ Real.sin (2 * Real.pi * W * ((t : ℕ) : ℤ)) := neg_le_of_abs_le h1
    nlinarith
  have hden : (Real.pi * ((t : ℕ) : ℤ)) ^ 2 = Real.pi ^ 2 * ((t : ℕ) : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hden]
  have hpos : 0 < Real.pi ^ 2 * ((t : ℕ) : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos hpos]
  exact mul_le_mul_of_nonneg_right hsin (by positivity)

lemma tail_kk_le (W : ℝ) (r : ℕ) (hr : 1 ≤ r) (hW0 : 0 < W) (hW1 : W < 1 / 2) :
    2 * ((r : ℕ) : ℝ) * Tailk W r ≤ 4 / Real.pi ^ 2 := by
  have hbase : Summable (fun n : ℕ => (((n : ℕ) : ℝ)⁻¹) ^ 2) := by
    have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    convert h using 1
    funext n
    rw [one_div, inv_pow]
  have hshift : Summable (fun n : ℕ => (((((n + r : ℕ) : ℝ))⁻¹) ^ 2)) :=
    (summable_nat_add_iff r).mpr hbase
  have hpt : ∀ n : ℕ, (kk W ((n + r : ℕ) : ℤ)) ^ 2
      ≤ (1 / Real.pi ^ 2) * (((((n + r : ℕ) : ℝ))⁻¹) ^ 2) := by
    intro n
    have hs : 1 ≤ n + r := by omega
    have h1 := kk_sq_le W (n + r) hs
    have e : (1 / (Real.pi ^ 2 * ((n + r : ℕ) : ℝ) ^ 2) : ℝ)
        = (1 / Real.pi ^ 2) * (((((n + r : ℕ) : ℝ))⁻¹) ^ 2) := by
      field_simp
    exact h1.trans (le_of_eq e)
  have hsum2 : Summable (fun n : ℕ => (1 / Real.pi ^ 2) * (((((n + r : ℕ) : ℝ))⁻¹) ^ 2)) :=
    hshift.mul_left _
  have hsum1 : Summable (fun n : ℕ => (kk W ((n + r : ℕ) : ℤ)) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hpt hsum2
  have hT : Tailk W r ≤ ∑' n : ℕ, (1 / Real.pi ^ 2) * (((((n + r : ℕ) : ℝ))⁻¹) ^ 2) :=
    Summable.tsum_le_tsum hpt hsum1 hsum2
  have h3 : (∑' n : ℕ, (1 / Real.pi ^ 2) * (((((n + r : ℕ) : ℝ))⁻¹) ^ 2))
      = (1 / Real.pi ^ 2) * (∑' n : ℕ, (((((n + r : ℕ) : ℝ))⁻¹) ^ 2)) := tsum_mul_left
  have h4 : (∑' n : ℕ, (((((n + r : ℕ) : ℝ))⁻¹) ^ 2)) ≤ 2 / ((r : ℕ) : ℝ) := tail_inv_sq_le r hr
  have h5 : (1 / Real.pi ^ 2) * (∑' n : ℕ, (((((n + r : ℕ) : ℝ))⁻¹) ^ 2))
      ≤ (1 / Real.pi ^ 2) * (2 / ((r : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : Tailk W r ≤ (1 / Real.pi ^ 2) * (2 / ((r : ℕ) : ℝ)) := by linarith
  have h7 : 2 * ((r : ℕ) : ℝ) * Tailk W r
      ≤ 2 * ((r : ℕ) : ℝ) * ((1 / Real.pi ^ 2) * (2 / ((r : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have h8 : 2 * ((r : ℕ) : ℝ) * ((1 / Real.pi ^ 2) * (2 / ((r : ℕ) : ℝ))) = 4 / Real.pi ^ 2 := by
    have hr0 : (0 : ℝ) < r := by positivity
    field_simp
    ring
  linarith

lemma harmonic_bound (r : ℕ) (hr : 1 ≤ r) :
    |(∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ)| ≤ 1 := by
  have hform : (∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹)
      = ((harmonic (r - 1) : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have he : Finset.Ico 1 r = Finset.Icc 1 (r - 1) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [he]
  have hlo : Real.log ((r : ℕ) : ℝ) ≤ ((harmonic (r - 1) : ℚ) : ℝ) := by
    have h1 : ((r : ℕ) : ℝ) = (((r - 1) + 1 : ℕ) : ℝ) := by
      rw [Nat.sub_add_cancel hr]
    rw [h1]
    exact log_add_one_le_harmonic (r - 1)
  have hhi : ((harmonic (r - 1) : ℚ) : ℝ) ≤ 1 + Real.log ((r : ℕ) : ℝ) := by
    have h2 := harmonic_le_one_add_log (r - 1)
    have h3 : Real.log ((r - 1 : ℕ) : ℝ) ≤ Real.log ((r : ℕ) : ℝ) := by
      rcases Nat.eq_or_lt_of_le hr with heq | hlt
      · subst heq
        simp
      · have h4 : (0 : ℕ) < r - 1 := by omega
        exact Real.log_le_log (by exact_mod_cast h4) (by exact_mod_cast (Nat.sub_le _ _))
    linarith
  rw [hform]
  rw [abs_sub_le_iff]
  constructor <;> linarith

lemma cos_sum_key (W : ℝ) (t : ℕ) :
    2 * Real.sin (2 * Real.pi * W) * Real.cos (4 * Real.pi * W * (t : ℝ))
      = Real.sin (4 * Real.pi * W * ((((t + 1 : ℕ) : ℝ) - 1 / 2)))
        - Real.sin (4 * Real.pi * W * (((t : ℕ) : ℝ) - 1 / 2)) := by
  have h := Real.sin_sub_sin (x := 4 * Real.pi * W * ((((t + 1 : ℕ) : ℝ) - 1 / 2)))
    (y := 4 * Real.pi * W * (((t : ℕ) : ℝ) - 1 / 2))
  have e1 : (4 * Real.pi * W * ((((t + 1 : ℕ) : ℝ) - 1 / 2))
      + 4 * Real.pi * W * (((t : ℕ) : ℝ) - 1 / 2)) / 2 = 4 * Real.pi * W * ((t : ℕ) : ℝ) := by
    push_cast
    ring
  have e2 : (4 * Real.pi * W * ((((t + 1 : ℕ) : ℝ) - 1 / 2))
      - 4 * Real.pi * W * (((t : ℕ) : ℝ) - 1 / 2)) / 2 = 2 * Real.pi * W := by
    push_cast
    ring
  rw [e1, e2] at h
  exact h.symm

lemma cos_sum_id (W : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    2 * Real.sin (2 * Real.pi * W) * (∑ t ∈ Finset.Ico 1 n, Real.cos (4 * Real.pi * W * (t : ℝ)))
      = Real.sin (4 * Real.pi * W * (((n : ℕ) : ℝ) - 1 / 2)) - Real.sin (2 * Real.pi * W) := by
  have hkey : ∀ t : ℕ,
      2 * Real.sin (2 * Real.pi * W) * Real.cos (4 * Real.pi * W * (t : ℝ))
        = Real.sin (4 * Real.pi * W * ((((t + 1 : ℕ) : ℝ) - 1 / 2)))
          - Real.sin (4 * Real.pi * W * (((t : ℕ) : ℝ) - 1 / 2)) := fun t => cos_sum_key W t
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun t _ => hkey t)]
  have htele : (∑ t ∈ Finset.Ico 1 n,
      (Real.sin (4 * Real.pi * W * ((((t + 1 : ℕ) : ℝ) - 1 / 2)))
        - Real.sin (4 * Real.pi * W * (((t : ℕ) : ℝ) - 1 / 2))))
      = Real.sin (4 * Real.pi * W * (((n : ℕ) : ℝ) - 1 / 2))
        - Real.sin (4 * Real.pi * W * ((((1 : ℕ) : ℝ) - 1 / 2))) := by
    have hi : ∀ m : ℕ, 1 ≤ m →
        (∑ t ∈ Finset.Ico 1 m,
          (Real.sin (4 * Real.pi * W * ((((t + 1 : ℕ) : ℝ) - 1 / 2)))
            - Real.sin (4 * Real.pi * W * (((t : ℕ) : ℝ) - 1 / 2))))
        = Real.sin (4 * Real.pi * W * (((m : ℕ) : ℝ) - 1 / 2))
          - Real.sin (4 * Real.pi * W * ((((1 : ℕ) : ℝ) - 1 / 2))) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases h1 : 1 ≤ m
        · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m), ih h1]
          ring
        · have hm0 : m = 0 := by omega
          subst hm0
          rw [Finset.Ico_self, Finset.sum_empty]
          ring
    exact hi n hn
  rw [htele]
  have h1 : Real.sin (4 * Real.pi * W * ((((1 : ℕ) : ℝ) - 1 / 2))) = Real.sin (2 * Real.pi * W) := by
    norm_num
    ring_nf
  rw [h1]

lemma cos_sum_bound (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) (n : ℕ) :
    |∑ t ∈ Finset.Ico 1 n, Real.cos (4 * Real.pi * W * (t : ℝ))| ≤ 1 / Real.sin (2 * Real.pi * W) := by
  have hsin : 0 < Real.sin (2 * Real.pi * W) := by
    have h6 : 0 < 2 * Real.pi * W ∧ 2 * Real.pi * W < Real.pi := by
      constructor <;> nlinarith [Real.pi_pos, hW0, hW1]
    exact Real.sin_pos_of_pos_of_lt_pi h6.1 h6.2
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [Finset.Ico_eq_empty_of_le (by omega : (0:ℕ) ≤ 1), Finset.sum_empty, abs_zero]
    exact div_nonneg zero_le_one (le_of_lt hsin)
  · have hid := cos_sum_id W n hpos
    have htri : |Real.sin (4 * Real.pi * W * (((n : ℕ) : ℝ) - 1 / 2)) - Real.sin (2 * Real.pi * W)|
        ≤ 2 := by
      have a1 : |Real.sin (4 * Real.pi * W * (((n : ℕ) : ℝ) - 1 / 2))| ≤ 1 := Real.abs_sin_le_one _
      have a2 : |Real.sin (2 * Real.pi * W)| ≤ 1 := Real.abs_sin_le_one _
      have h0 := abs_sub_le (Real.sin (4 * Real.pi * W * (((n : ℕ) : ℝ) - 1 / 2)))
        (0:ℝ) (Real.sin (2 * Real.pi * W))
      simp only [sub_zero, zero_sub, abs_neg] at h0
      linarith
    have habs : |(2 * Real.sin (2 * Real.pi * W))
        * (∑ t ∈ Finset.Ico 1 n, Real.cos (4 * Real.pi * W * (t : ℝ)))|
        = (2 * Real.sin (2 * Real.pi * W))
          * |∑ t ∈ Finset.Ico 1 n, Real.cos (4 * Real.pi * W * (t : ℝ))| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin (2 * Real.pi * W))]
    have hcalc : (2 * Real.sin (2 * Real.pi * W))
        * |∑ t ∈ Finset.Ico 1 n, Real.cos (4 * Real.pi * W * (t : ℝ))| ≤ 2 := by
      rw [← habs, hid]
      exact htri
    have h3 : (2 * Real.sin (2 * Real.pi * W)) * (1 / Real.sin (2 * Real.pi * W)) = 2 := by
      field_simp
    have h4 : (2 * Real.sin (2 * Real.pi * W))
        * |∑ t ∈ Finset.Ico 1 n, Real.cos (4 * Real.pi * W * (t : ℝ))|
        ≤ (2 * Real.sin (2 * Real.pi * W)) * (1 / Real.sin (2 * Real.pi * W)) := by
      rw [h3]
      exact hcalc
    exact (mul_le_mul_iff_of_pos_left (by positivity :
      (0:ℝ) < 2 * Real.sin (2 * Real.pi * W))).mp h4

lemma abel_core (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) (N : ℕ) :
    |∑ s ∈ Finset.range N,
        (((s + 1 : ℕ) : ℝ)⁻¹) * Real.cos (4 * Real.pi * W * (((s + 1 : ℕ) : ℝ)))|
      ≤ 1 / Real.sin (2 * Real.pi * W) := by
  have hsin : 0 < Real.sin (2 * Real.pi * W) := by
    have h6 : 0 < 2 * Real.pi * W ∧ 2 * Real.pi * W < Real.pi := by
      constructor <;> nlinarith [Real.pi_pos, hW0, hW1]
    exact Real.sin_pos_of_pos_of_lt_pi h6.1 h6.2
  set f : ℕ → ℝ := (fun s => (((s + 1 : ℕ) : ℝ)⁻¹)) with hf
  set G : ℕ → ℝ := (fun k => ∑ j ∈ Finset.range k,
    Real.cos (4 * Real.pi * W * (((j + 1 : ℕ) : ℝ)))) with hG
  have hGb : ∀ k : ℕ, |G k| ≤ 1 / Real.sin (2 * Real.pi * W) := by
    intro k
    have hb : G k = ∑ t ∈ Finset.Ico 1 (k + 1), Real.cos (4 * Real.pi * W * (t : ℝ)) := by
      show (∑ j ∈ Finset.range k, Real.cos (4 * Real.pi * W * (((j + 1 : ℕ) : ℝ))))
        = ∑ t ∈ Finset.Ico 1 (k + 1), Real.cos (4 * Real.pi * W * (t : ℝ))
      rw [Finset.range_eq_Ico]
      have h := Finset.sum_Ico_add'
        (fun x : ℕ => Real.cos (4 * Real.pi * W * ((x : ℕ) : ℝ))) 0 k 1
      have e1 : (0 + 1 : ℕ) = 1 := by omega
      rw [e1] at h
      exact h
    rw [hb]
    exact cos_sum_bound W hW0 hW1 (k + 1)
  have hmono : ∀ i : ℕ, f (i + 1) ≤ f i := by
    intro i
    have h1 : (((i + 1 : ℕ) : ℝ)) ≤ (((i + 2 : ℕ) : ℝ)) := by norm_cast; omega
    have h2 : (0 : ℝ) < (((i + 1 : ℕ) : ℝ)) := by positivity
    have h3 : (0 : ℝ) < (((i + 2 : ℕ) : ℝ)) := by positivity
    simp only [hf]
    exact (inv_le_inv₀ h3 h2).mpr h1
  have hf0 : f 0 = 1 := by
    simp only [hf]
    norm_num
  have hsum_eq : (∑ s ∈ Finset.range N, f s * Real.cos (4 * Real.pi * W * (((s + 1 : ℕ) : ℝ))))
      = (∑ s ∈ Finset.range N, f s • Real.cos (4 * Real.pi * W * (((s + 1 : ℕ) : ℝ)))) := by
    exact Finset.sum_congr rfl (fun s _ => (smul_eq_mul _ _).symm)
  have hparts := Finset.sum_range_by_parts
    (fun s => f s) (fun s => Real.cos (4 * Real.pi * W * (((s + 1 : ℕ) : ℝ)))) N
  have hbound : |f (N - 1) • G N - ∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) • G (i + 1)|
      ≤ 1 / Real.sin (2 * Real.pi * W) := by
    have t1 : |f (N - 1) • G N - ∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) • G (i + 1)|
        ≤ |f (N - 1) • G N| + |∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) • G (i + 1)| := by
      have h0 := abs_sub_le (f (N - 1) • G N) 0
        (∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) • G (i + 1))
      simpa using h0
    have t2 : |∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) • G (i + 1)|
        ≤ ∑ i ∈ Finset.range (N - 1), |(f (i + 1) - f i) • G (i + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    have t3 : ∀ i : ℕ, |(f (i + 1) - f i) • G (i + 1)| = (f i - f (i + 1)) * |G (i + 1)| := by
      intro i
      rw [smul_eq_mul, abs_mul]
      have hle : f (i + 1) - f i ≤ 0 := sub_nonpos.mpr (hmono i)
      rw [abs_of_nonpos hle]
      ring
    have t4 : |f (N - 1) • G N| = f (N - 1) * |G N| := by
      rw [smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ f (N - 1))]
    have htele : (∑ i ∈ Finset.range (N - 1), (f i - f (i + 1))) = f 0 - f (N - 1) := by
      rw [Finset.range_eq_Ico]
      exact sum_Ico_telesc f 0 (N - 1) (by omega : 0 ≤ N - 1)
    have t5 : ∑ i ∈ Finset.range (N - 1), (f i - f (i + 1)) * |G (i + 1)|
        ≤ (1 / Real.sin (2 * Real.pi * W)) * (f 0 - f (N - 1)) := by
      have h5 : ∀ i ∈ Finset.range (N - 1),
          (f i - f (i + 1)) * |G (i + 1)| ≤ (f i - f (i + 1)) * (1 / Real.sin (2 * Real.pi * W)) := by
        intro i hi
        exact mul_le_mul_of_nonneg_left (hGb (i + 1)) (sub_nonneg.mpr (hmono i))
      have h6 := Finset.sum_le_sum h5
      have h7 : (∑ i ∈ Finset.range (N - 1), (f i - f (i + 1)) * (1 / Real.sin (2 * Real.pi * W)))
          = (∑ i ∈ Finset.range (N - 1), (f i - f (i + 1))) * (1 / Real.sin (2 * Real.pi * W)) :=
        (Finset.sum_mul _ _ _).symm
      rw [h7, htele] at h6
      have h8 : (f 0 - f (N - 1)) * (1 / Real.sin (2 * Real.pi * W))
          = (1 / Real.sin (2 * Real.pi * W)) * (f 0 - f (N - 1)) := by ring
      rw [h8] at h6
      exact h6
    have t7 : |f (N - 1) • G N| ≤ f (N - 1) * (1 / Real.sin (2 * Real.pi * W)) := by
      rw [t4]
      exact mul_le_mul_of_nonneg_left (hGb N) (by positivity)
    have t8 : f (N - 1) * (1 / Real.sin (2 * Real.pi * W))
        + (1 / Real.sin (2 * Real.pi * W)) * (f 0 - f (N - 1))
        = 1 / Real.sin (2 * Real.pi * W) := by
      rw [hf0]
      field_simp
      ring
    have u1 : |∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) • G (i + 1)|
        ≤ ∑ i ∈ Finset.range (N - 1), (f i - f (i + 1)) * |G (i + 1)| := by
      have e1 : (∑ i ∈ Finset.range (N - 1), |(f (i + 1) - f i) • G (i + 1)|)
          = ∑ i ∈ Finset.range (N - 1), (f i - f (i + 1)) * |G (i + 1)| :=
        Finset.sum_congr rfl (fun i _ => t3 i)
      rw [e1] at t2
      exact t2
    have t9 : |f (N - 1) • G N| + |∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) • G (i + 1)|
        ≤ 1 / Real.sin (2 * Real.pi * W) := by
      have u2 : |f (N - 1) • G N| + ∑ i ∈ Finset.range (N - 1), (f i - f (i + 1)) * |G (i + 1)|
          ≤ f (N - 1) * (1 / Real.sin (2 * Real.pi * W))
            + (1 / Real.sin (2 * Real.pi * W)) * (f 0 - f (N - 1)) := by
        linarith
      linarith
    linarith
  rw [hsum_eq, hparts]
  exact hbound

lemma dirichlet_bound (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) (n : ℕ) :
    |∑ t ∈ Finset.Ico 1 n, Real.cos (4 * Real.pi * W * t) / (t : ℝ)|
      ≤ 2 / Real.sin (2 * Real.pi * W) := by
  have hsin : 0 < Real.sin (2 * Real.pi * W) := by
    have h6 : 0 < 2 * Real.pi * W ∧ 2 * Real.pi * W < Real.pi := by
      constructor <;> nlinarith [Real.pi_pos, hW0, hW1]
    exact Real.sin_pos_of_pos_of_lt_pi h6.1 h6.2
  have hshift : (∑ t ∈ Finset.Ico 1 n, Real.cos (4 * Real.pi * W * (t : ℝ)) / (t : ℝ))
      = ∑ s ∈ Finset.range (n - 1),
          (((s + 1 : ℕ) : ℝ)⁻¹) * Real.cos (4 * Real.pi * W * (((s + 1 : ℕ) : ℝ))) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · have hA : (∑ t ∈ Finset.Ico 1 n, Real.cos (4 * Real.pi * W * (t : ℝ)) / (t : ℝ))
          = ∑ s ∈ Finset.Ico 0 (n - 1),
              Real.cos (4 * Real.pi * W * (((s + 1 : ℕ) : ℝ))) / (((s + 1 : ℕ) : ℝ)) := by
        have h := Finset.sum_Ico_add'
          (fun x : ℕ => Real.cos (4 * Real.pi * W * ((x : ℕ) : ℝ)) / ((x : ℕ) : ℝ)) 0 (n - 1) 1
        have e1 : (0 + 1 : ℕ) = 1 := by omega
        have e2 : (n - 1 + 1 : ℕ) = n := Nat.sub_add_cancel hpos
        rw [e1, e2] at h
        rw [← h]
      rw [hA, Finset.range_eq_Ico]
      exact Finset.sum_congr rfl (fun s _ => by rw [div_eq_mul_inv, mul_comm])
  rw [hshift]
  have hb := abel_core W hW0 hW1 (n - 1)
  have hle : 1 / Real.sin (2 * Real.pi * W) ≤ 2 / Real.sin (2 * Real.pi * W) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hsin)
    norm_num
  linarith

lemma sum_t_k_sq (W : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ∑ t ∈ Finset.Ico 1 r, (((t : ℕ) : ℝ) * (kk W (t : ℤ)) ^ 2)
      = (1 / (2 * Real.pi ^ 2)) *
        (∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹
          - ∑ t ∈ Finset.Ico 1 r, Real.cos (4 * Real.pi * W * t) / (t : ℝ)) := by
  have hpt : ∀ t ∈ Finset.Ico 1 r, (((t : ℕ) : ℝ) * (kk W (t : ℤ)) ^ 2)
      = (1 / (2 * Real.pi ^ 2)) *
          (((t : ℕ) : ℝ)⁻¹ - Real.cos (4 * Real.pi * W * t) / (t : ℝ)) := by
    intro t ht
    simp only [Finset.mem_Ico] at ht
    have ht0 : (t : ℤ) ≠ 0 := by
      have : (1 : ℤ) ≤ t := by exact_mod_cast ht.1
      omega
    have hk := kk_sq W (t : ℤ) ht0
    have e1 : (2 * Real.pi * W * (t : ℤ) * 2 : ℝ) = 4 * Real.pi * W * ((t : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hk, e1]
    push_cast
    have ht1 : (0 : ℝ) < t := by
      have : (0 : ℕ) < t := by omega
      exact_mod_cast this
    field_simp
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]

lemma sum_k_sq_tail (W : ℝ) (r : ℕ) (hr : 1 ≤ r) (hW0 : 0 < W) (hW1 : W < 1 / 2) :
    ∑ t ∈ Finset.Ico 1 r, (kk W (t : ℤ)) ^ 2 = (W - 2 * W ^ 2) - Tailk W r := by
  have hA := A1 W hW0 hW1
  have hs := A1sum W hW0 hW1
  have h0 : (kk W ((0 : ℕ) : ℤ)) ^ 2 = 4 * W ^ 2 := by
    have : ((0 : ℕ) : ℤ) = 0 := rfl
    rw [this, kk_zero]
    ring
  have h1 : (∑ i ∈ Finset.range r, (kk W ((i : ℕ) : ℤ)) ^ 2)
      = (kk W ((0 : ℕ) : ℤ)) ^ 2 + ∑ t ∈ Finset.Ico 1 r, (kk W ((t : ℕ) : ℤ)) ^ 2 := by
    have h := Finset.sum_eq_sum_Ico_succ_bot (f := fun i => (kk W ((i : ℕ) : ℤ)) ^ 2)
      (a := 0) (b := r) (by omega : 0 < r)
    have e : (0 + 1 : ℕ) = 1 := by omega
    rw [e] at h
    rw [Finset.range_eq_Ico]
    exact h
  have h2 : (∑ i ∈ Finset.range r, (kk W ((i : ℕ) : ℤ)) ^ 2)
      + (∑' i : ℕ, (kk W (((i + r : ℕ) : ℕ) : ℤ)) ^ 2)
      = ∑' t : ℕ, (kk W ((t : ℕ) : ℤ)) ^ 2 :=
    Summable.sum_add_tsum_nat_add r hs
  have hT : (∑' i : ℕ, (kk W (((i + r : ℕ) : ℕ) : ℤ)) ^ 2) = Tailk W r := rfl
  rw [h1, hT, hA, h0] at h2
  linarith

lemma Dtil_key (W : ℝ) (r : ℕ) (hr : 1 ≤ r) (hW0 : 0 < W) (hW1 : W < 1 / 2) :
    Dtil W ((r : ℕ) : ℤ) + (1 / Real.pi ^ 2) * Real.log ((r : ℕ) : ℝ)
      = -(1 / Real.pi ^ 2) *
          ((∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ))
        + (1 / Real.pi ^ 2) * (∑ t ∈ Finset.Ico 1 r, Real.cos (4 * Real.pi * W * t) / (t : ℝ))
        - 2 * ((r : ℕ) : ℝ) * Tailk W r := by
  have hD : Dtil W ((r : ℕ) : ℤ) = 2 * P2 W r - 2 * (W - 2 * W ^ 2) * ((r : ℕ) : ℝ) := by
    simp only [Dtil]
    rfl
  have hP2 : P2 W r = ((r : ℕ) : ℝ) * (∑ t ∈ Finset.Ico 1 r, (kk W (t : ℤ)) ^ 2)
      - ∑ t ∈ Finset.Ico 1 r, (((t : ℕ) : ℝ) * (kk W (t : ℤ)) ^ 2) := by
    have hpt : ∀ t ∈ Finset.Ico 1 r,
        (((r - t : ℕ) : ℝ) * (kk W (t : ℤ)) ^ 2)
          = ((r : ℕ) : ℝ) * (kk W (t : ℤ)) ^ 2 - ((t : ℕ) : ℝ) * (kk W (t : ℤ)) ^ 2 := by
      intro t ht
      have hlt : t ≤ r := by
        simp only [Finset.mem_Ico] at ht
        omega
      rw [Nat.cast_sub hlt]
      ring
    simp only [P2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hk := sum_k_sq_tail W r hr hW0 hW1
  have ht := sum_t_k_sq W r hr
  have step1 : Dtil W ((r : ℕ) : ℤ)
      = -2 * (((r : ℕ) : ℝ) * Tailk W r)
        - (1 / Real.pi ^ 2) *
          ((∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹)
            - ∑ t ∈ Finset.Ico 1 r, Real.cos (4 * Real.pi * W * t) / (t : ℝ)) := by
    rw [hD, hP2, hk, ht]
    field_simp
    ring
  rw [step1]
  field_simp
  ring

lemma analytic_bound (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) :
    ∀ r : ℕ, 1 ≤ r →
      |Dtil W ((r : ℕ) : ℤ) + (1 / Real.pi ^ 2) * Real.log ((r : ℕ) : ℝ)|
        ≤ (5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2 := by
  intro r hr
  rw [Dtil_key W r hr hW0 hW1]
  have h1 := harmonic_bound r hr
  have h2 := dirichlet_bound W hW0 hW1 r
  have h3 := tail_kk_le W r hr hW0 hW1
  have h5 : 0 < Real.sin (2 * Real.pi * W) := by
    have h6 : 0 < 2 * Real.pi * W ∧ 2 * Real.pi * W < Real.pi := by
      constructor <;> nlinarith [Real.pi_pos, hW0, hW1]
    exact Real.sin_pos_of_pos_of_lt_pi h6.1 h6.2
  have h6 : 0 < Real.pi ^ 2 := by positivity
  have hA : |(1 / Real.pi ^ 2) *
      ((∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ))| ≤ 1 / Real.pi ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 : ℝ) / Real.pi ^ 2)]
    have : |(∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ)| ≤ 1 := h1
    have h7 : 0 < Real.pi ^ 2 := by positivity
    have : (1 / Real.pi ^ 2) * |(∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ)|
        ≤ (1 / Real.pi ^ 2) * 1 := by
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    convert this using 1 <;> ring
  have hB : |(1 / Real.pi ^ 2) *
      (∑ t ∈ Finset.Ico 1 r, Real.cos (4 * Real.pi * W * t) / (t : ℝ))|
      ≤ (1 / Real.pi ^ 2) * (2 / Real.sin (2 * Real.pi * W)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 : ℝ) / Real.pi ^ 2)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hC : |2 * ((r : ℕ) : ℝ) * Tailk W r| ≤ 4 / Real.pi ^ 2 := by
    have h8 : 0 ≤ Tailk W r := tsum_nonneg (fun n => sq_nonneg _)
    have h9 : 0 ≤ 2 * ((r : ℕ) : ℝ) * Tailk W r :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg r)) h8
    rw [abs_of_nonneg h9]
    exact h3
  have htri : |(-(1 / Real.pi ^ 2) *
        ((∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ))
      + (1 / Real.pi ^ 2) * (∑ t ∈ Finset.Ico 1 r, Real.cos (4 * Real.pi * W * t) / (t : ℝ))
      - 2 * ((r : ℕ) : ℝ) * Tailk W r)|
      ≤ |(1 / Real.pi ^ 2) *
          ((∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ))|
        + |(1 / Real.pi ^ 2) * (∑ t ∈ Finset.Ico 1 r, Real.cos (4 * Real.pi * W * t) / (t : ℝ))|
        + |2 * ((r : ℕ) : ℝ) * Tailk W r| := by
    set X : ℝ := ((∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ)) with hX
    set Y : ℝ := (∑ t ∈ Finset.Ico 1 r, Real.cos (4 * Real.pi * W * t) / (t : ℝ)) with hY
    set Z : ℝ := 2 * ((r : ℕ) : ℝ) * Tailk W r with hZ
    rw [sub_eq_add_neg]
    have t1 := abs_add_le (-(1 / Real.pi ^ 2) * X + (1 / Real.pi ^ 2) * Y) (-Z)
    have t2 := abs_add_le (-(1 / Real.pi ^ 2) * X) ((1 / Real.pi ^ 2) * Y)
    have t3 : |(-(1 / Real.pi ^ 2)) * X| = |(1 / Real.pi ^ 2) * X| := by
      rw [neg_mul, abs_neg]
    rw [t3] at t2
    rw [abs_neg] at t1
    linarith
  calc |-(1 / Real.pi ^ 2) *
          ((∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ))
        + (1 / Real.pi ^ 2) * (∑ t ∈ Finset.Ico 1 r, Real.cos (4 * Real.pi * W * t) / (t : ℝ))
        - 2 * ((r : ℕ) : ℝ) * Tailk W r|
      ≤ |(1 / Real.pi ^ 2) *
          ((∑ t ∈ Finset.Ico 1 r, ((t : ℕ) : ℝ)⁻¹) - Real.log ((r : ℕ) : ℝ))|
        + |(1 / Real.pi ^ 2) * (∑ t ∈ Finset.Ico 1 r, Real.cos (4 * Real.pi * W * t) / (t : ℝ))|
        + |2 * ((r : ℕ) : ℝ) * Tailk W r| := htri
    _ ≤ 1 / Real.pi ^ 2 + (1 / Real.pi ^ 2) * (2 / Real.sin (2 * Real.pi * W))
        + 4 / Real.pi ^ 2 := by
        linarith [hA, hB, hC]
    _ = (5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2 := by
        have h9 : 0 < Real.pi ^ 2 := by positivity
        field_simp
        ring

lemma main_count (p : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p), B)
      ≤ B * (4 * ((p : ℕ) : ℝ) ^ 2) := by
  have h1 : ∀ j ∈ Finset.range (2 * p),
      (∑ l ∈ Finset.Ico (j + 1) (2 * p), B) ≤ ∑ l ∈ Finset.range (2 * p), B := by
    intro j hj
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hB)
    intro l hl
    simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢
    omega
  have h2 : (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.range (2 * p), B)
      = (((2 * p : ℕ) * (2 * p : ℕ) : ℕ) : ℝ) * B := by
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_range]
    push_cast
    ring
  have h3 : (((2 * p : ℕ) * (2 * p : ℕ) : ℕ) : ℝ) * B = B * (4 * ((p : ℕ) : ℝ) ^ 2) := by
    push_cast
    ring
  have h4 := Finset.sum_le_sum h1
  linarith

theorem main : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∃ C : ℝ, ∀ (p : ℕ) (x : ℕ → ℤ), 1 ≤ p → StrictMono x →
  let S : Finset ℤ := (Finset.Ico (x 0) (x (2 * p - 1))).filter
    (fun z => ∃ i ∈ Finset.range p, x (2 * i) ≤ z ∧ z < x (2 * i + 1))
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun a b => k ((a : ℤ) - (b : ℤ))
  |(A - A * A).trace - (1 / Real.pi ^ 2) * ∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
      (-(-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ)| ≤ C * p ^ 2 := by
  intro W hW0 hW1
  refine ⟨4 * (5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2, ?_⟩
  intro p x hp hx
  show |(matOf W (sFin p x) - matOf W (sFin p x) * matOf W (sFin p x)).trace
      - (1 / Real.pi ^ 2) * ∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
        (-(-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ)|
      ≤ 4 * (5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2 * p ^ 2
  have htr : (matOf W (sFin p x) - matOf W (sFin p x) * matOf W (sFin p x)).trace
      = QQ W p x := by
    rw [trace_matOf W (sFin p x), sFin_eq_uFin p x hx]
    rfl
  have hQR : QQ W p x = RR W p x := QQ_eq_RR W x p hx
  rw [htr, hQR]
  simp only [RR, gg]
  have key : ∀ j l, j ∈ Finset.range (2 * p) → l ∈ Finset.Ico (j + 1) (2 * p) →
      |Dtil W (x l - x j) + (1 / Real.pi ^ 2) * Real.log (((x l - x j : ℤ)) : ℝ)|
        ≤ (5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2 := by
    intro j l hj hl
    have hlt : j < l := by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj hl
      omega
    have hxj : x j < x l := hx hlt
    have hpos : (0 : ℤ) < x l - x j := by omega
    have hto : ((x l - x j : ℤ)) = (((x l - x j : ℤ).toNat : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (by omega)).symm
    have hr1 : 1 ≤ (x l - x j : ℤ).toNat := by omega
    have hb := analytic_bound W hW0 hW1 (x l - x j : ℤ).toNat hr1
    have e1 : Dtil W (x l - x j) = Dtil W ((((x l - x j : ℤ).toNat : ℕ) : ℤ)) := by
      rw [← hto]
    have e2 : Real.log (((x l - x j : ℤ)) : ℝ)
        = Real.log ((((x l - x j : ℤ).toNat : ℕ) : ℝ)) := by
      rw [hto]
      norm_cast
    rw [e1, e2]
    exact hb
  have hpair : ∀ j ∈ Finset.range (2 * p), ∀ l ∈ Finset.Ico (j + 1) (2 * p),
      |(-1 : ℝ) ^ (j + l) * (Dtil W (x l - x j)
          + (1 / Real.pi ^ 2) * Real.log (((x l - x j : ℤ)) : ℝ))|
        ≤ (5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2 := by
    intro j hj l hl
    have h1 : |(-1 : ℝ) ^ (j + l)| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_mul, h1, one_mul]
    exact key j l hj hl
  have habs : |∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
      ((-1 : ℝ) ^ (j + l) * (Dtil W (x l - x j)
        + (1 / Real.pi ^ 2) * Real.log (((x l - x j : ℤ)) : ℝ)))|
      ≤ ∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
          |((-1 : ℝ) ^ (j + l) * (Dtil W (x l - x j)
            + (1 / Real.pi ^ 2) * Real.log (((x l - x j : ℤ)) : ℝ)))| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => ?_))
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum : (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
      |((-1 : ℝ) ^ (j + l) * (Dtil W (x l - x j)
        + (1 / Real.pi ^ 2) * Real.log (((x l - x j : ℤ)) : ℝ)))|)
      ≤ ∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
          ((5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2) :=
    Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun l hl => hpair j hj l hl))
  have hB0 : 0 ≤ (5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2 := by
    have hs : 0 < Real.sin (2 * Real.pi * W) := by
      have h6 : 0 < 2 * Real.pi * W ∧ 2 * Real.pi * W < Real.pi := by
        constructor <;> nlinarith [Real.pi_pos, hW0, hW1]
      exact Real.sin_pos_of_pos_of_lt_pi h6.1 h6.2
    positivity
  have hcount := main_count p ((5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2) hB0
  have hX : (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
        ((-1 : ℝ) ^ (j + l) * (Dtil W (x l - x j)
          + (1 / Real.pi ^ 2) * Real.log (((x l - x j : ℤ)) : ℝ))))
      = ((∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
        ((-1 : ℝ) ^ (j + l) * Dtil W (x l - x j)))
      - (1 / Real.pi ^ 2) * (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
        ((-(-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ)))) := by
    have hstep : (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
        ((-(-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ)))
        = (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
          (-(((-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ)))) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    have hpw : (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
        ((-(-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ)))
        = -(∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
          (((-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ))) := by
      have h1 : (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
          (-(((-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ))))
          = (∑ j ∈ Finset.range (2 * p), -(∑ l ∈ Finset.Ico (j + 1) (2 * p),
            (((-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ)))) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_neg_distrib]
      rw [hstep, h1, Finset.sum_neg_distrib]
    rw [hpw]
    have hplus : ((∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
          ((-1 : ℝ) ^ (j + l) * Dtil W (x l - x j))))
        - (1 / Real.pi ^ 2) *
          (-(∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
            (((-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ))))
        = ((∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
            ((-1 : ℝ) ^ (j + l) * Dtil W (x l - x j))))
          + (1 / Real.pi ^ 2) *
            (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
              (((-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ))) := by
      ring
    rw [hplus]
    have hm : (1 / Real.pi ^ 2) *
        (∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
          (((-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ)))
        = ∑ j ∈ Finset.range (2 * p), ∑ l ∈ Finset.Ico (j + 1) (2 * p),
          ((1 / Real.pi ^ 2) * (((-1 : ℝ) ^ (j + l)) * Real.log (((x l - x j : ℤ)) : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
    rw [hm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [← hX]
  have h9 : ((5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2) * (4 * ((p : ℕ) : ℝ) ^ 2)
      = 4 * (5 + 2 / Real.sin (2 * Real.pi * W)) / Real.pi ^ 2 * ((p : ℕ) : ℝ) ^ 2 := by ring
  have hfin := le_trans (le_trans habs hsum) hcount
  rw [h9] at hfin
  exact hfin


end SphereLib.Internal.Interval.SeparatedIntegerProductBound
