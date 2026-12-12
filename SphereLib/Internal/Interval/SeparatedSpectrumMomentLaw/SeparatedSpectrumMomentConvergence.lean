import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.SeparatedSpectrumMomentSplit
import SphereLib.Internal.Interval.EdgeKernelComparison

/-! leaf GAPMOM_whole of blueprint GAPMOM -/

namespace SphereLib.Internal.Interval.SeparatedSpectrumMomentLaw.SeparatedSpectrumMomentConvergence

-- GAPMOM_whole: |tr((A - A*A)^n) / log N - 2 * p * symMomentConstant n| <= eta eventually.
-- Strategy: GAPSPLIT (discrete -> edge Hankel) + EDGECMP (edge Hankel -> model moments)
-- + SphereLib.Slepian.modelLaw (model moments / log R -> symMomentConstant n).

lemma gapmom_cast_pred (m : ℕ) (hm : 1 ≤ m) : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
  cases m with
  | zero => exact absurd hm (by norm_num)
  | succ k => simp

lemma gapmom_abs3 (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| := by
  calc |x + y + z| ≤ |x + y| + |z| := abs_add_le (x + y) z
    _ ≤ |x| + |y| + |z| := add_le_add_left (abs_add_le x y) _

lemma gapmom_abs_two_mul (x : ℝ) (p : ℕ) : |(2 * p : ℝ) * x| = 2 * p * |x| := by
  have h : (0 : ℝ) ≤ 2 * p := by positivity
  rw [abs_mul, abs_of_nonneg h]

lemma gapmom_split (T M mm sc : ℝ) (p : ℕ) (L : ℝ) :
    T - 2 * p * sc * L = (T - 2 * p * M) + 2 * p * (M - mm) + 2 * p * (mm - sc * L) := by
  ring

lemma gapmom_model_step (mm sc L L' ε C0 : ℝ) (hε : 0 < ε) (_hC0 : 0 ≤ C0)
    (hdiff : |L' - L| ≤ C0) (hL' : |L'| ≤ L + C0) (hne : L' ≠ 0)
    (hmm : |mm / L' - sc| ≤ ε) :
    |mm - sc * L| ≤ ε * L + (ε * C0 + |sc| * C0) := by
  have key : mm - sc * L = L' * (mm / L' - sc) + sc * (L' - L) := by
    rw [mul_sub, mul_div_cancel₀ mm hne]
    ring
  calc |mm - sc * L| = |L' * (mm / L' - sc) + sc * (L' - L)| := by rw [key]
    _ ≤ |L' * (mm / L' - sc)| + |sc * (L' - L)| := abs_add_le _ _
    _ ≤ |L'| * ε + |sc| * |L' - L| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hmm (abs_nonneg _)) (le_of_eq rfl)
    _ ≤ |L'| * ε + |sc| * C0 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) (|L'| * ε)
    _ ≤ (L + C0) * ε + |sc| * C0 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hL' (le_of_lt hε)) (|sc| * C0)
    _ = ε * L + (ε * C0 + |sc| * C0) := by ring

lemma gapmom_floor_bounds (c : ℝ) (hc : 0 < c) (N : ℕ) (h4 : 4 ≤ c * (N : ℝ)) :
    4 ≤ ⌊c * (N : ℝ)⌋₊ ∧ 1 ≤ (⌊c * (N : ℝ)⌋₊ - 1) ∧
      c * (N : ℝ) / 2 ≤ ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) ∧
      ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) ≤ c * (N : ℝ) := by
  have hNn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hle : (⌊c * (N : ℝ)⌋₊ : ℝ) ≤ c * (N : ℝ) := Nat.floor_le (mul_nonneg (le_of_lt hc) hNn)
  have hlt : c * (N : ℝ) - 1 < (⌊c * (N : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor (c * (N : ℝ))
  have hfl : 4 ≤ ⌊c * (N : ℝ)⌋₊ := by
    have : (3 : ℝ) < (⌊c * (N : ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast this
  have hsub : ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) = (⌊c * (N : ℝ)⌋₊ : ℝ) - 1 :=
    gapmom_cast_pred _ (by linarith)
  refine ⟨hfl, ?_, ?_, ?_⟩
  · omega
  · rw [hsub]; linarith
  · rw [hsub]; linarith

lemma gapmom_log_bounds (W c : ℝ) (hW : 0 < W) (hc : 0 < c) (N : ℕ) (h4 : 4 ≤ c * (N : ℝ)) :
    |Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ)) - Real.log (N : ℝ)| ≤
      max |Real.log (Real.pi * W * c)| |Real.log (2 * Real.pi * W * c)| ∧
    |Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ))| ≤
      Real.log (N : ℝ) + max |Real.log (Real.pi * W * c)| |Real.log (2 * Real.pi * W * c)| := by
  obtain ⟨_, h1h, hlo, hhi⟩ := gapmom_floor_bounds c hc N h4
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at h4
    exact absurd h4 (by norm_num)
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hNnonneg : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hprod : 0 < 2 * Real.pi * W := by positivity
  have hratio : 0 < 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
  have hpc : 0 < Real.pi * W * c := by positivity
  have hrl' : Real.pi * W * c * (N : ℝ) ≤ 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
    have hA : (2 * Real.pi * W) * (c * (N : ℝ) / 2) = Real.pi * W * c * (N : ℝ) := by ring
    have := mul_le_mul_of_nonneg_left hlo (le_of_lt hprod)
    rw [hA] at this
    exact this
  have hru' : 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) ≤ 2 * Real.pi * W * c * (N : ℝ) := by
    have hA : 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ)
        = (2 * Real.pi * W) * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by ring
    have hB : (2 * Real.pi * W) * (c * (N : ℝ)) = 2 * Real.pi * W * c * (N : ℝ) := by ring
    have := mul_le_mul_of_nonneg_left hhi (le_of_lt hprod)
    rw [hA, hB] at this
    exact this
  have hrl : Real.pi * W * c ≤ 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ) :=
    (le_div_iff₀ hNpos).mpr (by simpa using hrl')
  have hru : 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 * Real.pi * W * c :=
    (div_le_iff₀ hNpos).mpr (by simpa using hru')
  have hlogdiv : Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ)) - Real.log (N : ℝ)
      = Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ)) := by
    rw [Real.log_div (by positivity) (by exact_mod_cast hNne)]
  have hlogle : Real.log (Real.pi * W * c) ≤
      Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ)) :=
    Real.log_le_log hpc hrl
  have hlogge : Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ)) ≤
      Real.log (2 * Real.pi * W * c) :=
    Real.log_le_log hratio hru
  have hmid : |Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ))| ≤
      max |Real.log (Real.pi * W * c)| |Real.log (2 * Real.pi * W * c)| := by
    have h1 : Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ))
        ≤ max |Real.log (Real.pi * W * c)| |Real.log (2 * Real.pi * W * c)| := by
      have : Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ))
          ≤ |Real.log (2 * Real.pi * W * c)| := le_trans hlogge (le_abs_self _)
      exact le_trans this (le_max_right _ _)
    have h2 : -(max |Real.log (Real.pi * W * c)| |Real.log (2 * Real.pi * W * c)|)
        ≤ Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (N : ℝ)) := by
      have h2a : -|Real.log (Real.pi * W * c)| ≤ Real.log (Real.pi * W * c) := neg_abs_le _
      have h2b : -(max |Real.log (Real.pi * W * c)| |Real.log (2 * Real.pi * W * c)|)
          ≤ -|Real.log (Real.pi * W * c)| := by
        have : |Real.log (Real.pi * W * c)|
            ≤ max |Real.log (Real.pi * W * c)| |Real.log (2 * Real.pi * W * c)| := le_max_left _ _
        linarith
      linarith
    exact abs_le.mpr ⟨h2, h1⟩
  refine ⟨?_, ?_⟩
  · rw [hlogdiv]
    exact hmid
  · have htri : |Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ))| ≤
        |Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ)) - Real.log (N : ℝ)|
          + |Real.log (N : ℝ)| := by
      have := abs_add_le (Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ))
        - Real.log (N : ℝ)) (Real.log (N : ℝ))
      rw [sub_add_cancel] at this
      exact this
    have hNabs : |Real.log (N : ℝ)| = Real.log (N : ℝ) := abs_of_nonneg hNnonneg
    rw [hNabs, hlogdiv] at htri
    linarith

lemma gapmom_exists_N0 (c : ℝ) (hc : 0 < c) (D : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      2 ≤ N ∧ 4 ≤ c * (N : ℝ) ∧ D ≤ ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
  refine ⟨max 2 (max ⌈4 / c⌉₊ (max ⌈2 * D / c⌉₊ 1)), ?_⟩
  intro N hN
  have h2N : 2 ≤ N := by omega
  have h1 : ⌈4 / c⌉₊ ≤ N := by omega
  have h2 : ⌈2 * D / c⌉₊ ≤ N := by omega
  have hcN : 4 ≤ c * (N : ℝ) := by
    have h := Nat.le_ceil (4 / c)
    have h' : (⌈4 / c⌉₊ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h1
    have hle : 4 / c ≤ (N : ℝ) := le_trans h h'
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hc)
    have he : c * (4 / c) = 4 := by field_simp
    rw [he] at this
    exact this
  have hDN : D ≤ ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
    obtain ⟨_, _, hlo, _⟩ := gapmom_floor_bounds c hc N hcN
    have h := Nat.le_ceil (2 * D / c)
    have h' : (⌈2 * D / c⌉₊ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2
    have hle : 2 * D / c ≤ (N : ℝ) := le_trans h h'
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hc)
    have he : c * (2 * D / c) = 2 * D := by field_simp
    rw [he] at this
    have : D ≤ c * (N : ℝ) / 2 := by linarith
    linarith
  exact ⟨h2N, hcN, hDN⟩

lemma gapmom_finish (T M mm : ℕ → ℝ) (sc : ℝ) (p : ℕ) (η K : ℝ)
    (hη : 0 < η) (hp : 0 < p) (hK : 0 ≤ K)
    (h1 : ∀ᶠ N : ℕ in Filter.atTop, |T N - 2 * p * M N| ≤ (η / 4) * Real.log N)
    (h2 : ∀ᶠ N : ℕ in Filter.atTop, |M N - mm N| ≤ (η / (8 * p)) * Real.log N)
    (h3 : ∀ᶠ N : ℕ in Filter.atTop,
      |mm N - sc * Real.log N| ≤ (η / (8 * p)) * Real.log N + K) :
    ∀ᶠ N : ℕ in Filter.atTop, |T N / Real.log N - 2 * p * sc| ≤ η := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have htwo : (0 : ℝ) ≤ 2 * p := by positivity
  have h8p : (0 : ℝ) < 8 * p := by positivity
  have h48 : (0 : ℝ) ≤ 4 := by norm_num
  rw [Filter.eventually_atTop] at h1 h2 h3 ⊢
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  obtain ⟨N3, h3⟩ := h3
  have hK4 : 0 ≤ 8 * (p : ℝ) * K / η := div_nonneg (mul_nonneg (le_of_lt h8p) hK) (le_of_lt hη)
  obtain ⟨N4, h4⟩ : ∃ N4 : ℕ, ∀ N : ℕ, N4 ≤ N → 8 * (p : ℝ) * K / η ≤ Real.log (N : ℝ) := by
    refine ⟨⌈Real.exp (8 * (p : ℝ) * K / η)⌉₊, ?_⟩
    intro N hN
    have he : Real.exp (8 * (p : ℝ) * K / η) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN)
    have := Real.log_le_log (Real.exp_pos _) he
    rwa [Real.log_exp] at this
  refine ⟨max 2 (max N1 (max N2 (max N3 N4))), ?_⟩
  intro N hN
  have h2N : 2 ≤ N := by omega
  have hN1 : N1 ≤ N := by omega
  have hN2 : N2 ≤ N := by omega
  have hN3 : N3 ≤ N := by omega
  have hN4 : N4 ≤ N := by omega
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < N))
  have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog
  have hb1 := h1 N hN1
  have hb2 := h2 N hN2
  have hb3 := h3 N hN3
  have A1 : |T N - 2 * p * M N| ≤ (η * Real.log N) / 4 := by
    have e : (η / 4) * Real.log N = (η * Real.log N) / 4 := by ring
    rwa [e] at hb1
  have A2 : 2 * p * |M N - mm N| ≤ (η * Real.log N) / 4 := by
    have e : 2 * (p : ℝ) * ((η / (8 * p)) * Real.log N) = (η * Real.log N) / 4 := by
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left hb2 htwo
    rwa [e] at this
  have A3 : 2 * p * |mm N - sc * Real.log N| ≤ (η * Real.log N) / 4 + 2 * p * K := by
    have e : 2 * (p : ℝ) * ((η / (8 * p)) * Real.log N + K)
        = (η * Real.log N) / 4 + 2 * p * K := by
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left hb3 htwo
    rwa [e] at this
  have A4 : 2 * p * K ≤ (η * Real.log N) / 4 := by
    have h4' : 8 * (p : ℝ) * K ≤ Real.log N * η := (div_le_iff₀ hη).mp (h4 N hN4)
    nlinarith
  have htri : |T N - 2 * p * sc * Real.log N|
      ≤ |T N - 2 * p * M N| + 2 * p * |M N - mm N| + 2 * p * |mm N - sc * Real.log N| := by
    calc |T N - 2 * p * sc * Real.log N|
        = |(T N - 2 * p * M N) + 2 * p * (M N - mm N) + 2 * p * (mm N - sc * Real.log N)| := by
            rw [gapmom_split]
      _ ≤ |T N - 2 * p * M N| + |2 * p * (M N - mm N)| + |2 * p * (mm N - sc * Real.log N)| :=
            gapmom_abs3 _ _ _
      _ = |T N - 2 * p * M N| + 2 * p * |M N - mm N| + 2 * p * |mm N - sc * Real.log N| := by
            rw [gapmom_abs_two_mul, gapmom_abs_two_mul]
  have hbound : |T N - 2 * p * sc * Real.log N| ≤ η * Real.log N := by
    have h4N : 8 * (p : ℝ) * K / η ≤ Real.log N := h4 N hN4
    have h4' : 8 * (p : ℝ) * K ≤ Real.log N * η := (div_le_iff₀ hη).mp h4N
    nlinarith [A1, A2, A3, A4]
  have hsplit : T N / Real.log N - 2 * p * sc = (T N - 2 * p * sc * Real.log N) / Real.log N := by
    field_simp [hne]
  rw [hsplit, abs_div, abs_of_pos hlog, div_le_iff₀ hlog]
  exact hbound


noncomputable def gmK (W : ℝ) : ℤ → ℝ := fun d => if d = 0 then 2 * W else
  Real.sin (2 * Real.pi * W * d) / (Real.pi * d)

noncomputable def gmH (W : ℝ) (h : ℕ) : Matrix (Fin h) (Fin h) ℝ := fun u v => gmK W ((u : ℤ) + (v : ℤ) + 1)

noncomputable def gmTraceH (W : ℝ) (h n : ℕ) : ℝ := ((gmH W h * (gmH W h).transpose) ^ n).trace

noncomputable def gmMm (W : ℝ) (h n : ℕ) : ℝ :=
  SphereLib.Slepian.modelMoment n (2 * Real.pi * W * h) (2 * Real.pi * W * h)

noncomputable def gmTraceA {p : ℕ} (W : ℝ) (a b : Fin p → ℝ) (n N : ℕ) : ℝ :=
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := gmK W
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  ((A - A * A) ^ n).trace

theorem main :
  ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ (p : ℕ) (a b : Fin p → ℝ) (c : ℝ), 1 ≤ p → 0 < c →
  (∀ i, 0 ≤ a i) → (∀ i, b i ≤ 1) →
  (∀ i, 2 * c ≤ b i - a i) → (∀ i j, i < j → 2 * c ≤ a j - b i) →
  ∀ n : ℕ, 1 ≤ n → ∀ η > 0, ∀ᶠ N : ℕ in Filter.atTop,
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) N).filter (fun z => ∃ i, a i * N ≤ z ∧ (z : ℝ) < b i * N)
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let A : Matrix S S ℝ := fun x y => k ((x : ℤ) - (y : ℤ))
  |((A - A * A) ^ n).trace / Real.log N - 2 * p * SphereLib.Slepian.symMomentConstant n| ≤ η := by
  intro W hW0 hW1 p a b c hp hc ha hb hw hg n hn η hη
  have hp0 : 0 < p := by omega
  have i0 : Fin p := ⟨0, hp0⟩
  have hc_half : c ≤ 1 / 2 := by
    have h1 := hw i0
    have h2 := ha i0
    have h3 := hb i0
    linarith
  have hc_le1 : c ≤ 1 := by linarith
  -- abbreviations
  set sc : ℝ := SphereLib.Slepian.symMomentConstant n with hsc
  set C0 : ℝ := max |Real.log (Real.pi * W * c)| |Real.log (2 * Real.pi * W * c)| with hC0
  set K : ℝ := (η / (8 * p)) * C0 + |sc| * C0 with hKdef
  have hK : 0 ≤ K := by
    rw [hKdef, hC0]
    have h1 : (0 : ℝ) ≤ η / (8 * p) := by positivity
    have h2 : (0 : ℝ) ≤ C0 := le_trans (abs_nonneg _) (le_max_left _ _)
    positivity
  -- input 1: GAPSPLIT
  have hgs : ∀ᶠ N : ℕ in Filter.atTop,
      |gmTraceA W a b n N - 2 * p * gmTraceH W (⌊c * (N : ℝ)⌋₊ - 1) n| ≤ (η / 4) * Real.log N :=
    SphereLib.Internal.Interval.SeparatedSpectrumMomentSplit.main W hW0 hW1 p a b c hp hc ha hb hw hg n hn
      (η / 4) (by positivity)
  -- input 2: EDGECMP
  obtain ⟨Re0, hRe⟩ := SphereLib.Internal.Interval.EdgeKernelComparison.main W hW0 hW1 n hn 1
    (by norm_num) (η / (8 * p)) (by positivity)
  -- input 3: modelLaw
  obtain ⟨Rm0, hRm⟩ := SphereLib.Slepian.modelLaw n hn 1 (by norm_num) (η / (8 * p)) (by positivity)
  -- common threshold
  set D : ℝ := max Re0 (max (Rm0 / (2 * Real.pi * W)) (1 / (2 * Real.pi * W) + 1)) with hD
  obtain ⟨N0, hN0⟩ := gapmom_exists_N0 c hc D
  -- step 2: edge Hankel trace vs model moments
  have hE : ∀ᶠ N : ℕ in Filter.atTop,
      |gmTraceH W (⌊c * (N : ℝ)⌋₊ - 1) n - gmMm W (⌊c * (N : ℝ)⌋₊ - 1) n|
        ≤ (η / (8 * p)) * Real.log N := by
    rw [Filter.eventually_atTop]
    refine ⟨N0, ?_⟩
    intro N hN
    obtain ⟨_, h4c, hDh⟩ := hN0 N hN
    have hfb := gapmom_floor_bounds c hc N h4c
    obtain ⟨_, h1h, _, hhi⟩ := hfb
    have hRe_le : Re0 ≤ ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) :=
      le_trans (le_max_left Re0 _) hDh
    have hed := hRe ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) hRe_le (⌊c * (N : ℝ)⌋₊ - 1)
      (⌊c * (N : ℝ)⌋₊ - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hed' : |gmTraceH W (⌊c * (N : ℝ)⌋₊ - 1) n - gmMm W (⌊c * (N : ℝ)⌋₊ - 1) n|
        ≤ (η / (8 * p)) * Real.log ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := hed
    have hleNN : ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have h1 : (⌊c * (N : ℝ)⌋₊ - 1) ≤ ⌊c * (N : ℝ)⌋₊ := Nat.sub_le _ _
      have h2 : ⌊c * (N : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le (by
        have : c * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hc_le1 (Nat.cast_nonneg N)
        simpa using this)
      exact Nat.cast_le.mpr (le_trans h1 h2)
    have hlogle : Real.log ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast h1h) hleNN
    have hmul : (η / (8 * p)) * Real.log ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ)
        ≤ (η / (8 * p)) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlogle (by positivity)
    exact le_trans hed' hmul
  -- step 3: model moments vs symMomentConstant
  have hM : ∀ᶠ N : ℕ in Filter.atTop,
      |gmMm W (⌊c * (N : ℝ)⌋₊ - 1) n - sc * Real.log N| ≤ (η / (8 * p)) * Real.log N + K := by
    rw [Filter.eventually_atTop]
    refine ⟨N0, ?_⟩
    intro N hN
    obtain ⟨_, h4c, hDh⟩ := hN0 N hN
    have hfb := gapmom_floor_bounds c hc N h4c
    obtain ⟨_, h1h, _, _⟩ := hfb
    have hRm_le : Rm0 ≤ 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
      have h1 : Rm0 / (2 * Real.pi * W) ≤ D := le_trans (le_max_left _ _) (le_max_right Re0 _)
      have h2 : D ≤ ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := hDh
      have h3 : 2 * Real.pi * W * (Rm0 / (2 * Real.pi * W))
          ≤ 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
      have h4 : 2 * Real.pi * W * (Rm0 / (2 * Real.pi * W)) = Rm0 := by field_simp
      rw [h4] at h3
      exact h3
    have hone : 1 < 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
      have h1 : 1 / (2 * Real.pi * W) + 1 ≤ D := le_trans (le_max_right _ _) (le_max_right Re0 _)
      have h2 : D ≤ ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) := hDh
      have h3 : 2 * Real.pi * W * (1 / (2 * Real.pi * W) + 1)
          ≤ 2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
      have h4 : 2 * Real.pi * W * (1 / (2 * Real.pi * W) + 1) = 1 + 2 * Real.pi * W := by field_simp
      rw [h4] at h3
      have hpos : (0 : ℝ) < 2 * Real.pi * W := by positivity
      have h5 : (1 : ℝ) < 1 + 2 * Real.pi * W := by linarith
      linarith
    have hml := hRm (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ)) hRm_le
      (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ))
      (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hml' : |gmMm W (⌊c * (N : ℝ)⌋₊ - 1) n
          / Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ)) - sc| ≤ η / (8 * p) := hml
    obtain ⟨hdiff, hL'⟩ := gapmom_log_bounds W c hW0 hc N h4c
    have hne : Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < Real.log (2 * Real.pi * W * ((⌊c * (N : ℝ)⌋₊ - 1 : ℕ) : ℝ)) :=
        Real.log_pos hone
      exact ne_of_gt this
    exact gapmom_model_step _ _ _ _ _ _ (by positivity) (by positivity) hdiff hL' hne hml'
  -- assemble
  exact gapmom_finish (fun N => gmTraceA W a b n N)
    (fun N => gmTraceH W (⌊c * (N : ℝ)⌋₊ - 1) n)
    (fun N => gmMm W (⌊c * (N : ℝ)⌋₊ - 1) n) sc p η K hη hp0 hK hgs hE hM


end SphereLib.Internal.Interval.SeparatedSpectrumMomentLaw.SeparatedSpectrumMomentConvergence
