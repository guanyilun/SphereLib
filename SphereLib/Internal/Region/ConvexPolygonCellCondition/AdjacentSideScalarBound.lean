import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_adj_aa_scalar of blueprint POLYCELLS2_pl_core_pc_adj -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideScalarBound

-- POLYCELLS2_pl_core_pc_adj_aa_scalar
-- Helpers reused (and re-checked) from work/POLYCELLS2_pl_core_pc_adj/core.lean.

theorem sin_t_ge (a t : ℝ) (ha : 0 ≤ a) (h1 : a ≤ t) (h2 : t ≤ Real.pi - a) : Real.sin a ≤ Real.sin t := by
  rcases le_total t (Real.pi / 2) with ht | ht
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht h1
  · have h4 : a ≤ Real.pi - t := by linarith
    have h5 : Real.pi - t ≤ Real.pi / 2 := by linarith
    have e : Real.sin t = Real.sin (Real.pi - t) := (Real.sin_pi_sub t).symm
    rw [e]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h5 h4

theorem key_alg (A B c m : ℝ) (hAB : A ^ 2 + B ^ 2 = 1) (hB : 0 < B) (hA1 : -1 < A)
    (hc : 0 < c) (hc_le : c ≤ 1) (hsq : c ^ 2 = (1 + A) / 2) (hmb : 1 + 1 / c ≤ m) :
    1 - A ≤ (1 - c / 2) * m * B := by
  have h1 : (1 + A) = 2 * c ^ 2 := by linarith
  have h2 : B ^ 2 = (1 - A) * (2 * c ^ 2) := by nlinarith
  have h3 : 1 - A ≤ 2 := by linarith
  have h4 : B ^ 2 ≤ (2 * c) ^ 2 := by nlinarith [sq_nonneg c]
  have h5 : B ≤ 2 * c := le_of_sq_le_sq h4 (by positivity)
  have h6 : (1 + (1:ℝ) / c) * c = c + 1 := by field_simp [ne_of_gt hc]
  have h7 : (c + 1) ≤ m * c := by
    have := mul_le_mul_of_nonneg_right hmb (le_of_lt hc)
    rw [h6] at this
    exact this
  have h8 : (1:ℝ) ≤ (1 - c / 2) * (c + 1) := by nlinarith
  have h9 : (1:ℝ) ≤ (1 - c / 2) * m * c := by nlinarith
  have h13 : B ^ 2 / (2 * c ^ 2) ≤ B / c := by
    have h14 : B ^ 2 ≤ 2 * c * B := by nlinarith
    have h15 : B ^ 2 / (2 * c ^ 2) ≤ (2 * c * B) / (2 * c ^ 2) :=
      div_le_div_of_nonneg_right h14 (by positivity)
    have h16 : (2 * c * B) / (2 * c ^ 2) = B / c := by
      rw [mul_assoc]; field_simp [ne_of_gt hc]
    rw [h16] at h15
    exact h15
  have h14 : 1 - A = B ^ 2 / (2 * c ^ 2) := by
    have e : B ^ 2 = (1 - A) * (1 + A) := by nlinarith
    rw [h1] at e
    have ne : (2 * c ^ 2) ≠ 0 := by nlinarith
    exact (eq_div_iff ne).mpr (by nlinarith)
  have h15 : B / c = 1 * (B / c) := by ring
  have h16 : 1 * (B / c) ≤ ((1 - c / 2) * m * c) * (B / c) :=
    mul_le_mul_of_nonneg_right h9 (div_nonneg (le_of_lt hB) (le_of_lt hc))
  have h17 : ((1 - c / 2) * m * c) * (B / c) = (1 - c / 2) * m * B := by
    field_simp [ne_of_gt hc]
    try ring
  calc 1 - A = B ^ 2 / (2 * c ^ 2) := h14
    _ ≤ B / c := h13
    _ = 1 * (B / c) := h15
    _ ≤ ((1 - c / 2) * m * c) * (B / c) := h16
    _ = (1 - c / 2) * m * B := h17

theorem assemble_scal (δ A B h t : ℝ) (hB : 0 < B) (hA3 : 0 ≤ 1 - A) (hcos : 0 < Real.cos h)
    (hsin : 0 < Real.sin t) (hmain : δ * (1 - A) ≤ Real.cos h * Real.sin t * B) (hh : |h| < δ) :
    0 < Real.cos h * Real.sin t * B - Real.sin h * (1 - A) := by
  by_cases hA : 1 - A = 0
  · have this : (0:ℝ) < Real.cos h * Real.sin t * B := mul_pos (mul_pos hcos hsin) hB
    have e : Real.sin h * (1 - A) = 0 := by rw [hA]; exact mul_zero _
    linarith
  · have hp : 0 < 1 - A := lt_of_le_of_ne hA3 (Ne.symm hA)
    have h2 : Real.sin h < δ := by
      have e1 : Real.sin h ≤ |Real.sin h| := le_abs_self _
      have e2 : |Real.sin h| ≤ |h| := Real.abs_sin_le_abs
      linarith
    have h3 : Real.sin h * (1 - A) < δ * (1 - A) := mul_lt_mul_of_pos_right h2 hp
    linarith

theorem core_scal (m A B c δ a h t : ℝ)
    (hm1 : (1:ℝ) ≤ m) (hAB : A ^ 2 + B ^ 2 = 1) (hB : 0 < B) (hδ : 0 < δ)
    (hc : c = Real.sqrt ((1 + A) / 2)) (hposc : 0 < c)
    (hmb : 1 + 1 / c ≤ m)
    (hδτ : δ < Real.sqrt ((c / 2) / (1 / 2 + m ^ 2 / 6)))
    (ha : a = m * δ) (ht1 : a ≤ t) (ht2 : t ≤ Real.pi - a) (hh : |h| < δ) :
    0 < Real.cos h * Real.sin t * B - Real.sin h * (1 - A) := by
  have hA1 : -1 < A := by nlinarith [sq_nonneg B]
  have hA2 : A < 1 := by nlinarith [sq_nonneg B]
  have hA3 : 0 ≤ 1 - A := by linarith
  have hX : (0:ℝ) < 1 / 2 + m ^ 2 / 6 := by positivity
  have hX0 : (0:ℝ) ≤ (c / 2) / (1 / 2 + m ^ 2 / 6) := by positivity
  have hδ2 : δ ^ 2 < (c / 2) / (1 / 2 + m ^ 2 / 6) := (Real.lt_sqrt (le_of_lt hδ)).mp hδτ
  have hδ2' : δ ^ 2 * (1 / 2 + m ^ 2 / 6) < c / 2 := (lt_div_iff₀ hX).mp hδ2
  have hId : δ ^ 2 * (1 / 2 + m ^ 2 / 6) = δ ^ 2 / 2 + a ^ 2 / 6 := by rw [ha]; ring
  have hδ3 : δ ^ 2 / 2 + a ^ 2 / 6 < c / 2 := by rw [← hId]; exact hδ2'
  have hc_le : c ≤ 1 := by
    have : (1 + A) / 2 ≤ 1 := by linarith
    rw [hc, Real.sqrt_le_one]; linarith
  have hsq : c ^ 2 = (1 + A) / 2 := by rw [hc, Real.sq_sqrt]; linarith
  have hδ1 : δ < 1 := by
    have : Real.sqrt ((c / 2) / (1 / 2 + m ^ 2 / 6)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact (div_le_one hX).mpr (by nlinarith)
    linarith
  have hz : (0:ℝ) < a := by nlinarith [hδ, ha]
  have hz0 : (0:ℝ) ≤ a := le_of_lt hz
  have ha2 : a ≤ Real.pi / 2 := by linarith
  have hsina : a - a ^ 3 / 6 ≤ Real.sin a := Real.sin_ge_sub_cube hz0
  have hmono : Real.sin a ≤ Real.sin t := sin_t_ge a t hz0 ht1 ht2
  have hcosh' : 0 < Real.cos h := by
    rw [← Real.cos_abs]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg h, Real.pi_pos], by linarith [Real.two_le_pi]⟩
  have hsint' : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · have : a < Real.pi := by linarith
      linarith
  have hc0 : (0:ℝ) ≤ Real.cos δ := by
    have h : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have hcosh : Real.cos δ ≤ Real.cos h := by
    rw [(Real.cos_abs h).symm]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg h)
      (by linarith [Real.two_le_pi]) (le_of_lt hh)
  have hkey : 1 - A ≤ (1 - c / 2) * m * B :=
    key_alg A B c m hAB hB hA1 hposc hc_le hsq hmb
  have hcostr : (1:ℝ) - c / 2 ≤ Real.cos δ * (1 - a ^ 2 / 6) := by
    have h1 : (1:ℝ) - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
    have h2 : (0:ℝ) ≤ 1 - a ^ 2 / 6 := by
      have : a ^ 2 / 6 < 1 / 2 := by linarith [sq_nonneg δ]
      linarith
    have h4 : (1 - δ ^ 2 / 2) * (1 - a ^ 2 / 6) ≤ Real.cos δ * (1 - a ^ 2 / 6) :=
      mul_le_mul_of_nonneg_right h1 h2
    have h5 : (1:ℝ) - c / 2 ≤ (1 - δ ^ 2 / 2) * (1 - a ^ 2 / 6) := by nlinarith
    exact le_trans h5 h4
  have hsina2 : a * (1 - a ^ 2 / 6) ≤ Real.sin a := by
    have e : a * (1 - a ^ 2 / 6) = a - a ^ 3 / 6 := by ring
    rw [e]; exact hsina
  have step1 : Real.cos h * Real.sin t * B ≥ Real.cos δ * Real.sin a * B := by
    have h1 : Real.cos δ * Real.sin a ≤ Real.cos h * Real.sin t := by
      have h2 : Real.cos δ * Real.sin a ≤ Real.cos h * Real.sin a :=
        mul_le_mul_of_nonneg_right hcosh (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hz (by linarith)))
      exact le_trans h2 (mul_le_mul_of_nonneg_left hmono (le_of_lt hcosh'))
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hB)
  have step2 : δ * (1 - A) ≤ Real.cos δ * Real.sin a * B := by
    have p1 : δ * (1 - A) ≤ δ * ((1 - c / 2) * m * B) := mul_le_mul_of_nonneg_left hkey (le_of_lt hδ)
    have p2 : δ * ((1 - c / 2) * m * B) = (1 - c / 2) * a * B := by rw [ha]; ring
    have p3 : (1 - c / 2) * a * B ≤ (Real.cos δ * (1 - a ^ 2 / 6)) * a * B := by
      have h := mul_le_mul_of_nonneg_right hcostr (mul_nonneg hz0 (le_of_lt hB))
      rw [← mul_assoc, ← mul_assoc] at h
      exact h
    have p4 : (Real.cos δ * (1 - a ^ 2 / 6)) * a * B = Real.cos δ * (a * (1 - a ^ 2 / 6)) * B := by ring
    have p5 : Real.cos δ * (a * (1 - a ^ 2 / 6)) * B ≤ Real.cos δ * Real.sin a * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsina2 hc0) (le_of_lt hB)
    calc δ * (1 - A) ≤ δ * ((1 - c / 2) * m * B) := p1
      _ = (1 - c / 2) * a * B := p2
      _ ≤ (Real.cos δ * (1 - a ^ 2 / 6)) * a * B := p3
      _ = Real.cos δ * (a * (1 - a ^ 2 / 6)) * B := p4
      _ ≤ Real.cos δ * Real.sin a * B := p5
  have hmain : δ * (1 - A) ≤ Real.cos h * Real.sin t * B := le_trans step2 step1
  exact assemble_scal δ A B h t hB hA3 hcosh' hsint' hmain hh

theorem main :
    ∀ (ε K : ℝ), 0 < ε → ε < Real.pi → 1 + Real.cos (ε / 2) ≤ (K - 1) * Real.cos (ε / 2) →
      ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ s h : ℝ, (K - 1) * δ ≤ s → s ≤ Real.pi - (K - 1) * δ → |h| < δ →
        0 < Real.cos h * Real.sin s * Real.sin ε - Real.sin h * (1 - Real.cos ε) := by
  intro ε K hε hεπ hK
  -- c = cos(ε/2) ∈ (0, 1]; m = K - 1 ≥ 1 + 1/c
  have hcpos : 0 < Real.cos (ε / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos]
    · linarith
  have hB : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε hεπ
  have hAB : Real.cos ε ^ 2 + Real.sin ε ^ 2 = 1 := Real.cos_sq_add_sin_sq ε
  have hhalf : Real.cos (ε / 2) = Real.sqrt ((1 + Real.cos ε) / 2) :=
    Real.cos_half (by linarith [Real.pi_pos]) (le_of_lt hεπ)
  have hmb : 1 + 1 / Real.cos (ε / 2) ≤ K - 1 := by
    have h1 : (1 + Real.cos (ε / 2)) / Real.cos (ε / 2) ≤ K - 1 :=
      (div_le_iff₀ hcpos).mpr hK
    have h2 : 1 + 1 / Real.cos (ε / 2) = (1 + Real.cos (ε / 2)) / Real.cos (ε / 2) := by
      field_simp
      linarith
    linarith
  have hm1 : (1:ℝ) ≤ K - 1 := by
    have h1 : 0 < 1 / Real.cos (ε / 2) := by positivity
    linarith
  have hden : 0 < 1 / 2 + (K - 1) ^ 2 / 6 := by positivity
  have hq : 0 < (Real.cos (ε / 2) / 2) / (1 / 2 + (K - 1) ^ 2 / 6) := by positivity
  refine ⟨Real.sqrt ((Real.cos (ε / 2) / 2) / (1 / 2 + (K - 1) ^ 2 / 6)), ?_, ?_⟩
  · exact Real.sqrt_pos.mpr hq
  · intro δ hδ0 hδτ s h hs1 hs2 hh
    exact core_scal (K - 1) (Real.cos ε) (Real.sin ε) (Real.cos (ε / 2)) δ ((K - 1) * δ) h s
      hm1 hAB hB hδ0 hhalf hcpos hmb hδτ rfl hs1 hs2 hh


end SphereLib.Internal.Region.ConvexPolygonCellCondition.AdjacentSideScalarBound
