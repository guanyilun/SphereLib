import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
import SphereLib.Internal.Service.lean_service.CAPSLIVER_whole
import SphereLib.Internal.Service.lean_service.HEMICELLS_whole
import SphereLib.Internal.Service.lean_service.SPHROT_whole
import SphereLib.Internal.Service.lean_service.ROTCAP_whole
import SphereLib.Internal.Service.lean_service.ROTCELLS_whole
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_mask of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_mask


theorem m_ts_zero (θ φ : ℝ) : (SphereLib.Slepian.toSphere θ φ) 0 = Real.sin θ * Real.cos φ := by
  simp [SphereLib.Slepian.toSphere]

theorem m_ts_one (θ φ : ℝ) : (SphereLib.Slepian.toSphere θ φ) 1 = Real.sin θ * Real.sin φ := by
  simp [SphereLib.Slepian.toSphere]

theorem m_ts_two (θ φ : ℝ) : (SphereLib.Slepian.toSphere θ φ) 2 = Real.cos θ := by
  simp [SphereLib.Slepian.toSphere]

theorem m_ts_unit (θ φ : ℝ) :
    (SphereLib.Slepian.toSphere θ φ) ⬝ᵥ (SphereLib.Slepian.toSphere θ φ) = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, m_ts_zero, m_ts_one, m_ts_two]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]

noncomputable def m_wall (s : ℝ) (y : Fin 3 → ℝ) : ℝ := Real.sin s * y 0 + Real.cos s * y 1

theorem m_wall_ts (s θ φ : ℝ) :
    m_wall s (SphereLib.Slepian.toSphere θ φ) = Real.sin θ * Real.sin (φ + s) := by
  simp only [m_wall, m_ts_zero, m_ts_one, Real.sin_add]
  ring

theorem m_wall_le (s : ℝ) (y : Fin 3 → ℝ) (hy : y ⬝ᵥ y = 1) :
    |m_wall s y| ≤ 1 := by
  have hsum : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by
    have := hy
    simpa [dotProduct, Fin.sum_univ_three] using this
  have key : (Real.sin s * y 0 + Real.cos s * y 1) ^ 2 ≤ 1 := by
    have hcs : (Real.sin s * y 0 + Real.cos s * y 1) ^ 2 ≤
        (Real.sin s ^ 2 + Real.cos s ^ 2) * (y 0 ^ 2 + y 1 ^ 2) :=
      by nlinarith [sq_nonneg (Real.sin s * y 1 - Real.cos s * y 0)]
    nlinarith [Real.sin_sq_add_cos_sq s, hsum, sq_nonneg (y 2), sq_nonneg (y 0), sq_nonneg (y 1)]
  have key' : (m_wall s y) ^ 2 ≤ 1 := by simpa [m_wall] using key
  rw [abs_le]
  constructor <;> nlinarith [sq_abs (m_wall s y)]

noncomputable def m_ref (δ : ℝ) (y : Fin 3 → ℝ) : Prop :=
  y ∈ SphereLib.Slepian.refCell δ 1 ∪ SphereLib.Slepian.refCell δ (-1)

theorem m_wall_wedge (δ : ℝ) (y : Fin 3 → ℝ) (hd0 : 0 < δ) (hd1 : δ < Real.pi) :
    (m_wall (δ / 2) y > 0 ∧ m_wall (-(δ / 2)) y < 0) ↔
      (|y 1| < y 0 * Real.tan (δ / 2) ∧ 0 < y 0) := by
  have hc : 0 < Real.cos (δ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have ht : Real.tan (δ / 2) = Real.sin (δ / 2) / Real.cos (δ / 2) := Real.tan_eq_sin_div_cos _
  constructor
  · intro h
    have hA : Real.sin (δ / 2) * y 0 + Real.cos (δ / 2) * y 1 > 0 := by
      simpa [m_wall, Real.sin_neg, Real.cos_neg] using h.1
    have hB : -Real.sin (δ / 2) * y 0 + Real.cos (δ / 2) * y 1 < 0 := by
      simpa [m_wall, Real.sin_neg, Real.cos_neg] using h.2
    have e1 : Real.cos (δ / 2) * y 1 < Real.sin (δ / 2) * y 0 := by nlinarith
    have e2 : Real.cos (δ / 2) * y 1 > -Real.sin (δ / 2) * y 0 := by nlinarith
    have pos : 0 < y 0 := by
      by_contra hcon
      have hcon' : y 0 ≤ 0 := le_of_not_gt hcon
      nlinarith
    have i1 : y 1 < y 0 * (Real.sin (δ / 2) / Real.cos (δ / 2)) := by
      have h' : y 1 * Real.cos (δ / 2) < y 0 * Real.sin (δ / 2) := by nlinarith
      have h'' := (lt_div_iff₀ hc).2 h'
      rwa [mul_div_assoc] at h''
    have i2 : -y 1 < y 0 * (Real.sin (δ / 2) / Real.cos (δ / 2)) := by
      have h' : -y 1 * Real.cos (δ / 2) < y 0 * Real.sin (δ / 2) := by nlinarith
      have h'' := (lt_div_iff₀ hc).2 h'
      rwa [mul_div_assoc] at h''
    rw [ht]
    exact ⟨by rw [abs_lt]; constructor <;> nlinarith, pos⟩
  · intro h
    have pos : 0 < y 0 := h.2
    rw [ht] at h
    have i1 : Real.cos (δ / 2) * y 1 < y 0 * Real.sin (δ / 2) := by
      have hlt := (abs_lt.mp h.1).2
      have hlt' : y 1 < y 0 * Real.sin (δ / 2) / Real.cos (δ / 2) := by rwa [← mul_div_assoc] at hlt
      have h'' := (lt_div_iff₀ hc).1 hlt'
      nlinarith
    have i2 : -Real.cos (δ / 2) * y 1 < y 0 * Real.sin (δ / 2) := by
      have hlt := (abs_lt.mp h.1).1
      have hlt' : -y 1 < y 0 * Real.sin (δ / 2) / Real.cos (δ / 2) := by
        rw [← mul_div_assoc] at hlt
        linarith
      have h'' := (lt_div_iff₀ hc).1 hlt'
      nlinarith
    constructor
    · show m_wall (δ / 2) y > 0
      simp only [m_wall]
      nlinarith
    · show m_wall (-(δ / 2)) y < 0
      simp only [m_wall, Real.sin_neg, Real.cos_neg]
      nlinarith

theorem m_abs_split (y : Fin 3 → ℝ) (d' : ℝ) :
    (0 < |y 2| ∧ |y 2| < d') ↔
      ((0 < y 2 ∧ y 2 < d') ∨ (0 < -y 2 ∧ -y 2 < d')) := by
  constructor
  · intro h
    rcases le_total (y 2) 0 with hh | hh
    · exact Or.inr ⟨by linarith [abs_of_nonpos hh], by linarith [abs_of_nonpos hh]⟩
    · exact Or.inl ⟨by linarith [abs_of_nonneg hh], by linarith [abs_of_nonneg hh]⟩
  · intro h
    rcases h with hh | hh
    · exact ⟨by linarith [abs_of_nonneg hh.1.le], by linarith [abs_of_nonneg hh.1.le]⟩
    · have hy2 : y 2 ≤ 0 := by linarith
      exact ⟨by linarith [abs_of_nonpos hy2], by linarith [abs_of_nonpos hy2]⟩

theorem m_ref_iff (δ : ℝ) (y : Fin 3 → ℝ) (hd0 : 0 < δ) (hd1 : δ < Real.pi / 2) :
    m_ref δ y ↔
      (m_wall (δ / 2) y > 0 ∧ m_wall (-(δ / 2)) y < 0) ∧ 0 < |y 2| ∧ |y 2| < Real.sin δ := by
  have h1 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_ref δ 1 y hd0 hd1 (Or.inl rfl)
  have h2 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_ref δ (-1) y hd0 hd1 (Or.inr rfl)
  have hw := m_wall_wedge δ y hd0 (by linarith [Real.pi_pos])
  have ha := m_abs_split y (Real.sin δ)
  rw [m_ref, Set.mem_union, h1, h2, hw, ha]
  simp only [mul_one, neg_mul, one_mul]
  constructor
  · intro h
    rcases h with ⟨hP, h0, ha1, hb1⟩ | ⟨hP, h0, ha1, hb1⟩
    · exact And.intro ⟨hP, h0⟩ (Or.inl ⟨ha1, hb1⟩)
    · exact And.intro ⟨hP, h0⟩ (Or.inr ⟨ha1, hb1⟩)
  · intro h
    rcases h with ⟨⟨hP, h0⟩, hh⟩
    rcases hh with hc | hc
    · exact Or.inl ⟨hP, h0, hc.1, hc.2⟩
    · exact Or.inr ⟨hP, h0, hc.1, hc.2⟩


theorem m_diff_component (u v : Fin 3 → ℝ) (i : Fin 3) :
    (u i - v i) ^ 2 ≤ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  have h := Finset.single_le_sum (fun j _ => sq_nonneg (u j - v j)) (Finset.mem_univ i)
  rw [Fin.sum_univ_three] at h
  exact h

theorem m_chord_le (u v : Fin 3 → ℝ) (i : Fin 3) :
    |u i - v i| ≤ Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) := by
  have h := m_diff_component u v i
  have hs : 0 ≤ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by positivity
  rw [Real.le_sqrt (abs_nonneg _) hs]
  nlinarith [sq_abs (u i - v i), h]

theorem m_unit_dist (y : Fin 3 → ℝ) (hy : y ⬝ᵥ y = 1) (t : ℝ) (ht : y 0 = Real.cos t) :
    (y 0 - 1) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≤ t ^ 2 := by
  have hsum : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by
    have := hy
    simpa [dotProduct, Fin.sum_univ_three] using this
  have step : (y 0 - 1) ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 2 - 2 * Real.cos t := by nlinarith
  have hcos' := Real.cos_two_mul' (t / 2)
  have hhal : 2 * (t / 2) = t := by ring
  rw [hhal] at hcos'
  have step2 : 2 - 2 * Real.cos t = 4 * Real.sin (t / 2) ^ 2 :=
    by nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hsin : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := Real.sin_sq_le_sq
  have step3 : (4:ℝ) * (t / 2) ^ 2 = t ^ 2 := by ring
  nlinarith

theorem m_tv (W : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    (Wᵀ *ᵥ y) 1 = W 0 1 * y 0 + W 1 1 * y 1 + W 2 1 * y 2 := by
  show (∑ k : Fin 3, (Wᵀ) 1 k * y k) = _
  simp only [Matrix.transpose_apply, Fin.sum_univ_three]
  try ring

theorem m_ortho (W : Matrix (Fin 3) (Fin 3) ℝ) (ho : Wᵀ * W = 1) :
    W 0 1 * W 0 0 + W 1 1 * W 1 0 + W 2 1 * W 2 0 = 0 := by
  have h := congrFun (congrFun ho 1) 0
  have hne : (1 : Fin 3) ≠ 0 := by decide
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, if_neg hne] at h
  simpa [Fin.sum_univ_three] using h

theorem m_dist0 (y : Fin 3 → ℝ) (hy : y ⬝ᵥ y = 1) (δ : ℝ) (hball : Real.arccos (y 0) < 2 * δ) :
    (y 0 - 1) ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 4 * δ ^ 2 := by
  have hbound : -1 ≤ y 0 ∧ y 0 ≤ 1 := by
    have hsum : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by
      have := hy
      simpa [dotProduct, Fin.sum_univ_three] using this
    have h0 : |y 0| ≤ 1 := by nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2), hsum]
    exact abs_le.mp h0
  have hcos : y 0 = Real.cos (Real.arccos (y 0)) :=
    (Real.cos_arccos hbound.1 hbound.2).symm
  have h := m_unit_dist y hy (Real.arccos (y 0)) hcos
  nlinarith [Real.arccos_nonneg (y 0)]

noncomputable def m_cell (δ : ℝ) (W1 W2 : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) : Prop :=
  ((0 ≤ (W1ᵀ *ᵥ y) 1 ∧ (W2ᵀ *ᵥ y) 1 < 0) ∨ ((W1ᵀ *ᵥ y) 1 < 0 ∧ 0 ≤ (W2ᵀ *ᵥ y) 1)) ∧
  |Real.arcsin (y 2)| < δ ∧ Real.arccos (y 0) < 2 * δ

theorem m_wall_approx (κ δ : ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (y : Fin 3 → ℝ)
    (hW : ∀ i k : Fin 3, |W i k - (if i = k then 1 else 0)| ≤ κ * δ)
    (ho : Wᵀ * W = 1)
    (hf0 : |W 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2)
    (hf1 : |W 1 0 - s * Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (hf2 : |W 2 0| ≤ κ * δ ^ 2)
    (hs : s = 1 ∨ s = -1)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 2)
    (hy : y ⬝ᵥ y = 1) (hball : Real.arccos (y 0) < 2 * δ) :
    |(Wᵀ *ᵥ y) 1 - m_wall (-(s * δ / 2)) y| ≤ 30 * κ * δ ^ 2 := by
  have hnn : 0 ≤ κ * δ ^ 2 := by positivity
  have hb1 : |W 0 1| ≤ κ * δ := by
    have := hW 0 1
    simpa using this
  have hb2 : |W 1 0| ≤ κ * δ := by
    have := hW 1 0
    simpa using this
  have hb3 : |W 2 1| ≤ κ * δ := by
    have := hW 2 1
    simpa using this
  have hb4 : |W 1 1 - 1| ≤ κ * δ := by
    have := hW 1 1
    simpa using this
  have hb5 : |W 0 0 - 1| ≤ κ * δ := by
    have := hW 0 0
    simpa using this
  have horth := m_ortho W ho
  have hTV : (Wᵀ *ᵥ y) 1 - (-(W 1 0) * y 0 + (W 0 0) * y 1) =
      (W 0 1 + W 1 0) * (y 0 - W 0 0) + (W 1 1 - W 0 0) * (y 1 - W 1 0) + W 2 1 * (y 2 - W 2 0) := by
    rw [m_tv]
    nlinarith only [horth]
  have hcosb : |1 - Real.cos (δ / 2)| ≤ δ ^ 2 / 8 := by
    have h1 : Real.cos (δ / 2) = 1 - 2 * Real.sin (δ / 4) ^ 2 := by
      have h := Real.cos_two_mul' (δ / 4)
      rw [show 2 * (δ / 4) = δ / 2 by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (δ / 4)]
    have h2 : Real.sin (δ / 4) ^ 2 ≤ (δ / 4) ^ 2 := Real.sin_sq_le_sq
    rw [abs_sub_comm, abs_le]
    constructor <;> nlinarith
  have e0 : |1 - W 0 0| ≤ κ * δ ^ 2 + δ ^ 2 / 8 := by
    have : |1 - W 0 0| ≤ |1 - Real.cos (δ / 2)| + |Real.cos (δ / 2) - W 0 0| := by
      have h := abs_add_le (1 - Real.cos (δ / 2)) (Real.cos (δ / 2) - W 0 0)
      rw [show (1 - Real.cos (δ / 2)) + (Real.cos (δ / 2) - W 0 0) = 1 - W 0 0 by ring] at h
      exact h
    nlinarith only [this, hcosb, hf0, abs_sub_comm (W 0 0) (Real.cos (δ / 2))]
  have e1 : |W 1 0| ≤ Real.sin (δ / 2) + κ * δ ^ 2 := by
    have hsn : 0 ≤ Real.sin (δ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
    have : |W 1 0| ≤ |W 1 0 - s * Real.sin (δ / 2)| + |s * Real.sin (δ / 2)| := by
      have h := abs_add_le (W 1 0 - s * Real.sin (δ / 2)) (s * Real.sin (δ / 2))
      rw [show W 1 0 - s * Real.sin (δ / 2) + s * Real.sin (δ / 2) = W 1 0 by ring] at h
      exact h
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs2 : |s * Real.sin (δ / 2)| ≤ Real.sin (δ / 2) := by
      rw [abs_mul, hsabs, one_mul, abs_of_nonneg hsn]
    nlinarith only [this, hf1, hs2]
  have hd := m_dist0 y hy δ hball
  have d0 : |y 0 - 1| ≤ 2 * δ := by
    have hsq : (y 0 - 1) ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith only [hd, sq_nonneg (y 1), sq_nonneg (y 2)]
    have : |y 0 - 1| ≤ |2 * δ| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity : 0 ≤ (2:ℝ) * δ)] at this
  have d1 : |y 1| ≤ 2 * δ := by
    have hsq : (y 1) ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith only [hd, sq_nonneg (y 0 - 1), sq_nonneg (y 2)]
    have : |y 1| ≤ |2 * δ| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity : 0 ≤ (2:ℝ) * δ)] at this
  have d2 : |y 2| ≤ 2 * δ := by
    have hsq : (y 2) ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith only [hd, sq_nonneg (y 0 - 1), sq_nonneg (y 1)]
    have : |y 2| ≤ |2 * δ| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity : 0 ≤ (2:ℝ) * δ)] at this
  have hsn : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hsle : Real.sin (δ / 2) ≤ δ / 2 := by
    have := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_sin_abs (δ / 2)
    rw [abs_of_nonneg hsn, abs_of_nonneg (by positivity : 0 ≤ (δ:ℝ) / 2)] at this
    exact this
  have dy0 : |y 0 - W 0 0| ≤ 5 * δ := by
    have : |y 0 - W 0 0| ≤ |y 0 - 1| + |1 - W 0 0| := by
      have h := abs_add_le (y 0 - 1) (1 - W 0 0)
      rw [show y 0 - 1 + (1 - W 0 0) = y 0 - W 0 0 by ring] at h
      exact h
    nlinarith only [this, d0, e0, hκδ, hδ, hδ1]
  have dy1 : |y 1 - W 1 0| ≤ 5 * δ := by
    have : |y 1 - W 1 0| ≤ |y 1| + |W 1 0| := by
      have h := abs_add_le (y 1) (-W 1 0)
      rw [show y 1 + -W 1 0 = y 1 - W 1 0 by ring, abs_neg] at h
      exact h
    nlinarith only [this, d1, e1, hsle, hκδ, hδ, hδ1]
  have dy2 : |y 2 - W 2 0| ≤ 5 * δ := by
    have : |y 2 - W 2 0| ≤ |y 2| + |W 2 0| := by
      have h := abs_add_le (y 2) (-W 2 0)
      rw [show y 2 + -W 2 0 = y 2 - W 2 0 by ring, abs_neg] at h
      exact h
    nlinarith only [this, d2, hf2, hκδ, hδ, hδ1]
  have hca : |W 0 1 + W 1 0| ≤ 2 * κ * δ := by
    have := abs_add_le (W 0 1) (W 1 0)
    nlinarith only [this, hb1, hb2]
  have hcb : |W 1 1 - W 0 0| ≤ 2 * κ * δ := by
    have : |W 1 1 - W 0 0| ≤ |W 1 1 - 1| + |1 - W 0 0| := by
      have h := abs_add_le (W 1 1 - 1) (1 - W 0 0)
      rw [show W 1 1 - 1 + (1 - W 0 0) = W 1 1 - W 0 0 by ring] at h
      exact h
    nlinarith only [this, hb4, hb5, abs_sub_comm (W 0 0) 1]
  have hce : |(W 0 1 + W 1 0) * (y 0 - W 0 0) + (W 1 1 - W 0 0) * (y 1 - W 1 0) + W 2 1 * (y 2 - W 2 0)|
      ≤ 25 * κ * δ ^ 2 := by
    have h1 : |(W 0 1 + W 1 0) * (y 0 - W 0 0)| ≤ (2 * κ * δ) * (5 * δ) := by
      rw [abs_mul]
      exact mul_le_mul hca dy0 (abs_nonneg _) (by positivity)
    have h2 : |(W 1 1 - W 0 0) * (y 1 - W 1 0)| ≤ (2 * κ * δ) * (5 * δ) := by
      rw [abs_mul]
      exact mul_le_mul hcb dy1 (abs_nonneg _) (by positivity)
    have h3 : |W 2 1 * (y 2 - W 2 0)| ≤ (κ * δ) * (5 * δ) := by
      rw [abs_mul]
      exact mul_le_mul hb3 dy2 (abs_nonneg _) (by positivity)
    have ha : |(W 0 1 + W 1 0) * (y 0 - W 0 0) + (W 1 1 - W 0 0) * (y 1 - W 1 0) + W 2 1 * (y 2 - W 2 0)|
        ≤ |(W 0 1 + W 1 0) * (y 0 - W 0 0) + (W 1 1 - W 0 0) * (y 1 - W 1 0)|
          + |W 2 1 * (y 2 - W 2 0)| := abs_add_le _ _
    have hb : |(W 0 1 + W 1 0) * (y 0 - W 0 0) + (W 1 1 - W 0 0) * (y 1 - W 1 0)|
        ≤ |(W 0 1 + W 1 0) * (y 0 - W 0 0)| + |(W 1 1 - W 0 0) * (y 1 - W 1 0)| := abs_add_le _ _
    have h5 : |(W 0 1 + W 1 0) * (y 0 - W 0 0) + (W 1 1 - W 0 0) * (y 1 - W 1 0) + W 2 1 * (y 2 - W 2 0)|
        ≤ |(W 0 1 + W 1 0) * (y 0 - W 0 0)| +
          (|(W 1 1 - W 0 0) * (y 1 - W 1 0)| + |W 2 1 * (y 2 - W 2 0)|) := by
      linarith only [ha, hb]
    nlinarith only [h1, h2, h3, h5]
  have hGH : |-(W 1 0) * y 0 + (W 0 0) * y 1 - m_wall (-(s * δ / 2)) y| ≤ 2 * κ * δ ^ 2 := by
    have hs0 : Real.sin (s * δ / 2) = s * Real.sin (δ / 2) := by
      rcases hs with rfl | rfl
      · simp only [one_mul]
      · simp only [neg_one_mul, neg_div, Real.sin_neg]
    have hc0 : Real.cos (s * δ / 2) = Real.cos (δ / 2) := by
      rcases hs with rfl | rfl
      · simp only [one_mul]
      · simp only [neg_one_mul, neg_div, Real.cos_neg]
    have hs1 : Real.sin (-(s * δ / 2)) = -s * Real.sin (δ / 2) := by
      rw [Real.sin_neg, hs0, neg_mul]
    have hc1 : Real.cos (-(s * δ / 2)) = Real.cos (δ / 2) := by
      rw [Real.cos_neg, hc0]
    have hsum : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by
      have := hy
      simpa [dotProduct, Fin.sum_univ_three] using this
    have hy0 : |y 0| ≤ 1 := by nlinarith only [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2), hsum]
    have hy1 : |y 1| ≤ 1 := by nlinarith only [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2), hsum]
    simp only [m_wall, hs1, hc1]
    have key : -(W 1 0) * y 0 + (W 0 0) * y 1 - (-s * Real.sin (δ / 2) * y 0 + Real.cos (δ / 2) * y 1)
        = -(W 1 0 - s * Real.sin (δ / 2)) * y 0 + (W 0 0 - Real.cos (δ / 2)) * y 1 := by ring
    rw [key]
    have hsum2 := abs_add_le (-(W 1 0 - s * Real.sin (δ / 2)) * y 0)
      ((W 0 0 - Real.cos (δ / 2)) * y 1)
    rw [abs_mul, abs_mul, abs_neg] at hsum2
    have p1 : |W 1 0 - s * Real.sin (δ / 2)| * |y 0| ≤ κ * δ ^ 2 := by
      have h := mul_le_mul hf1 hy0 (abs_nonneg _) (by positivity)
      rwa [mul_one] at h
    have p2 : |W 0 0 - Real.cos (δ / 2)| * |y 1| ≤ κ * δ ^ 2 := by
      have h := mul_le_mul hf0 hy1 (abs_nonneg _) (by positivity)
      rwa [mul_one] at h
    nlinarith only [hsum2, p1, p2]
  have htri : |(Wᵀ *ᵥ y) 1 - m_wall (-(s * δ / 2)) y| ≤
      |(Wᵀ *ᵥ y) 1 - (-(W 1 0) * y 0 + (W 0 0) * y 1)| +
      |-(W 1 0) * y 0 + (W 0 0) * y 1 - m_wall (-(s * δ / 2)) y| := by
    have : (Wᵀ *ᵥ y) 1 - m_wall (-(s * δ / 2)) y =
        ((Wᵀ *ᵥ y) 1 - (-(W 1 0) * y 0 + (W 0 0) * y 1)) +
        (-(W 1 0) * y 0 + (W 0 0) * y 1 - m_wall (-(s * δ / 2)) y) := by ring
    rw [this]
    exact abs_add_le _ _
  rw [hTV] at htri
  nlinarith only [htri, hce, hGH, hnn]

theorem m_sign (a b w : ℝ) (h : |a - b| ≤ w) (hw : 0 ≤ w) (hb : w < |b|) : 0 < a * b := by
  have h1 : (a - b) ^ 2 ≤ w ^ 2 := sq_le_sq.mpr (h.trans (le_abs_self w))
  have h2 : w ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hw])
  have h3 : a ^ 2 < 2 * a * b := by nlinarith only [h1, h2]
  nlinarith only [h3, sq_nonneg a]

theorem m_arcsin (x δ : ℝ) (hx : |x| ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2) :
    |Real.arcsin x| < δ ↔ |x| < Real.sin δ := by
  have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  have hδ : δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnd : (-(δ : ℝ)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have e1 : Real.arcsin x < δ ↔ x < Real.sin δ := Real.arcsin_lt_iff_lt_sin hx' hδ
  have e2 : -δ < Real.arcsin x ↔ Real.sin (-δ) < x := Real.lt_arcsin_iff_sin_lt hnd hx'
  have e3 : Real.sin (-δ) = -Real.sin δ := Real.sin_neg δ
  constructor
  · intro h
    have hlt := abs_lt.mp h
    rw [abs_lt]
    exact ⟨by simpa [Real.sin_neg] using e2.mp hlt.1, e1.mp hlt.2⟩
  · intro h
    have hlt := abs_lt.mp h
    rw [abs_lt]
    exact ⟨e2.mpr (by simpa [Real.sin_neg] using hlt.1), e1.mpr hlt.2⟩

theorem m_ref_ball (δ : ℝ) (y : Fin 3 → ℝ) (hd0 : 0 < δ) (hd1 : δ ≤ 1 / 2)
    (hy : y ⬝ᵥ y = 1) (hr : m_ref δ y) : Real.arccos (y 0) < 2 * δ := by
  have hδ2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  rw [m_ref_iff δ y hd0 hδ2] at hr
  have hsum : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by
    have := hy
    simpa [dotProduct, Fin.sum_univ_three] using this
  have hw := (m_wall_wedge δ y hd0 (by linarith [Real.pi_pos])).mp hr.1
  have hpos : 0 < y 0 := hw.2
  have hcos2 : 0 < Real.cos (δ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin2 : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have htn : Real.tan (δ / 2) = Real.sin (δ / 2) / Real.cos (δ / 2) := Real.tan_eq_sin_div_cos _
  have h1 : y 1 ^ 2 < y 0 ^ 2 * Real.tan (δ / 2) ^ 2 := by
    rw [htn] at hw
    have hlt := abs_lt.mp hw.1
    have hp : 0 < Real.sin (δ / 2) / Real.cos (δ / 2) := div_pos hsin2 hcos2
    have hy1 : |y 1| < y 0 * (Real.sin (δ / 2) / Real.cos (δ / 2)) := abs_lt.mpr ⟨hlt.1, hlt.2⟩
    have hy1' : |y 1| < |y 0 * (Real.sin (δ / 2) / Real.cos (δ / 2))| := by
      rw [abs_of_pos (mul_pos hpos hp)]
      exact hy1
    have hsq' : y 1 ^ 2 < (y 0 * (Real.sin (δ / 2) / Real.cos (δ / 2))) ^ 2 := sq_lt_sq.mpr hy1'
    rw [mul_pow, ← htn] at hsq'
    exact hsq'
  have hsq : 1 + Real.tan (δ / 2) ^ 2 = 1 / (Real.cos (δ / 2) ^ 2) := by
    rw [htn]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (δ / 2)]
  have h12 : y 0 ^ 2 + y 1 ^ 2 = 1 - y 2 ^ 2 := by nlinarith only [hsum]
  have h2 : 1 - y 2 ^ 2 < y 0 ^ 2 * (1 / Real.cos (δ / 2) ^ 2) := by
    have hstep : y 0 ^ 2 + y 1 ^ 2 < y 0 ^ 2 + y 0 ^ 2 * Real.tan (δ / 2) ^ 2 := by
      nlinarith only [h1]
    have hdist : y 0 ^ 2 * (1 + Real.tan (δ / 2) ^ 2)
        = y 0 ^ 2 + y 0 ^ 2 * Real.tan (δ / 2) ^ 2 := by rw [mul_add, mul_one]
    rw [hsq] at hdist
    nlinarith only [h12, hstep, hdist]
  have hb2 : Real.cos (δ / 2) ^ 2 * (1 - y 2 ^ 2) < y 0 ^ 2 := by
    have hcb : 0 < Real.cos (δ / 2) ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_right h2 hcb
    have hcancel : (y 0 ^ 2 * (1 / Real.cos (δ / 2) ^ 2)) * Real.cos (δ / 2) ^ 2 = y 0 ^ 2 := by
      field_simp
    rw [hcancel, mul_comm] at hmul
    exact hmul
  have hy2 : y 2 ^ 2 < Real.sin δ ^ 2 := by
    have hsnn : 0 ≤ Real.sin δ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hd0.le (by linarith [Real.pi_gt_three])
    have hlt : |y 2| < |Real.sin δ| := by
      rw [abs_of_nonneg hsnn]
      exact hr.2.2
    exact sq_lt_sq.mpr hlt
  have hc1 : Real.cos (2 * δ) < Real.cos (3 * δ / 2) :=
    (Real.strictAntiOn_cos.lt_iff_gt (a := 2 * δ) (b := 3 * δ / 2)
      ⟨by positivity, by linarith [Real.pi_gt_three]⟩
      ⟨by positivity, by linarith [Real.pi_gt_three]⟩).mpr (by linarith)
  have hc2 : Real.cos (2 * δ) < Real.cos (δ / 2) :=
    (Real.strictAntiOn_cos.lt_iff_gt (a := 2 * δ) (b := δ / 2)
      ⟨by positivity, by linarith [Real.pi_gt_three]⟩
      ⟨by positivity, by linarith [Real.pi_gt_three]⟩).mpr (by linarith)
  have hsumcos : Real.cos (3 * δ / 2) + Real.cos (δ / 2) = 2 * (Real.cos δ * Real.cos (δ / 2)) := by
    have h := Real.cos_add_cos (3 * δ / 2) (δ / 2)
    rw [show (3 * δ / 2 + δ / 2) / 2 = δ by ring, show (3 * δ / 2 - δ / 2) / 2 = δ / 2 by ring] at h
    nlinarith
  have hcc : Real.cos (2 * δ) < Real.cos δ * Real.cos (δ / 2) := by
    nlinarith only [hsumcos, hc1, hc2]
  have hcosδ : 0 < Real.cos δ := by
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
    linarith [Real.pi_gt_three]
  have hprod : Real.cos δ * Real.cos (δ / 2) ≤ y 0 := by
    have hcs : 0 < Real.cos (δ / 2) ^ 2 := by positivity
    have hbase : Real.cos δ ^ 2 ≤ 1 - y 2 ^ 2 := by
      nlinarith only [hy2, Real.sin_sq_add_cos_sq δ]
    have hle1 : Real.cos (δ / 2) ^ 2 * Real.cos δ ^ 2 ≤ Real.cos (δ / 2) ^ 2 * (1 - y 2 ^ 2) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    have hle : Real.cos (δ / 2) ^ 2 * Real.cos δ ^ 2 ≤ y 0 ^ 2 := by
      nlinarith only [hle1, hb2]
    have hle2 : Real.cos δ ^ 2 * Real.cos (δ / 2) ^ 2 = (Real.cos δ * Real.cos (δ / 2)) ^ 2 := by ring
    rw [mul_comm] at hle
    rw [hle2] at hle
    have hgn : |Real.cos δ * Real.cos (δ / 2)| ≤ |y 0| := sq_le_sq.mp hle
    rw [abs_of_nonneg (mul_nonneg hcosδ.le hcos2.le), abs_of_nonneg (le_of_lt hpos)] at hgn
    exact hgn
  have hbd : -1 ≤ y 0 ∧ y 0 ≤ 1 := by
    have h0 : |y 0| ≤ 1 := by nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2), hsum]
    exact abs_le.mp h0
  have harc : Real.arccos (y 0) < 2 * δ := by
    have hx : |Real.arccos (y 0)| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [Real.arccos_nonneg (y 0)], Real.arccos_le_pi _⟩
    have hcos : y 0 = Real.cos (Real.arccos (y 0)) := (Real.cos_arccos hbd.1 hbd.2).symm
    have hcs := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_cos_sector
      (x := Real.arccos (y 0)) (w := 2 * δ) hx (by positivity) (by linarith [Real.pi_gt_three])
    have hgoal : Real.cos (2 * δ) < Real.cos (Real.arccos (y 0)) := by
      rw [← hcos]
      nlinarith only [hcc, hprod]
    exact (abs_lt.mp (hcs.mp hgoal)).2
  exact harc

theorem m_wall_approxA (κ δ : ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ)
    (hW : ∀ i k : Fin 3, |W i k - (if i = k then 1 else 0)| ≤ κ * δ)
    (ho : Wᵀ * W = 1)
    (hf0 : |W 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2)
    (hf1 : |W 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (hf2 : |W 2 0| ≤ κ * δ ^ 2)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 2)
    (hy : y ⬝ᵥ y = 1) (hball : Real.arccos (y 0) < 2 * δ) :
    |(Wᵀ *ᵥ y) 1 - m_wall (-(δ / 2)) y| ≤ 30 * κ * δ ^ 2 := by
  have h := m_wall_approx κ δ W 1 y hW ho hf0 (by simpa using hf1) hf2 (Or.inl rfl)
    hκ hδ hδ1 hκδ hy hball
  simpa [one_mul] using h

theorem m_wall_approxB (κ δ : ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ)
    (hW : ∀ i k : Fin 3, |W i k - (if i = k then 1 else 0)| ≤ κ * δ)
    (ho : Wᵀ * W = 1)
    (hf0 : |W 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2)
    (hf1 : |W 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (hf2 : |W 2 0| ≤ κ * δ ^ 2)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 2)
    (hy : y ⬝ᵥ y = 1) (hball : Real.arccos (y 0) < 2 * δ) :
    |(Wᵀ *ᵥ y) 1 - m_wall (δ / 2) y| ≤ 30 * κ * δ ^ 2 := by
  have hf1' : |W 1 0 - (-1) * Real.sin (δ / 2)| ≤ κ * δ ^ 2 := by
    rw [neg_one_mul, sub_neg_eq_add]
    exact hf1
  have h := m_wall_approx κ δ W (-1) y hW ho hf0 hf1' hf2 (Or.inr rfl)
    hκ hδ hδ1 hκδ hy hball
  simpa [neg_one_mul, neg_div, neg_neg] using h

theorem m_sign_cases {a b : ℝ} (hab : 0 < a * b) : (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0) := by
  have l1 : 0 < a → 0 < b := by
    intro h
    by_contra hc
    nlinarith only [hab, h, le_of_not_gt hc]
  have l2 : 0 < b → 0 < a := by
    intro h
    by_contra hc
    nlinarith only [hab, h, le_of_not_gt hc]
  have l3 : a < 0 → b < 0 := by
    intro h
    by_contra hc
    nlinarith only [hab, h, le_of_not_gt hc]
  have l4 : b < 0 → a < 0 := by
    intro h
    by_contra hc
    nlinarith only [hab, h, le_of_not_gt hc]
  exact ⟨⟨l1, l2⟩, ⟨l3, l4⟩⟩

theorem m_wedge_iff {a b c d : ℝ} (hab : 0 < a * b) (hcd : 0 < c * d) :
    ((0 ≤ a ∧ c < 0) ∨ (a < 0 ∧ 0 ≤ c)) ↔ ((0 < b ∧ d < 0) ∨ (b < 0 ∧ 0 < d)) := by
  have ha := m_sign_cases hab
  have hc := m_sign_cases hcd
  have ha0 : (0 ≤ a ↔ 0 < b) := by
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hh | hh
      · exact ha.1.1 hh
      · subst hh; nlinarith only [hab]
    · intro h; exact (ha.1.2 h).le
  have hc0 : (c < 0 ↔ d < 0) := hc.2
  have ha0' : (a < 0 ↔ b < 0) := ha.2
  have hc0' : (0 ≤ c ↔ 0 < d) := by
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hh | hh
      · exact hc.1.1 hh
      · subst hh; nlinarith only [hcd]
    · intro h; exact (hc.1.2 h).le
  constructor <;> intro h <;> rcases h with h | h
  · exact Or.inl ⟨ha0.mp h.1, hc0.mp h.2⟩
  · exact Or.inr ⟨ha0'.mp h.1, hc0'.mp h.2⟩
  · exact Or.inl ⟨ha0.mpr h.1, hc0.mpr h.2⟩
  · exact Or.inr ⟨ha0'.mpr h.1, hc0'.mpr h.2⟩

theorem m_sector2 (δ : ℝ) (y : Fin 3 → ℝ) (hd0 : 0 < δ) (hd1 : δ ≤ 1 / 2) :
    m_wall (δ / 2) y < 0 → 0 < m_wall (-(δ / 2)) y → y 0 < 0 := by
  intro h1 h2
  simp only [m_wall, Real.sin_neg, Real.cos_neg] at h1 h2
  have hs : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  nlinarith only [h1, h2, hs]

theorem m_unit_sum (y : Fin 3 → ℝ) (hy : y ⬝ᵥ y = 1) :
    y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by
  have := hy
  simpa [dotProduct, Fin.sum_univ_three] using this

theorem m_unit_bound (y : Fin 3 → ℝ) (hy : y ⬝ᵥ y = 1) : |y 0| ≤ 1 := by
  have h := m_unit_sum y hy
  nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2)]

theorem m_arccos_neg (y : Fin 3 → ℝ) (hy2 : y 0 < 0) (hbd : -1 ≤ y 0 ∧ y 0 ≤ 1) :
    Real.pi / 2 < Real.arccos (y 0) := by
  have hcos : y 0 = Real.cos (Real.arccos (y 0)) := (Real.cos_arccos hbd.1 hbd.2).symm
  have hcs := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_cos_sector
    (x := Real.pi / 2) (w := Real.arccos (y 0))
    (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  rw [← hcos] at hcs
  have hlt : y 0 < Real.cos (Real.pi / 2) := by
    rw [Real.cos_pi_div_two]
    exact hy2
  have hres := hcs.mp hlt
  rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2)] at hres
  exact hres

theorem m_pointwise (κ δ : ℝ) (W1 W2 : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ)
    (hW1 : ∀ i k : Fin 3, |W1 i k - (if i = k then 1 else 0)| ≤ κ * δ)
    (hW2 : ∀ i k : Fin 3, |W2 i k - (if i = k then 1 else 0)| ≤ κ * δ)
    (ho1 : W1ᵀ * W1 = 1) (ho2 : W2ᵀ * W2 = 1)
    (hf10 : |W1 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2)
    (hf11 : |W1 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (hf12 : |W1 2 0| ≤ κ * δ ^ 2)
    (hf20 : |W2 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2)
    (hf21 : |W2 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (hf22 : |W2 2 0| ≤ κ * δ ^ 2)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 2) (hκδ2 : κ * δ ^ 2 ≤ 1 / 1000)
    (hy : y ⬝ᵥ y = 1) :
    (m_ref δ y ↔ m_cell δ W1 W2 y) ∨ |m_wall (δ / 2) y| ≤ 30 * κ * δ ^ 2
      ∨ |m_wall (-(δ / 2)) y| ≤ 30 * κ * δ ^ 2 ∨ y 2 = 0 := by
  by_cases hy2 : y 2 = 0
  · exact Or.inr (Or.inr (Or.inr hy2))
  by_cases hp : |m_wall (δ / 2) y| ≤ 30 * κ * δ ^ 2
  · exact Or.inr (Or.inl hp)
  by_cases hm : |m_wall (-(δ / 2)) y| ≤ 30 * κ * δ ^ 2
  · exact Or.inr (Or.inr (Or.inl hm))
  have hp' : 30 * κ * δ ^ 2 < |m_wall (δ / 2) y| := lt_of_not_ge hp
  have hm' : 30 * κ * δ ^ 2 < |m_wall (-(δ / 2)) y| := lt_of_not_ge hm
  have hδ2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hbd : -1 ≤ y 0 ∧ y 0 ≤ 1 := abs_le.mp (m_unit_bound y hy)
  have hballref : m_ref δ y → Real.arccos (y 0) < 2 * δ := m_ref_ball δ y hδ hδ1 hy
  by_cases hball : Real.arccos (y 0) < 2 * δ
  · have ha1 := m_wall_approxA κ δ W1 y hW1 ho1 hf10 hf11 hf12 hκ hδ hδ1 hκδ hy hball
    have ha2 := m_wall_approxB κ δ W2 y hW2 ho2 hf20 hf21 hf22 hκ hδ hδ1 hκδ hy hball
    have hT1 : 0 < ((W1ᵀ *ᵥ y) 1) * m_wall (-(δ / 2)) y :=
      m_sign ((W1ᵀ *ᵥ y) 1) (m_wall (-(δ / 2)) y) (30 * κ * δ ^ 2) ha1 (by positivity) hm'
    have hT2 : 0 < ((W2ᵀ *ᵥ y) 1) * m_wall (δ / 2) y :=
      m_sign ((W2ᵀ *ᵥ y) 1) (m_wall (δ / 2) y) (30 * κ * δ ^ 2) ha2 (by positivity) hp'
    have hwe := m_wedge_iff hT1 hT2
    have hy2b : |y 2| ≤ 1 := by
      have h := m_unit_sum y hy
      nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2)]
    have harc := m_arcsin (y 2) δ hy2b hδ hδ2
    have hsec2 : ¬ (m_wall (δ / 2) y < 0 ∧ 0 < m_wall (-(δ / 2)) y) := by
      intro h
      have hy0 := m_sector2 δ y hδ hδ1 h.1 h.2
      have hgt := m_arccos_neg y hy0 hbd
      linarith [Real.pi_gt_three]
    have hcell : m_cell δ W1 W2 y ↔
        (((0 ≤ (W1ᵀ *ᵥ y) 1 ∧ (W2ᵀ *ᵥ y) 1 < 0) ∨ ((W1ᵀ *ᵥ y) 1 < 0 ∧ 0 ≤ (W2ᵀ *ᵥ y) 1)) ∧
          |Real.arcsin (y 2)| < δ ∧ Real.arccos (y 0) < 2 * δ) := Iff.rfl
    apply Or.inl
    rw [hcell, harc, hwe, m_ref_iff δ y hδ hδ2]
    constructor
    · intro h
      have hball' : Real.arccos (y 0) < 2 * δ :=
        hballref ((m_ref_iff δ y hδ hδ2).mpr h)
      exact ⟨Or.inr ⟨h.1.2, h.1.1⟩, h.2.2, hball'⟩
    · intro h
      rcases h.1 with hsA | hsB
      · exact absurd ⟨hsA.2, hsA.1⟩ hsec2
      · exact ⟨⟨hsB.2, hsB.1⟩, abs_pos.mpr hy2, h.2.1⟩
  · have hne1 : ¬ m_ref δ y := fun hc => hball (hballref hc)
    have hne2 : ¬ m_cell δ W1 W2 y := fun hc => hball hc.2.2
    exact Or.inl ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩

theorem m_sin_slab (a u : ℝ) (hu : |Real.sin u| < Real.sin a) :
    u ∈ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az a 0 ∪
      SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az a Real.pi := by
  by_contra hc
  simp only [Set.mem_union, SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az,
    Set.mem_setOf_eq, not_or, not_lt] at hc
  have hcosu : Real.cos u ≤ Real.cos a := by simpa using hc.1
  have hcosu2 : Real.cos (u - Real.pi) ≤ Real.cos a := hc.2
  have hpi : Real.cos (u - Real.pi) = -Real.cos u := by
    rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
    ring
  rw [hpi] at hcosu2
  have hsa : 0 < Real.sin a := lt_of_le_of_lt (abs_nonneg _) hu
  have hcu : |Real.cos u| ≤ Real.cos a := abs_le.mpr ⟨by linarith, hcosu⟩
  have hsq : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq u]
  have hsq2 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq a]
  have hle : Real.sin a ^ 2 ≤ Real.sin u ^ 2 := by nlinarith [hcu]
  have hlt : Real.sin u ^ 2 < Real.sin a ^ 2 := by
    have habs : |Real.sin u| < |Real.sin a| := by rwa [abs_of_pos hsa]
    exact sq_lt_sq.mpr habs
  linarith

theorem m_cos_eq_zero (θ : ℝ) (hθ : θ ∈ Set.uIcc (0:ℝ) Real.pi) (hc : Real.cos θ = 0) :
    θ = Real.pi / 2 := by
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hc
  have hcast : θ = (2 * (n : ℝ) + 1) * (Real.pi / 2) := by
    rw [hn]
    push_cast
    ring
  have hθ' : (0:ℝ) ≤ θ ∧ θ ≤ Real.pi := by
    rw [Set.mem_uIcc] at hθ
    rcases hθ with h | h
    · exact h
    · linarith [Real.pi_pos]
  have hp : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hA0 : 0 ≤ 2 * (n : ℝ) + 1 := by
    have h : 0 ≤ (2 * (n : ℝ) + 1) * (Real.pi / 2) := by rw [← hcast]; exact hθ'.1
    exact nonneg_of_mul_nonneg_left h hp
  have hA2 : 2 * (n : ℝ) + 1 ≤ 2 := by
    have h : (2 * (n : ℝ) + 1) * (Real.pi / 2) ≤ 2 * (Real.pi / 2) := by
      have h2 : (2:ℝ) * (Real.pi / 2) = Real.pi := by ring
      rw [h2, ← hcast]
      exact hθ'.2
    exact le_of_mul_le_mul_right h hp
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) < 1 := by nlinarith only [hA2]
    have h2 : (-1:ℝ) < (n : ℝ) := by nlinarith only [hA0]
    have h3 : n < 1 := by exact_mod_cast h1
    have h4 : -1 < n := by exact_mod_cast h2
    omega
  subst hn0
  rw [hcast]
  norm_num

theorem m_eq_zero : SphereLib.Slepian.regionArea
    {p : ℝ × ℝ | (SphereLib.Slepian.toSphere p.1 p.2) 2 = 0} = 0 := by
  have h := SphereLib.Internal.Service.lean_service.HEMICELLS_whole.regionArea_congr_box
    {p : ℝ × ℝ | (SphereLib.Slepian.toSphere p.1 p.2) 2 = 0}
  rw [h]
  refine SphereLib.Internal.Service.lean_service.HEMICELLS_whole.regionArea_zero_of_lines _ 0 0 ?_
  intro θ φ hh
  have hsplit : (θ, φ) ∈ {p : ℝ × ℝ | (SphereLib.Slepian.toSphere p.1 p.2) 2 = 0} ∧
      (θ, φ) ∈ (Set.uIcc (0:ℝ) Real.pi) ×ˢ (Set.uIcc 0 (2 * Real.pi)) := hh
  have hcos : Real.cos θ = 0 := by
    have := hsplit.1
    change (SphereLib.Slepian.toSphere θ φ) 2 = 0 at this
    rwa [m_ts_two] at this
  exact Or.inl (m_cos_eq_zero θ hsplit.2.1 hcos)

theorem m_band_theta (δ θ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi)
    (hband : |Real.cos θ| < Real.sin δ) :
    Real.pi / 2 - δ < θ ∧ θ < Real.pi / 2 + δ := by
  have hle : Real.cos θ < Real.sin δ := (abs_lt.mp hband).2
  have hge : -Real.sin δ < Real.cos θ := (abs_lt.mp hband).1
  have hδ2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h1 : Real.cos θ < Real.cos (Real.pi / 2 - δ) := by
    rw [Real.cos_pi_div_two_sub]
    exact hle
  have h2 : Real.cos (Real.pi / 2 + δ) < Real.cos θ := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linarith
  have hcmp1 : Real.pi / 2 - δ < θ :=
    (Real.strictAntiOn_cos.lt_iff_gt (a := θ) (b := Real.pi / 2 - δ) ⟨hθ, hθ'⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩).mp h1
  have hcmp2 : θ < Real.pi / 2 + δ :=
    (Real.strictAntiOn_cos.lt_iff_gt (a := Real.pi / 2 + δ) (b := θ)
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨hθ, hθ'⟩).mp h2
  exact ⟨hcmp1, hcmp2⟩

theorem m_slab_pt (δ w t : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hw : 0 ≤ w) (hw' : 0 < w)
    (hws : 2 * w / Real.cos δ ≤ 1 / 2) (θ φ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi)
    (hwall : |m_wall t (SphereLib.Slepian.toSphere θ φ)| ≤ w)
    (hband : |(SphereLib.Slepian.toSphere θ φ) 2| < Real.sin δ) :
    θ ∈ Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ) ∧
      (φ ∈ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w / Real.cos δ)) (-t) ∨
        φ ∈ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w / Real.cos δ))
          (Real.pi - t)) := by
  have hδ2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hband' : |Real.cos θ| < Real.sin δ := by rwa [m_ts_two] at hband
  have hth := m_band_theta δ θ hδ0 hδ1 hθ hθ' hband'
  have hsin : Real.cos δ ≤ Real.sin θ := by
    have habs : |Real.pi / 2 - θ| ≤ δ := by rw [abs_le]; constructor <;> linarith
    have h2 : Real.cos δ ≤ Real.cos (Real.pi / 2 - θ) := by
      have h3 : Real.cos δ ≤ Real.cos |Real.pi / 2 - θ| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) habs
      rwa [Real.cos_abs] at h3
    rw [Real.cos_pi_div_two_sub] at h2
    exact h2
  have hcos0 : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ2⟩
  have hwall' : |Real.sin θ * Real.sin (φ + t)| ≤ w := by
    rwa [m_wall_ts] at hwall
  have hstep : |Real.sin (φ + t)| ≤ w / Real.cos δ := by
    have hnn : 0 ≤ Real.sin θ := by nlinarith only [hsin, hcos0]
    have hdiv : |Real.sin θ| * |Real.sin (φ + t)| ≤ w := by rwa [← abs_mul]
    have hsinθ : |Real.sin θ| = Real.sin θ := abs_of_nonneg hnn
    rw [hsinθ, mul_comm] at hdiv
    have hgt : 0 < Real.sin θ := by nlinarith only [hsin, hcos0]
    have h1 : |Real.sin (φ + t)| ≤ w / Real.sin θ := (le_div_iff₀ hgt).mpr hdiv
    have h2 : w / Real.sin θ ≤ w / Real.cos δ :=
      div_le_div_of_nonneg_left hw hcos0 hsin
    exact le_trans h1 h2
  have heps : w / Real.cos δ < 2 * w / Real.cos δ := by
    have hp : 0 < w / Real.cos δ := div_pos hw' hcos0
    rw [mul_div_assoc]
    nlinarith only [hp]
  have hlt : |Real.sin (φ + t)| < 2 * w / Real.cos δ := lt_of_le_of_lt hstep heps
  have hsin2 : Real.sin (Real.arcsin (2 * w / Real.cos δ)) = 2 * w / Real.cos δ :=
    Real.sin_arcsin (by
      have : (0:ℝ) ≤ 2 * w / Real.cos δ := by positivity
      linarith) (by linarith)
  have hsl := m_sin_slab (Real.arcsin (2 * w / Real.cos δ)) (φ + t)
    (by rwa [hsin2])
  refine ⟨Set.mem_Ioo.mpr ⟨hth.1, hth.2⟩, ?_⟩
  rcases hsl with h | h
  · left
    have hh : Real.cos (Real.arcsin (2 * w / Real.cos δ)) < Real.cos ((φ + t) - 0) := by
      simpa [SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az] using h
    have heq : (φ + t) - 0 = φ - (-t) := by ring
    rwa [heq] at hh
  · right
    have hh : Real.cos (Real.arcsin (2 * w / Real.cos δ)) < Real.cos ((φ + t) - Real.pi) := by
      simpa [SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az] using h
    have heq : (φ + t) - Real.pi = φ - (Real.pi - t) := by ring
    rwa [heq] at hh

theorem m_zero_grid (A : Set (ℝ × ℝ)) (cs cp : Finset ℝ)
    (h : ∀ θ φ, (θ, φ) ∈ A → θ ∈ cs ∨ φ ∈ cp) : SphereLib.Slepian.regionArea A = 0 := by
  unfold SphereLib.Slepian.regionArea
  have inner_zero : ∀ θ : ℝ, θ ∉ cs →
      (∫ φ in (0:ℝ)..(2 * Real.pi), A.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) = 0 := by
    intro θ hθ
    apply SphereLib.Internal.Service.lean_service.HEMICELLS_whole.intervalIntegral_zero_of_fin (S := cp)
    intro φ hf
    have hf2 : A.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ ≠ 0 := hf
    by_contra hc
    have hmem : (θ, φ) ∈ A := by
      by_contra hA
      rw [Set.indicator_of_notMem hA] at hf2
      exact hf2 (by norm_num)
    rcases h θ φ hmem with h1 | h1
    · exact hθ h1
    · exact hc h1
  apply SphereLib.Internal.Service.lean_service.HEMICELLS_whole.intervalIntegral_zero_of_fin (S := cs)
  intro θ hf
  by_contra hc
  exact hf (inner_zero θ hc)

theorem m_arcsin_le (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : Real.arcsin ε ≤ 2 * ε := by
  have hy : (2 * ε) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  have hx : ε ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> linarith
  have hle := Real.arcsin_le_iff_le_sin hx hy
  have hsin : ε ≤ Real.sin (2 * ε) := by
    have h := Real.sin_gt_sub_cube (show 0 < 2 * ε by linarith)
    have ha : (8:ℝ) / 6 * ε ^ 2 ≤ 1 := by nlinarith only [hε', hε]
    have h2 : (2 * ε) ^ 3 / 6 ≤ ε := by
      have h4' : (8:ℝ) / 6 * ε ^ 2 * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right ha (le_of_lt hε)
      have h4 : (8:ℝ) / 6 * ε ^ 2 * ε ≤ ε := by rwa [one_mul] at h4'
      have key : (2 * ε) ^ 3 / 6 = (8:ℝ) / 6 * ε ^ 2 * ε := by ring
      rw [key]
      exact h4
    linarith
  exact hle.mpr hsin

theorem m_slab_pt2 (δ w t : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hw : 0 ≤ w) (hw' : 0 < w)
    (hws : 2 * w / Real.cos δ ≤ 1 / 2) (θ φ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi)
    (hwall : |m_wall t (SphereLib.Slepian.toSphere θ φ)| < w)
    (hband : |(SphereLib.Slepian.toSphere θ φ) 2| < Real.sin δ) :
    θ ∈ Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ) ∧
      (φ ∈ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w / Real.cos δ)) (-t) ∨
        φ ∈ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w / Real.cos δ))
          (Real.pi - t)) :=
  m_slab_pt δ w t hδ0 hδ1 hw hw' hws θ φ hθ hθ' (le_of_lt hwall) hband

theorem m_slab_area (δ w t : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hw : 0 ≤ w)
    (hws : 2 * (w + δ ^ 4) / Real.cos δ ≤ 1 / 2) :
    SphereLib.Slepian.regionArea
      {p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
        |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ≤ 64 * (w + δ ^ 4) * δ := by
  have hδ2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  set w' : ℝ := w + δ ^ 4 with hw'def
  have hw'0 : 0 < w' := by
    have : 0 < δ ^ 4 := by positivity
    nlinarith only [hw, this]
  have hw'1 : 0 ≤ w' := le_of_lt hw'0
  have ha : ℝ := Real.arcsin (2 * w' / Real.cos δ)
  have hcos0 : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ2⟩
  have hcore : ∀ θ φ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      |m_wall t (SphereLib.Slepian.toSphere θ φ)| ≤ w →
      |(SphereLib.Slepian.toSphere θ φ) 2| < Real.sin δ →
      θ ∈ Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ) ∧
        (φ ∈ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az
            (Real.arcsin (2 * w' / Real.cos δ)) (-t) ∨
          φ ∈ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az
            (Real.arcsin (2 * w' / Real.cos δ)) (Real.pi - t)) := by
    intro θ φ hθ hθ' hwall hband
    have hlt : |m_wall t (SphereLib.Slepian.toSphere θ φ)| < w' := by
      have : δ ^ 4 > 0 := by positivity
      nlinarith only [hwall, this, hw'def]
    exact m_slab_pt2 δ w' t hδ0 hδ1 hw'1 hw'0 hws θ φ hθ hθ' hlt hband
  have hset : {p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
        |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ}
      ∩ (Set.uIcc (0:ℝ) Real.pi ×ˢ Set.uIcc 0 (2 * Real.pi))
      ⊆ (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        (SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ)) (-t) ∪
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ))
            (Real.pi - t)) := by
    intro p hp
    rcases hp with ⟨hp1, hp2⟩
    rw [Set.mem_prod]
    have hp2a : p.1 ∈ Set.uIcc (0:ℝ) Real.pi := (Set.mem_prod.mp hp2).1
    have hθ : (0:ℝ) ≤ p.1 ∧ p.1 ≤ Real.pi := by
      rw [Set.mem_uIcc] at hp2a
      rcases hp2a with h | h <;> constructor <;> linarith [Real.pi_pos]
    have hcore' := hcore p.1 p.2 hθ.1 hθ.2 hp1.1 hp1.2
    exact ⟨hcore'.1, hcore'.2⟩
  have hre := SphereLib.Internal.Service.lean_service.HEMICELLS_whole.regionArea_congr_box
    {p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
      |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ}
  rw [hre]
  have hm : MeasurableSet
      ({p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
          |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ∩
        (Set.uIcc (0:ℝ) Real.pi ×ˢ Set.uIcc 0 (2 * Real.pi))) := by
    refine MeasurableSet.inter ?_ (measurableSet_uIcc.prod measurableSet_uIcc)
    have hc : Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) :=
      SphereLib.Internal.Service.lean_service.SPHROT_whole.sphrot_cont_sphere
    have hm1 : Continuous (fun p : ℝ × ℝ => m_wall t (SphereLib.Slepian.toSphere p.1 p.2)) := by
      have hlin : Continuous (fun y : Fin 3 → ℝ => m_wall t y) := by
        simp only [m_wall]
        exact (continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))
      exact hlin.comp hc
    have hm2 : Continuous (fun p : ℝ × ℝ => (SphereLib.Slepian.toSphere p.1 p.2) 2) :=
      (continuous_apply 2).comp hc
    have hA : MeasurableSet {p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w} :=
      measurableSet_le (continuous_abs.comp hm1).measurable measurable_const
    have hB : MeasurableSet {p : ℝ × ℝ | |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} :=
      measurableSet_lt (continuous_abs.comp hm2).measurable measurable_const
    have heq : {p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
        |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} =
        {p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w} ∩
        {p : ℝ × ℝ | |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} := by rfl
    rw [heq]
    exact MeasurableSet.inter hA hB
  have hm2 : MeasurableSet
      ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        (SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ)) (-t) ∪
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ))
            (Real.pi - t))) :=
    measurableSet_Ioo.prod
      (MeasurableSet.union
        (SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az_meas _ _)
        (SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az_meas _ _))
  have hB1 : MeasurableSet
      ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ)) (-t)) :=
    measurableSet_Ioo.prod (SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az_meas _ _)
  have hB2 : MeasurableSet
      ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ))
          (Real.pi - t)) :=
    measurableSet_Ioo.prod (SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az_meas _ _)
  letI : MeasureTheory.IsFiniteMeasure SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu :=
    SphereLib.Internal.Service.lean_service.ROTCAP_whole.rc_ang_finite
  have hle := MeasureTheory.measureReal_mono (μ := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu)
    hset (MeasureTheory.measure_ne_top _ _)
  have hA := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_area_measure _ hm
  have hM1 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_area_measure _ hB1
  have hM2 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_area_measure _ hB2
  have hunion : ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        (SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ)) (-t) ∪
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ))
            (Real.pi - t)))
      = ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ)) (-t)) ∪
        ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ))
            (Real.pi - t)) := Set.prod_union
  have hle2 : SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real
      (((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ)) (-t)) ∪
        ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ))
            (Real.pi - t)))
      ≤ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real
          ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
            SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ)) (-t)) +
        SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real
          ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
            SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ))
              (Real.pi - t)) :=
    MeasureTheory.measureReal_union_le _ _
  have harc : Real.arcsin (2 * w' / Real.cos δ) ≤ 8 * w' := by
    have hε : 0 < 2 * w' / Real.cos δ := div_pos (mul_pos (by norm_num) hw'0) hcos0
    have hε' : 2 * w' / Real.cos δ ≤ 1 / 2 := hws
    have h1 := m_arcsin_le (2 * w' / Real.cos δ) hε hε'
    have h2 : (2 * w' / Real.cos δ) ≤ 4 * w' := by
      have hcos1 : Real.cos (1 / 2) ≤ Real.cos δ :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hδ0]) (by linarith [Real.pi_gt_three])
          (by linarith)
      have hcos2 : (0.5:ℝ) ≤ Real.cos (1 / 2) := by
        have h3 : Real.cos (Real.pi / 3) ≤ Real.cos (1 / 2) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            (by linarith [Real.pi_gt_three])
        rw [Real.cos_pi_div_three] at h3
        linarith
      have hc : (0.5:ℝ) ≤ Real.cos δ := by linarith
      have h3 : 1 / Real.cos δ ≤ 2 := (div_le_iff₀ hcos0).mpr (by nlinarith only [hc])
      have h4 : 2 * w' / Real.cos δ = 2 * w' * (1 / Real.cos δ) := by
        rw [mul_div_assoc]
        ring
      rw [h4]
      nlinarith only [h3, hw'1]
    nlinarith only [h1, h2]
  have hcosb : Real.cos (Real.pi / 2 - δ) - Real.cos (Real.pi / 2 + δ) = 2 * Real.sin δ := by
    rw [Real.cos_pi_div_two_sub, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hb1 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_box_area
    (Real.pi / 2 - δ) (Real.pi / 2 + δ) (Real.arcsin (2 * w' / Real.cos δ)) (-t)
    (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_pos])
    ((Real.arcsin_nonneg).mpr (div_nonneg (mul_nonneg (by norm_num) hw'1) (le_of_lt hcos0))) (le_trans (Real.arcsin_le_pi_div_two _) (by linarith [Real.pi_pos]))
  have hb2 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_box_area
    (Real.pi / 2 - δ) (Real.pi / 2 + δ) (Real.arcsin (2 * w' / Real.cos δ)) (Real.pi - t)
    (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_pos])
    ((Real.arcsin_nonneg).mpr (div_nonneg (mul_nonneg (by norm_num) hw'1) (le_of_lt hcos0))) (le_trans (Real.arcsin_le_pi_div_two _) (by linarith [Real.pi_pos]))
  have hsnn : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by linarith [Real.pi_gt_three])
  have hsd : Real.sin δ ≤ δ := by
    have := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_sin_abs δ
    rw [abs_of_nonneg hsnn, abs_of_nonneg hδ0.le] at this
    exact this
  have hb1' : SphereLib.Slepian.regionArea
      ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ)) (-t))
      ≤ 4 * (8 * w') * δ := by
    rw [hb1, hcosb]
    nlinarith only [harc, hsnn, hsd, hw'1]
  have hb2' : SphereLib.Slepian.regionArea
      ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ))
          (Real.pi - t)) ≤ 4 * (8 * w') * δ := by
    rw [hb2, hcosb]
    nlinarith only [harc, hsnn, hsd, hw'1]
  have hfinal : SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real
      ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        (SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ)) (-t) ∪
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_az (Real.arcsin (2 * w' / Real.cos δ))
            (Real.pi - t)))
      ≤ 64 * (w + δ ^ 4) * δ := by
    rw [hunion]
    have hsum2 := hle2
    rw [← hM1, ← hM2] at hsum2
    have hsum := add_le_add hb1' hb2'
    nlinarith only [hsum2, hsum, hw'def, hw'1]
  have hgoal : SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real
      ({p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
          |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ∩
        (Set.uIcc (0:ℝ) Real.pi ×ˢ Set.uIcc 0 (2 * Real.pi)))
      ≤ 64 * w' * δ := by
    rw [hw'def]
    exact le_trans hle hfinal
  have hA' : SphereLib.Slepian.regionArea
      {p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
        |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ}
      = SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real
        ({p : ℝ × ℝ | |m_wall t (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
            |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ∩
          (Set.uIcc (0:ℝ) Real.pi ×ˢ Set.uIcc 0 (2 * Real.pi))) := Eq.trans hre hA
  exact hA.symm ▸ hgoal
theorem m_vec_cont : Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) :=
  SphereLib.Internal.Service.lean_service.SPHROT_whole.sphrot_cont_sphere

theorem m_region_eq (Q : ℝ × ℝ → Prop) (hQ : MeasurableSet {p : ℝ × ℝ | Q p}) :
    SphereLib.Slepian.regionArea {p : ℝ × ℝ | Q p}
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ({p : ℝ × ℝ | Q p}).indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ := by
  unfold SphereLib.Slepian.regionArea
  apply intervalIntegral.integral_congr
  intro θ hθ
  apply intervalIntegral.integral_congr
  intro φ hφ
  rfl

theorem m_transport (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) :
    SphereLib.Slepian.regionArea {p : ℝ × ℝ | Vᵀ *ᵥ (SphereLib.Slepian.toSphere p.1 p.2) ∈ E} =
      SphereLib.Slepian.regionArea {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E} := by
  have hVt : Vᵀ * V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      ((Matrix.mem_specialOrthogonalGroup_iff (A := V)).mp hV).1
  have hcont : Continuous (fun y : Fin 3 → ℝ => Vᵀ *ᵥ y) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  have hpre : MeasurableSet {y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E} := hE.preimage hcont.measurable
  let G : (Fin 3 → ℝ) → ℝ := ({y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E}).indicator (fun _ => (1:ℝ))
  have hGm : Measurable G := measurable_const.indicator hpre
  have hGb : ∃ B, ∀ x, |G x| ≤ B := by
    refine ⟨1, fun x => ?_⟩
    by_cases hx : Vᵀ *ᵥ x ∈ E
    · show |({y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E}).indicator (fun _ => (1:ℝ)) x| ≤ 1
      rw [Set.indicator_of_mem (s := {y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E}) (f := fun _ => (1:ℝ)) hx]
      norm_num
    · show |({y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E}).indicator (fun _ => (1:ℝ)) x| ≤ 1
      rw [Set.indicator_of_notMem (s := {y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E}) (f := fun _ => (1:ℝ)) hx]
      norm_num
  have hmain := SphereLib.Internal.Service.lean_service.SPHROT_whole.main V G hV hGm hGb
  have hkey1 : ∀ θ φ : ℝ, G (V *ᵥ SphereLib.Slepian.toSphere θ φ)
      = (E : Set (Fin 3 → ℝ)).indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ φ) := by
    intro θ φ
    show ({y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E}).indicator (fun _ => (1:ℝ)) (V *ᵥ SphereLib.Slepian.toSphere θ φ)
      = E.indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ φ)
    have h1 : Vᵀ *ᵥ (V *ᵥ SphereLib.Slepian.toSphere θ φ) = SphereLib.Slepian.toSphere θ φ := by
      rw [Matrix.mulVec_mulVec, hVt, Matrix.one_mulVec]
    by_cases h : SphereLib.Slepian.toSphere θ φ ∈ E
    · have hmem : V *ᵥ SphereLib.Slepian.toSphere θ φ ∈ {y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E} :=
        Set.mem_setOf.mpr (by rw [h1]; exact h)
      rw [Set.indicator_of_mem (s := {y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E}) (f := fun _ => (1:ℝ)) hmem,
        Set.indicator_of_mem (s := (E : Set (Fin 3 → ℝ))) (f := fun _ => (1:ℝ)) h]
    · have hmem : V *ᵥ SphereLib.Slepian.toSphere θ φ ∉ {y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E} := by
        intro hc
        have hc' : Vᵀ *ᵥ (V *ᵥ SphereLib.Slepian.toSphere θ φ) ∈ E := Set.mem_setOf.mp hc
        rw [h1] at hc'
        exact h hc'
      rw [Set.indicator_of_notMem (s := {y : Fin 3 → ℝ | Vᵀ *ᵥ y ∈ E}) (f := fun _ => (1:ℝ)) hmem,
        Set.indicator_of_notMem (s := (E : Set (Fin 3 → ℝ))) (f := fun _ => (1:ℝ)) h]
  have hkey2 : ∀ θ φ : ℝ, G (SphereLib.Slepian.toSphere θ φ)
      = ({p : ℝ × ℝ | Vᵀ *ᵥ (SphereLib.Slepian.toSphere p.1 p.2) ∈ E}).indicator
          (fun _ => (1:ℝ)) (θ, φ) := by
    intro θ φ
    rfl
  have hm1 : MeasurableSet {p : ℝ × ℝ | Vᵀ *ᵥ (SphereLib.Slepian.toSphere p.1 p.2) ∈ E} :=
    hE.preimage ((hcont.comp m_vec_cont).measurable)
  have hm2 : MeasurableSet {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E} :=
    hE.preimage m_vec_cont.measurable
  have hL := m_region_eq (fun p => Vᵀ *ᵥ (SphereLib.Slepian.toSphere p.1 p.2) ∈ E) hm1
  have hR := m_region_eq (fun p => SphereLib.Slepian.toSphere p.1 p.2 ∈ E) hm2
  rw [hL, hR]
  have step1 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ({p : ℝ × ℝ | Vᵀ *ᵥ (SphereLib.Slepian.toSphere p.1 p.2) ∈ E}).indicator
          (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    apply intervalIntegral.integral_congr
    intro φ hφ
    show ({p : ℝ × ℝ | Vᵀ *ᵥ (SphereLib.Slepian.toSphere p.1 p.2) ∈ E}).indicator
        (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ
      = G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ
    rw [hkey2]
  have step2 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ) := hmain.symm
  have step3 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          (E : Set (Fin 3 → ℝ)).indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ φ) *
            Real.sin θ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    apply intervalIntegral.integral_congr
    intro φ hφ
    show G (V *ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ
      = (E : Set (Fin 3 → ℝ)).indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ φ) *
        Real.sin θ
    rw [hkey1]
  have step4 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        (E : Set (Fin 3 → ℝ)).indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ φ) *
          Real.sin θ)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}).indicator
            (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    apply intervalIntegral.integral_congr
    intro φ hφ
    show (E : Set (Fin 3 → ℝ)).indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ φ) *
        Real.sin θ
      = ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}).indicator
          (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ
    rfl
  exact Eq.trans step1 (Eq.trans step2 (Eq.trans step3 step4))

theorem m_rot_union (δ : ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) :
    (p ∈ SphereLib.Slepian.rotCell δ 1 V ∪ SphereLib.Slepian.rotCell δ (-1) V) ↔
      m_ref δ (Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2) := by
  rw [Set.mem_union]
  show (Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2 ∈ SphereLib.Slepian.refCell δ 1 ∨
      Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2 ∈ SphereLib.Slepian.refCell δ (-1)) ↔ _
  rw [m_ref]
  rfl

theorem m_delta_sq {δ : ℝ} (hδ1 : δ ≤ 1 / 2) (hδ : 0 ≤ δ) : δ ^ 2 ≤ 1 / 4 := by
  have k1 : δ * δ ≤ (1 / 2) * δ := mul_le_mul_of_nonneg_right hδ1 hδ
  have k2 : (1 / 2) * δ ≤ (1 / 2) * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 (by norm_num)
  have k3 : δ ^ 2 = δ * δ := by ring
  rw [k3]
  linarith

theorem m_master (κ δ : ℝ) (V W1 W2 : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hW1 : ∀ i k : Fin 3, |W1 i k - (if i = k then 1 else 0)| ≤ κ * δ)
    (hW2 : ∀ i k : Fin 3, |W2 i k - (if i = k then 1 else 0)| ≤ κ * δ)
    (ho1 : W1ᵀ * W1 = 1) (ho2 : W2ᵀ * W2 = 1)
    (hf10 : |W1 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) (hf11 : |W1 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (hf12 : |W1 2 0| ≤ κ * δ ^ 2)
    (hf20 : |W2 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) (hf21 : |W2 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (hf22 : |W2 2 0| ≤ κ * δ ^ 2)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 2) (hκδ2 : κ * δ ^ 2 ≤ 1 / 1000) :
    SphereLib.Slepian.regionArea
        (symmDiff (SphereLib.Slepian.rotCell δ 1 V ∪ SphereLib.Slepian.rotCell δ (-1) V)
          {p : ℝ × ℝ | m_cell δ W1 W2 (Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2)}) ≤
      4000 * (1 + κ) * δ ^ 3 := by
  set w : ℝ := 30 * κ * δ ^ 2 with hwdef
  have hδ2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos0 : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ2⟩
  have hw0 : 0 ≤ w := by
    rw [hwdef]
    exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 30) hκ) (sq_nonneg δ)
  have hE : MeasurableSet {y : Fin 3 → ℝ | m_ref δ y} := by
    change MeasurableSet (SphereLib.Slepian.refCell δ 1 ∪ SphereLib.Slepian.refCell δ (-1))
    exact MeasurableSet.union
      (SphereLib.Internal.Service.lean_service.ROTCELLS_whole.rc_refCell_meas δ 1)
      (SphereLib.Internal.Service.lean_service.ROTCELLS_whole.rc_refCell_meas δ (-1))
  have hE2 : MeasurableSet {y : Fin 3 → ℝ | m_cell δ W1 W2 y} := by
    have htc1 : Continuous (fun y : Fin 3 → ℝ => (W1ᵀ *ᵥ y) 1) := by
      show Continuous (fun y : Fin 3 → ℝ => ∑ k : Fin 3, (W1ᵀ) 1 k * y k)
      exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
    have htc2 : Continuous (fun y : Fin 3 → ℝ => (W2ᵀ *ᵥ y) 1) := by
      show Continuous (fun y : Fin 3 → ℝ => ∑ k : Fin 3, (W2ᵀ) 1 k * y k)
      exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
    change MeasurableSet ({y : Fin 3 → ℝ | (0 ≤ (W1ᵀ *ᵥ y) 1 ∧ (W2ᵀ *ᵥ y) 1 < 0) ∨
        ((W1ᵀ *ᵥ y) 1 < 0 ∧ 0 ≤ (W2ᵀ *ᵥ y) 1)} ∩
      ({y : Fin 3 → ℝ | |Real.arcsin (y 2)| < δ} ∩ {y : Fin 3 → ℝ | Real.arccos (y 0) < 2 * δ}))
    have hg1 : MeasurableSet {y : Fin 3 → ℝ | 0 ≤ (W1ᵀ *ᵥ y) 1 ∧ (W2ᵀ *ᵥ y) 1 < 0} :=
      (measurableSet_le measurable_const htc1.measurable).inter
        (measurableSet_lt htc2.measurable measurable_const)
    have hg2 : MeasurableSet {y : Fin 3 → ℝ | (W1ᵀ *ᵥ y) 1 < 0 ∧ 0 ≤ (W2ᵀ *ᵥ y) 1} :=
      (measurableSet_lt htc1.measurable measurable_const).inter
        (measurableSet_le measurable_const htc2.measurable)
    have hg : MeasurableSet {y : Fin 3 → ℝ | (0 ≤ (W1ᵀ *ᵥ y) 1 ∧ (W2ᵀ *ᵥ y) 1 < 0) ∨
        ((W1ᵀ *ᵥ y) 1 < 0 ∧ 0 ≤ (W2ᵀ *ᵥ y) 1)} := by
      have heq : {y : Fin 3 → ℝ | (0 ≤ (W1ᵀ *ᵥ y) 1 ∧ (W2ᵀ *ᵥ y) 1 < 0) ∨
          ((W1ᵀ *ᵥ y) 1 < 0 ∧ 0 ≤ (W2ᵀ *ᵥ y) 1)}
          = ({y : Fin 3 → ℝ | 0 ≤ (W1ᵀ *ᵥ y) 1 ∧ (W2ᵀ *ᵥ y) 1 < 0} ∪
            {y : Fin 3 → ℝ | (W1ᵀ *ᵥ y) 1 < 0 ∧ 0 ≤ (W2ᵀ *ᵥ y) 1}) := by rfl
      rw [heq]
      exact MeasurableSet.union hg1 hg2
    refine MeasurableSet.inter hg (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_lt
        (continuous_abs.comp (Real.continuous_arcsin.comp (continuous_apply 2))).measurable
        measurable_const
    · exact measurableSet_lt
        (Real.continuous_arccos.comp (continuous_apply 0)).measurable measurable_const
  have hEm : MeasurableSet (symmDiff {y : Fin 3 → ℝ | m_ref δ y} {y : Fin 3 → ℝ | m_cell δ W1 W2 y}) :=
    hE.symmDiff hE2
  have hkey : symmDiff (SphereLib.Slepian.rotCell δ 1 V ∪ SphereLib.Slepian.rotCell δ (-1) V)
        {p : ℝ × ℝ | m_cell δ W1 W2 (Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2)}
      = {p : ℝ × ℝ | Vᵀ *ᵥ (SphereLib.Slepian.toSphere p.1 p.2) ∈
          symmDiff {y : Fin 3 → ℝ | m_ref δ y} {y : Fin 3 → ℝ | m_cell δ W1 W2 y}} := by
    ext p
    simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, m_rot_union]
    try tauto
  rw [hkey, m_transport V hV _ hEm]
  have hband : ∀ y : Fin 3 → ℝ, y ⬝ᵥ y = 1 →
      (m_ref δ y ∨ m_cell δ W1 W2 y) → |y 2| < Real.sin δ := by
    intro y hy h
    rcases h with h | h
    · rw [m_ref_iff δ y hδ hδ2] at h
      exact h.2.2
    · have h2 : |Real.arcsin (y 2)| < δ := h.2.1
      have hy2 : |y 2| ≤ 1 := by
        have := m_unit_sum y hy
        nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2)]
      exact (m_arcsin (y 2) δ hy2 hδ hδ2).mp h2
  have hsubset : {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
        symmDiff {y : Fin 3 → ℝ | m_ref δ y} {y : Fin 3 → ℝ | m_cell δ W1 W2 y}}
      ⊆ ({p : ℝ × ℝ | |m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
            |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ∪
          {p : ℝ × ℝ | |m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
            |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ∪
          {p : ℝ × ℝ | (SphereLib.Slepian.toSphere p.1 p.2) 2 = 0}) := by
    intro p hp
    simp only [Set.mem_symmDiff, Set.mem_setOf_eq] at hp
    have hy : (SphereLib.Slepian.toSphere p.1 p.2) ⬝ᵥ (SphereLib.Slepian.toSphere p.1 p.2) = 1 :=
      m_ts_unit p.1 p.2
    have hband' : |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ := by
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hband _ hy (Or.inl h1)
      · exact hband _ hy (Or.inr h1)
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : ¬ (m_ref δ (SphereLib.Slepian.toSphere p.1 p.2) ↔
          m_cell δ W1 W2 (SphereLib.Slepian.toSphere p.1 p.2)) := by
        intro hc
        exact h2 (hc.mp h1)
      rcases m_pointwise κ δ W1 W2 (SphereLib.Slepian.toSphere p.1 p.2) hW1 hW2 ho1 ho2
          hf10 hf11 hf12 hf20 hf21 hf22 hκ hδ hδ1 hκδ hκδ2 hy with hp1 | hp1 | hp1 | hp1
      · exact absurd hp1 hne
      · exact Or.inl (Or.inl ⟨by rwa [hwdef], hband'⟩)
      · exact Or.inl (Or.inr ⟨by rwa [hwdef], hband'⟩)
      · exact Or.inr hp1
    · have hne : ¬ (m_ref δ (SphereLib.Slepian.toSphere p.1 p.2) ↔
          m_cell δ W1 W2 (SphereLib.Slepian.toSphere p.1 p.2)) := by
        intro hc
        exact h2 (hc.mpr h1)
      rcases m_pointwise κ δ W1 W2 (SphereLib.Slepian.toSphere p.1 p.2) hW1 hW2 ho1 ho2
          hf10 hf11 hf12 hf20 hf21 hf22 hκ hδ hδ1 hκδ hκδ2 hy with hp1 | hp1 | hp1 | hp1
      · exact absurd hp1 hne
      · exact Or.inl (Or.inl ⟨by rwa [hwdef], hband'⟩)
      · exact Or.inl (Or.inr ⟨by rwa [hwdef], hband'⟩)
      · exact Or.inr hp1
  have hmA : MeasurableSet {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
      symmDiff {y : Fin 3 → ℝ | m_ref δ y} {y : Fin 3 → ℝ | m_cell δ W1 W2 y}} :=
    hEm.preimage m_vec_cont.measurable
  letI : MeasureTheory.IsFiniteMeasure SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu :=
    SphereLib.Internal.Service.lean_service.ROTCAP_whole.rc_ang_finite
  have hAA := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_area_measure _ hmA
  rw [hAA]
  have hmono := MeasureTheory.measureReal_mono (μ := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu)
    hsubset (MeasureTheory.measure_ne_top _ _)
  have hS1 : MeasurableSet {p : ℝ × ℝ | |m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
      |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} := by
    have hc : Continuous (fun p : ℝ × ℝ => m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)) := by
      have hlin : Continuous (fun y : Fin 3 → ℝ => m_wall (δ / 2) y) := by
        simp only [m_wall]
        exact (continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))
      exact hlin.comp m_vec_cont
    have hc2 : Continuous (fun p : ℝ × ℝ => (SphereLib.Slepian.toSphere p.1 p.2) 2) :=
      (continuous_apply 2).comp m_vec_cont
    have hA : MeasurableSet {p : ℝ × ℝ | |m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w} :=
      measurableSet_le (continuous_abs.comp hc).measurable measurable_const
    have hB : MeasurableSet {p : ℝ × ℝ | |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} :=
      measurableSet_lt (continuous_abs.comp hc2).measurable measurable_const
    have heq : {p : ℝ × ℝ | |m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
        |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} =
        {p : ℝ × ℝ | |m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w} ∩
        {p : ℝ × ℝ | |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} := by rfl
    rw [heq]
    exact MeasurableSet.inter hA hB
  have hS2 : MeasurableSet {p : ℝ × ℝ | |m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
      |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} := by
    have hc : Continuous (fun p : ℝ × ℝ => m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)) := by
      have hlin : Continuous (fun y : Fin 3 → ℝ => m_wall (-(δ / 2)) y) := by
        simp only [m_wall]
        exact (continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))
      exact hlin.comp m_vec_cont
    have hc2 : Continuous (fun p : ℝ × ℝ => (SphereLib.Slepian.toSphere p.1 p.2) 2) :=
      (continuous_apply 2).comp m_vec_cont
    have hA : MeasurableSet {p : ℝ × ℝ | |m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w} :=
      measurableSet_le (continuous_abs.comp hc).measurable measurable_const
    have hB : MeasurableSet {p : ℝ × ℝ | |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} :=
      measurableSet_lt (continuous_abs.comp hc2).measurable measurable_const
    have heq : {p : ℝ × ℝ | |m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
        |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} =
        {p : ℝ × ℝ | |m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w} ∩
        {p : ℝ × ℝ | |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} := by rfl
    rw [heq]
    exact MeasurableSet.inter hA hB
  have hS3 : MeasurableSet {p : ℝ × ℝ | (SphereLib.Slepian.toSphere p.1 p.2) 2 = 0} := by
    have hc2 : Continuous (fun p : ℝ × ℝ => (SphereLib.Slepian.toSphere p.1 p.2) 2) :=
      (continuous_apply 2).comp m_vec_cont
    exact (isClosed_eq hc2 continuous_const).measurableSet
  have hu1 : MeasurableSet ({p : ℝ × ℝ | |m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
      |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ∪
      {p : ℝ × ℝ | |m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
        |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ}) := hS1.union hS2
  have hu2 : MeasurableSet
      ({p : ℝ × ℝ | |m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
          |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ∪
        {p : ℝ × ℝ | |m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
          |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ∪
        {p : ℝ × ℝ | (SphereLib.Slepian.toSphere p.1 p.2) 2 = 0}) := hu1.union hS3
  have hA1 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_area_measure _
    (hS1.union hS2 |> fun h => h.union hS3)
  have hsl1 := m_slab_area δ (30 * κ * δ ^ 2) (δ / 2) hδ hδ1 (by nlinarith only [hκ, hδ])
  have hsl2 := m_slab_area δ (30 * κ * δ ^ 2) (-(δ / 2)) hδ hδ1 (by nlinarith only [hκ, hδ])
  have hws' : 2 * (30 * κ * δ ^ 2 + δ ^ 4) / Real.cos δ ≤ 1 / 2 := by
    have hcosδ : (0.5:ℝ) ≤ Real.cos δ := by
      have h1 : Real.cos (1 / 2) ≤ Real.cos δ :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hδ]) (by linarith [Real.pi_gt_three])
          (by linarith)
      have h2 : (0.5:ℝ) ≤ Real.cos (1 / 2) := by
        have h3 : Real.cos (Real.pi / 3) ≤ Real.cos (1 / 2) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            (by linarith [Real.pi_gt_three])
        rw [Real.cos_pi_div_three] at h3
        linarith
      linarith
    have hnum : 2 * (30 * κ * δ ^ 2 + δ ^ 4) ≤ 1 / 4 := by
      have hB : δ ^ 4 ≤ 1 / 16 := by
        have h2 : δ ^ 2 ≤ 1 / 4 := m_delta_sq hδ1 (le_of_lt hδ)
        have h3 : δ ^ 4 = (δ ^ 2) * (δ ^ 2) := by ring
        rw [h3]
        have h4 : (δ ^ 2) * (δ ^ 2) ≤ (1 / 4) * (δ ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        have h5 : (1 / 4) * (δ ^ 2) ≤ 1 / 16 :=
          le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 1 / 4)) (by norm_num)
        linarith
      have key : 2 * (30 * κ * δ ^ 2 + δ ^ 4) = 60 * (κ * δ ^ 2) + 2 * (δ ^ 4) := by ring
      rw [key]
      nlinarith only [hκδ2, hB]
    have hdiv : 2 * (30 * κ * δ ^ 2 + δ ^ 4) / Real.cos δ ≤ (1 / 4) / Real.cos δ :=
      div_le_div_of_nonneg_right hnum (le_of_lt hcos0)
    have hcmp : (1 / 4) / Real.cos δ ≤ 1 / 2 := (div_le_iff₀ hcos0).mpr (by nlinarith only [hcosδ])
    linarith
  have hsl1' : SphereLib.Slepian.regionArea
      {p : ℝ × ℝ | |m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
        |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ≤ 64 * (w + δ ^ 4) * δ := by
    rw [hwdef]
    exact hsl1 hws'
  have hsl2' : SphereLib.Slepian.regionArea
      {p : ℝ × ℝ | |m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
        |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} ≤ 64 * (w + δ ^ 4) * δ := by
    rw [hwdef]
    exact hsl2 hws'
  have hB1 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_area_measure _ hS1
  have hB2 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_area_measure _ hS2
  have hB3 := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_area_measure _ hS3
  have hBU := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_area_measure _ hu2
  set S1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |m_wall (δ / 2) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
      |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} with hS1d
  set S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |m_wall (-(δ / 2)) (SphereLib.Slepian.toSphere p.1 p.2)| ≤ w ∧
      |(SphereLib.Slepian.toSphere p.1 p.2) 2| < Real.sin δ} with hS2d
  set S3 : Set (ℝ × ℝ) := {p : ℝ × ℝ | (SphereLib.Slepian.toSphere p.1 p.2) 2 = 0} with hS3d
  have hz : SphereLib.Slepian.regionArea {p : ℝ × ℝ | (SphereLib.Slepian.toSphere p.1 p.2) 2 = 0} = 0 :=
    m_eq_zero
  have hs1' : SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S1 ≤ 64 * (w + δ ^ 4) * δ := by
    rw [hS1d, ← hB1]
    exact hsl1'
  have hs2' : SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S2 ≤ 64 * (w + δ ^ 4) * δ := by
    rw [hS2d, ← hB2]
    exact hsl2'
  have hs3' : SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S3 = 0 := by
    rw [hS3d, ← hB3]
    exact hz
  have hleU1 : SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real ((S1 ∪ S2) ∪ S3)
      ≤ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real (S1 ∪ S2) +
        SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S3 :=
    MeasureTheory.measureReal_union_le _ _
  have hleU2 : SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real (S1 ∪ S2)
      ≤ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S1 +
        SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S2 :=
    MeasureTheory.measureReal_union_le _ _
  have hsub2 : ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
        symmDiff {y : Fin 3 → ℝ | m_ref δ y} {y : Fin 3 → ℝ | m_cell δ W1 W2 y}})
      ⊆ ((S1 ∪ S2) ∪ S3) := hsubset
  have hmono2 := MeasureTheory.measureReal_mono (μ := SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu)
    hsub2 (MeasureTheory.measure_ne_top _ _)
  have hstep2 : (128:ℝ) * (30 * κ * δ ^ 2 + δ ^ 4) * δ ≤ 4000 * (1 + κ) * δ ^ 3 := by
    have h2 : δ ^ 2 ≤ 1 / 4 := m_delta_sq hδ1 (le_of_lt hδ)
    have key5 : δ ^ 5 = δ ^ 3 * δ ^ 2 := by ring
    have h5 : (128:ℝ) * δ ^ 5 ≤ 32 * δ ^ 3 := by
      rw [key5]
      have h3 : (δ ^ 3) * (δ ^ 2) ≤ (δ ^ 3) * (1 / 4) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (128:ℝ) * (δ ^ 3 * δ ^ 2) ≤ 128 * ((1 / 4) * δ ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith only [h3]) (by norm_num)
      have h6 : (128:ℝ) * ((1 / 4) * δ ^ 3) = 32 * δ ^ 3 := by ring
      linarith only [h4, h6]
    have keya : 128 * (30 * κ * δ ^ 2 + δ ^ 4) * δ = 3840 * κ * δ ^ 3 + 128 * δ ^ 5 := by ring
    rw [keya]
    have hco : (3840:ℝ) * κ * δ ^ 3 + 32 * δ ^ 3 ≤ 4000 * (1 + κ) * δ ^ 3 := by
      have hkey : (3840:ℝ) * κ + 32 ≤ 4000 + 4000 * κ := by nlinarith only [hκ]
      have ha : ((3840:ℝ) * κ + 32) * δ ^ 3 = 3840 * κ * δ ^ 3 + 32 * δ ^ 3 := by ring
      have hb : ((4000:ℝ) + 4000 * κ) * δ ^ 3 = 4000 * (1 + κ) * δ ^ 3 := by ring
      rw [← ha, ← hb]
      exact mul_le_mul_of_nonneg_right hkey (by positivity)
    have hall : (3840:ℝ) * κ * δ ^ 3 + 128 * δ ^ 5 ≤ 3840 * κ * δ ^ 3 + 32 * δ ^ 3 := by
      nlinarith only [h5]
    linarith only [hall, hco]
  calc SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real
        {p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
          symmDiff {y : Fin 3 → ℝ | m_ref δ y} {y : Fin 3 → ℝ | m_cell δ W1 W2 y}}
      ≤ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real ((S1 ∪ S2) ∪ S3) := hmono2
    _ ≤ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real (S1 ∪ S2) +
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S3 := hleU1
    _ ≤ SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S1 +
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S2 +
          SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_mu.real S3 := by
      linarith only [hleU2]
    _ ≤ 64 * (w + δ ^ 4) * δ + 64 * (w + δ ^ 4) * δ + 0 := by
      linarith only [hs1', hs2', hs3']
    _ = 128 * (30 * κ * δ ^ 2 + δ ^ 4) * δ := by rw [hwdef]; ring
    _ ≤ 4000 * (1 + κ) * δ ^ 3 := hstep2

theorem m_cell_swap (δ : ℝ) (W1 W2 : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    m_cell δ W1 W2 y ↔ m_cell δ W2 W1 y := by
  unfold m_cell
  constructor <;> intro h <;> rcases h with ⟨h1, h2, h3⟩
  · rcases h1 with h1 | h1
    · exact ⟨Or.inr ⟨h1.2, h1.1⟩, h2, h3⟩
    · exact ⟨Or.inl ⟨h1.2, h1.1⟩, h2, h3⟩
  · rcases h1 with h1 | h1
    · exact ⟨Or.inr ⟨h1.2, h1.1⟩, h2, h3⟩
    · exact ⟨Or.inl ⟨h1.2, h1.1⟩, h2, h3⟩

theorem m_master_apply (κ δ : ℝ) (V W1 W2 : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hW1 : ∀ i k : Fin 3, |W1 i k - (if i = k then 1 else 0)| ≤ κ * δ)
    (hW2 : ∀ i k : Fin 3, |W2 i k - (if i = k then 1 else 0)| ≤ κ * δ)
    (ho1 : W1ᵀ * W1 = 1) (ho2 : W2ᵀ * W2 = 1)
    (hf10 : |W1 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) (hf12 : |W1 2 0| ≤ κ * δ ^ 2)
    (hf20 : |W2 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) (hf22 : |W2 2 0| ≤ κ * δ ^ 2)
    (hpair : (|W1 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2 ∧ |W2 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2) ∨
      (|W1 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2 ∧ |W2 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2))
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 2) (hκδ2 : κ * δ ^ 2 ≤ 1 / 1000) :
    SphereLib.Slepian.regionArea
        (symmDiff (SphereLib.Slepian.rotCell δ 1 V ∪ SphereLib.Slepian.rotCell δ (-1) V)
          {p : ℝ × ℝ | m_cell δ W1 W2 (Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2)}) ≤
      4000 * (1 + κ) * δ ^ 3 := by
  rcases hpair with h | h
  · exact m_master κ δ V W1 W2 hV hW1 hW2 ho1 ho2 hf10 h.1 hf12 hf20 h.2 hf22
      hκ hδ hδ1 hκδ hκδ2
  · have h1 : |W2 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2 := hf20
    have h2 : |W2 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2 := h.2
    have h3 : |W2 2 0| ≤ κ * δ ^ 2 := hf22
    have h4 : |W1 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2 := hf10
    have h5 : |W1 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2 := h.1
    have h6 : |W1 2 0| ≤ κ * δ ^ 2 := hf12
    have hm := m_master κ δ V W2 W1 hV hW2 hW1 ho2 ho1 h1 h2 h3 h4 h5 h6
      hκ hδ hδ1 hκδ hκδ2
    have hswap : (symmDiff (SphereLib.Slepian.rotCell δ 1 V ∪ SphereLib.Slepian.rotCell δ (-1) V)
        {p : ℝ × ℝ | m_cell δ W1 W2 (Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2)})
        = (symmDiff (SphereLib.Slepian.rotCell δ 1 V ∪ SphereLib.Slepian.rotCell δ (-1) V)
          {p : ℝ × ℝ | m_cell δ W2 W1 (Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2)}) := by
      apply congrArg
      ext p
      simp only [Set.mem_setOf_eq]
      exact m_cell_swap δ W1 W2 _
    rw [hswap]
    exact hm

theorem m_ctcell_eq (δ : ℝ) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (g : ℝ → Fin 3 → ℝ) (s : ℝ) (k : ℕ) (V : Matrix (Fin 3) (Fin 3) ℝ)
    (W1 W2 : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V = U (g (s + k * δ + δ / 2)))
    (hcol : ∀ i : Fin 3, V i 0 = g (s + k * δ + δ / 2) i)
    (hVt : V * Vᵀ = 1)
    (hW1 : W1 = Vᵀ * U (g (s + k * δ)))
    (hW2 : W2 = Vᵀ * U (g (s + (k + 1) * δ))) :
    ctCell U g δ s k =
      {p : ℝ × ℝ | m_cell δ W1 W2 (Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2)} := by
  have hkey1 : ∀ x : Fin 3 → ℝ, ((U (g (s + k * δ)))ᵀ *ᵥ x) 1 = (W1ᵀ *ᵥ (Vᵀ *ᵥ x)) 1 := by
    intro x
    rw [hW1, Matrix.transpose_mul, Matrix.transpose_transpose]
    have e2 : ((U (g (s + k * δ)))ᵀ * V) *ᵥ (Vᵀ *ᵥ x)
        = (U (g (s + k * δ)))ᵀ *ᵥ ((V * Vᵀ) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e2, hVt, Matrix.one_mulVec]
  have hkey1' : ∀ x : Fin 3 → ℝ, ((U (g (s + (k + 1) * δ)))ᵀ *ᵥ x) 1 = (W2ᵀ *ᵥ (Vᵀ *ᵥ x)) 1 := by
    intro x
    rw [hW2, Matrix.transpose_mul, Matrix.transpose_transpose]
    have e2 : ((U (g (s + (k + 1) * δ)))ᵀ * V) *ᵥ (Vᵀ *ᵥ x)
        = (U (g (s + (k + 1) * δ)))ᵀ *ᵥ ((V * Vᵀ) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e2, hVt, Matrix.one_mulVec]
  have hkey2 : ∀ x : Fin 3 → ℝ, ((U (g (s + k * δ + δ / 2)))ᵀ *ᵥ x) 2 = (Vᵀ *ᵥ x) 2 := by
    intro x
    exact (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => (Mᵀ *ᵥ x) 2) hV).symm
  have hkey3 : ∀ x : Fin 3 → ℝ, (Vᵀ *ᵥ x) 0 = x ⬝ᵥ g (s + k * δ + δ / 2) := by
    intro x
    show (∑ m : Fin 3, (Vᵀ) 0 m * x m) = _
    simp only [Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hcol m, mul_comm]
  have hkey4 : ∀ x : Fin 3 → ℝ, c2gd x (g (s + k * δ + δ / 2))
      = Real.arccos ((Vᵀ *ᵥ x) 0) := by
    intro x
    rw [hkey3]
    rfl
  ext p
  simp only [Set.mem_setOf_eq]
  simp only [ctCell, ctBetween, ctSide, m_cell]
  simp only [hkey1, hkey1', hkey2, hkey4]
  rfl

theorem m_bd (z f : Fin 3 → ℝ) (hzz : z ⬝ᵥ z = 1) (hff : f ⬝ᵥ f = 1) :
    -1 ≤ z ⬝ᵥ f ∧ z ⬝ᵥ f ≤ 1 := by
  have hzz' : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hzz
  have hff' : f 0 * f 0 + f 1 * f 1 + f 2 * f 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hff
  have hkey : (z 0 - f 0) ^ 2 + (z 1 - f 1) ^ 2 + (z 2 - f 2) ^ 2 = 2 - 2 * (z ⬝ᵥ f) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [hzz', hff']
  have hkey2 : (z 0 + f 0) ^ 2 + (z 1 + f 1) ^ 2 + (z 2 + f 2) ^ 2 = 2 + 2 * (z ⬝ᵥ f) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [hzz', hff']
  exact ⟨by nlinarith only [hkey2, sq_nonneg (z 0 + f 0), sq_nonneg (z 1 + f 1), sq_nonneg (z 2 + f 2)],
    by nlinarith only [hkey, sq_nonneg (z 0 - f 0), sq_nonneg (z 1 - f 1), sq_nonneg (z 2 - f 2)]⟩

theorem m_v0 (V : Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → ℝ) :
    (Vᵀ *ᵥ f) 0 = (fun k => V k 0) ⬝ᵥ f := by
  show (∑ k : Fin 3, (Vᵀ) 0 k * f k) = _
  simp only [Matrix.transpose_apply]
  rfl

theorem m_psi_est (c δ κ : ℝ) (h1 : δ / 2 - κ * δ ^ 2 / 4 ≤ c) (h2 : c ≤ δ / 2) :
    |c - δ / 2| ≤ κ * δ ^ 2 / 4 := by
  rw [abs_le]
  constructor <;> linarith

theorem m_sin_est (c δ κ : ℝ) (h : |c - δ / 2| ≤ κ * δ ^ 2 / 4) :
    |Real.sin c - Real.sin (δ / 2)| ≤ κ * δ ^ 2 / 4 := by
  have := Real.abs_sin_sub_sin_le c (δ / 2)
  linarith

theorem m_cos_est (c δ κ : ℝ) (h : |c - δ / 2| ≤ κ * δ ^ 2 / 4) :
    |Real.cos c - Real.cos (δ / 2)| ≤ κ * δ ^ 2 / 4 := by
  have := Real.abs_cos_sub_cos_le c (δ / 2)
  linarith

theorem m_sq_est (s a b : ℝ) (hs : 0 ≤ s) (h : a ^ 2 = s ^ 2 - b ^ 2) :
    |a| ≤ s ∧ s - |b| ≤ |a| := by
  have hb0 : b ^ 2 ≤ s ^ 2 := by nlinarith only [h, sq_nonneg a]
  have hb' : |b| ≤ s := by have := sq_le_sq.mp hb0; rwa [abs_of_nonneg hs] at this
  have ha0 : a ^ 2 ≤ s ^ 2 := by nlinarith only [h, sq_nonneg b]
  have hA : |a| ≤ s := by have := sq_le_sq.mp ha0; rwa [abs_of_nonneg hs] at this
  have hbb : |b| * |b| ≤ s * |b| := mul_le_mul_of_nonneg_right hb' (abs_nonneg b)
  have h2 : (s - |b|) ^ 2 ≤ a ^ 2 := by nlinarith only [h, hbb, sq_abs b]
  have h3 : 0 ≤ s - |b| := by linarith
  have hB : s - |b| ≤ |a| := by
    have hh : |(s - |b|)| ≤ |a| := sq_le_sq.mp h2
    rwa [abs_of_nonneg h3] at hh
  exact ⟨hA, hB⟩

theorem m_ortho_col (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (m l : Fin 3) : (fun k => V k m) ⬝ᵥ (fun k => V k l) = if m = l then (1:ℝ) else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    ((Matrix.mem_specialOrthogonalGroup_iff (A := V)).mp hV).1) m) l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  simpa [dotProduct, Fin.sum_univ_three] using h

theorem m_unit_of_col (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (i : Fin 3) : (fun k => V k i) ⬝ᵥ (fun k => V k i) = 1 := by
  have h := m_ortho_col V hV i i
  rw [if_pos rfl] at h
  exact h

theorem m_col_norm (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (i : Fin 3) (m : Fin 3) : |V m i| ≤ 1 := by
  have h := m_unit_of_col V hV i
  have hsum : (∑ j : Fin 3, V j i * V j i) = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using h
  have hle : V m i * V m i ≤ 1 := by
    have := Finset.single_le_sum (f := fun j : Fin 3 => V j i * V j i)
      (fun j _ => mul_self_nonneg (V j i)) (Finset.mem_univ m)
    rwa [hsum] at this
  have hs : (V m i) ^ 2 ≤ 1 := by rw [sq]; exact hle
  have hs2 : (V m i) ^ 2 ≤ (1:ℝ) ^ 2 := by nlinarith only [hs]
  have hres : |V m i| ≤ |(1:ℝ)| := sq_le_sq.mp hs2
  rwa [abs_one] at hres

theorem m_W_master (κ δ : ℝ) (V F : Matrix (Fin 3) (Fin 3) ℝ) (z f : Fin 3 → ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hcolV : ∀ i : Fin 3, V i 0 = z i) (hcolF : ∀ i : Fin 3, F i 0 = f i)
    (hLip : ∀ i k : Fin 3, |V i k - F i k| ≤ κ * δ / 2)
    (hψ : δ / 2 - κ * δ ^ 2 / 4 ≤ c2gd z f) (hψ' : c2gd z f ≤ δ / 2)
    (heq : |∑ i : Fin 3, f i * V i 2| ≤ κ * (δ / 2) ^ 2)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 100) :
    (|(Vᵀ * F) 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) ∧ (|(Vᵀ * F) 2 0| ≤ κ * δ ^ 2) ∧
    ((0 ≤ (Vᵀ * F) 1 0 → |(Vᵀ * F) 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2) ∧
      ((Vᵀ * F) 1 0 < 0 → |(Vᵀ * F) 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2)) ∧
    (∀ i k : Fin 3, |(Vᵀ * F) i k - (if i = k then 1 else 0)| ≤ 2 * κ * δ) ∧
      (Vᵀ * F)ᵀ * (Vᵀ * F) = 1 := by
  have hVt : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    ((Matrix.mem_specialOrthogonalGroup_iff (A := V)).mp hV).1
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    ((Matrix.mem_specialOrthogonalGroup_iff (A := V)).mp hV).1
  have hFF : Fᵀ * F = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    ((Matrix.mem_specialOrthogonalGroup_iff (A := F)).mp hF).1
  have hzz : z ⬝ᵥ z = 1 := by
    have h := m_unit_of_col V hV 0
    simpa [hcolV] using h
  have hff : f ⬝ᵥ f = 1 := by
    have h := m_unit_of_col F hF 0
    simpa [hcolF] using h
  have hzz' : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hzz
  have hff' : f 0 * f 0 + f 1 * f 1 + f 2 * f 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hff
  have hW : ∀ i k : Fin 3, (Vᵀ * F) i k = ∑ m : Fin 3, V m i * F m k := by
    intro i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hW00 : (Vᵀ * F) 0 0 = z ⬝ᵥ f := by
    rw [hW]
    show (∑ m : Fin 3, V m 0 * F m 0) = _
    simp only [hcolV, hcolF, dotProduct, Fin.sum_univ_three]
    try (first | rfl | ring)
  have hW20 : (Vᵀ * F) 2 0 = ∑ i : Fin 3, f i * V i 2 := by
    rw [hW]
    show (∑ m : Fin 3, V m 2 * F m 0) = _
    simp only [hcolF]
    exact Finset.sum_congr rfl (fun m _ => (mul_comm _ _))
  have hW10 : (Vᵀ * F) 1 0 = (Vᵀ *ᵥ f) 1 := by
    rw [hW]
    show (∑ m : Fin 3, V m 1 * F m 0) = _
    simp only [Matrix.mulVec_apply, Matrix.transpose_apply, hcolF, dotProduct, Fin.sum_univ_three,
      hcolV]
    try (first | rfl | ring)
  have hnorm : (Vᵀ *ᵥ f) ⬝ᵥ (Vᵀ *ᵥ f) = 1 := by
    have hVt' : (Vᵀ)ᵀ * Vᵀ = 1 := by rwa [Matrix.transpose_transpose]
    have h1 := SphereLib.Internal.Service.lean_service.SPHROT_whole.sphrot_dot Vᵀ hVt' f
    have h2 : (Vᵀ *ᵥ f) ⬝ᵥ (Vᵀ *ᵥ f) = ∑ i : Fin 3, (Vᵀ *ᵥ f) i ^ 2 := by
      show (∑ i : Fin 3, (Vᵀ *ᵥ f) i * (Vᵀ *ᵥ f) i) = _
      exact Finset.sum_congr rfl (fun i _ => (sq ((Vᵀ *ᵥ f) i)).symm)
    have h3 : f ⬝ᵥ f = ∑ i : Fin 3, f i ^ 2 := by
      show (∑ i : Fin 3, f i * f i) = _
      exact Finset.sum_congr rfl (fun i _ => (sq (f i)).symm)
    rw [h2, h1, ← h3]
    exact hff
  have hsum : (Vᵀ *ᵥ f) 0 * (Vᵀ *ᵥ f) 0 + (Vᵀ *ᵥ f) 1 * (Vᵀ *ᵥ f) 1
      + (Vᵀ *ᵥ f) 2 * (Vᵀ *ᵥ f) 2 = 1 := by
    have := hnorm
    simpa [dotProduct, Fin.sum_univ_three] using this
  have hbd : -1 ≤ z ⬝ᵥ f ∧ z ⬝ᵥ f ≤ 1 := m_bd z f hzz hff
  have hcos : z ⬝ᵥ f = Real.cos (c2gd z f) :=
    (Real.cos_arccos hbd.1 hbd.2).symm
  have hV0 : (Vᵀ *ᵥ f) 0 = z ⬝ᵥ f := by
    rw [m_v0]
    show (fun k => V k 0) ⬝ᵥ f = z ⬝ᵥ f
    have hfun : (fun k : Fin 3 => V k 0) = z := funext hcolV
    rw [hfun]
  have hpsi : |c2gd z f - δ / 2| ≤ κ * δ ^ 2 / 4 := m_psi_est (c2gd z f) δ κ hψ hψ'
  have hsinψ : |Real.sin (c2gd z f) - Real.sin (δ / 2)| ≤ κ * δ ^ 2 / 4 :=
    m_sin_est (c2gd z f) δ κ hpsi
  have hsn : 0 ≤ Real.sin (c2gd z f) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ (Real.arccos_le_pi (z ⬝ᵥ f))
    exact Real.arccos_nonneg _
  have hV2 : (Vᵀ *ᵥ f) 2 = ∑ i : Fin 3, f i * V i 2 := by
    show (∑ k : Fin 3, (Vᵀ) 2 k * f k) = _
    simp only [Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hW20t : |(Vᵀ *ᵥ f) 2| ≤ κ * δ ^ 2 / 4 := by
    rw [hV2]
    have hkey : κ * (δ / 2) ^ 2 = κ * δ ^ 2 / 4 := by ring
    linarith only [heq, hkey]
  have hW20b : |(Vᵀ *ᵥ f) 2| ≤ κ * δ ^ 2 := by
    have hstep : κ * δ ^ 2 / 4 ≤ κ * δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by norm_num : (1 / 4 : ℝ) ≤ 2)
        (mul_nonneg hκ (sq_nonneg δ))
      linarith only [this]
    linarith only [hW20t, hstep]
  have hA' : (Vᵀ *ᵥ f) 1 ^ 2 = Real.sin (c2gd z f) ^ 2 - ((Vᵀ *ᵥ f) 2) ^ 2 := by
    rw [hV0, hcos] at hsum
    nlinarith only [hsum, Real.sin_sq_add_cos_sq (c2gd z f)]
  have hAB := m_sq_est (Real.sin (c2gd z f)) ((Vᵀ *ᵥ f) 1) ((Vᵀ *ᵥ f) 2) hsn hA'
  have hA : |(Vᵀ *ᵥ f) 1| ≤ Real.sin (c2gd z f) := hAB.1
  have hB : Real.sin (c2gd z f) - |(Vᵀ *ᵥ f) 2| ≤ |(Vᵀ *ᵥ f) 1| := hAB.2
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hW00, hcos]
    have h2 : |Real.cos (c2gd z f) - Real.cos (δ / 2)| ≤ |c2gd z f - δ / 2| :=
      Real.abs_cos_sub_cos_le (c2gd z f) (δ / 2)
    have h3 : |Real.cos (c2gd z f) - Real.cos (δ / 2)| = |Real.cos (δ / 2) - Real.cos (c2gd z f)| :=
      abs_sub_comm _ _
    rw [h3]
    nlinarith only [hpsi, h2, h3, mul_nonneg hκ (sq_nonneg δ)]
  · rw [hW20]
    have hstep : κ * (δ / 2) ^ 2 ≤ κ * δ ^ 2 := by
      have h4 : κ * (δ / 2) ^ 2 = (κ * δ ^ 2) * (1 / 4) := by ring
      rw [h4]
      nlinarith only [mul_nonneg hκ (sq_nonneg δ)]
    linarith only [heq, hstep]
  · intro hpos
    have hpos' : 0 ≤ (Vᵀ *ᵥ f) 1 := by rwa [hW10] at hpos
    rw [abs_of_nonneg hpos'] at hB hA
    have hs1 : -(κ * δ ^ 2 / 4) ≤ Real.sin (c2gd z f) - Real.sin (δ / 2) :=
      (abs_le.mp hsinψ).1
    have hs2 : Real.sin (c2gd z f) - Real.sin (δ / 2) ≤ κ * δ ^ 2 / 4 :=
      (abs_le.mp hsinψ).2
    have hC : Real.sin (c2gd z f) - (Vᵀ *ᵥ f) 1 ≤ κ * δ ^ 2 / 4 := by
      linarith only [hB, hW20t]
    have hD : κ * δ ^ 2 / 4 ≤ κ * δ ^ 2 / 2 := by
      have h6 : (0:ℝ) ≤ κ * δ ^ 2 := mul_nonneg hκ (sq_nonneg δ)
      linarith only [h6]
    have hkey : Real.sin (c2gd z f) - κ * δ ^ 2 / 2 ≤ (Vᵀ *ᵥ f) 1 := by
      linarith only [hC, hD]
    have hE : κ * δ ^ 2 / 2 ≤ κ * δ ^ 2 := by
      have h6 : (0:ℝ) ≤ κ * δ ^ 2 := mul_nonneg hκ (sq_nonneg δ)
      linarith only [h6]
    have hkey2 : Real.sin (δ / 2) - κ * δ ^ 2 ≤ (Vᵀ *ᵥ f) 1 := by
      linarith only [hkey, hs1, hE]
    rw [hW10, abs_le]
    constructor
    · linarith only [hkey2]
    · have hup : (Vᵀ *ᵥ f) 1 - Real.sin (δ / 2) ≤ κ * δ ^ 2 / 4 := by
        linarith only [hA, hs2]
      have hD : κ * δ ^ 2 / 4 ≤ κ * δ ^ 2 := by
        have h6 : (0:ℝ) ≤ κ * δ ^ 2 := mul_nonneg hκ (sq_nonneg δ)
        linarith only [h6]
      linarith only [hup, hD]
  · intro hneg
    have hneg' : (Vᵀ *ᵥ f) 1 < 0 := by rwa [hW10] at hneg
    rw [abs_of_neg hneg'] at hA
    have hB' : Real.sin (c2gd z f) - |(Vᵀ *ᵥ f) 2| ≤ -(Vᵀ *ᵥ f) 1 := by
      have hba : |(Vᵀ *ᵥ f) 1| = -((Vᵀ *ᵥ f) 1) := abs_of_neg hneg'
      linarith only [hB, hba]
    have hs1 : -(κ * δ ^ 2 / 4) ≤ Real.sin (c2gd z f) - Real.sin (δ / 2) :=
      (abs_le.mp hsinψ).1
    have hs2 : Real.sin (c2gd z f) - Real.sin (δ / 2) ≤ κ * δ ^ 2 / 4 :=
      (abs_le.mp hsinψ).2
    have hC : Real.sin (c2gd z f) + (Vᵀ *ᵥ f) 1 ≤ κ * δ ^ 2 / 4 := by
      linarith only [hB', hW20t]
    have hD : κ * δ ^ 2 / 4 ≤ κ * δ ^ 2 / 2 := by
      have h6 : (0:ℝ) ≤ κ * δ ^ 2 := mul_nonneg hκ (sq_nonneg δ)
      linarith only [h6]
    have hkey : Real.sin (c2gd z f) - κ * δ ^ 2 / 2 ≤ -(Vᵀ *ᵥ f) 1 := by
      linarith only [hC, hD]
    have hE : κ * δ ^ 2 / 2 ≤ κ * δ ^ 2 := by
      have h6 : (0:ℝ) ≤ κ * δ ^ 2 := mul_nonneg hκ (sq_nonneg δ)
      linarith only [h6]
    have hkey2 : Real.sin (δ / 2) - κ * δ ^ 2 ≤ -(Vᵀ *ᵥ f) 1 := by
      linarith only [hkey, hs1, hE]
    rw [hW10, abs_le]
    constructor
    · have hlo : -(κ * δ ^ 2 / 4) ≤ (Vᵀ *ᵥ f) 1 + Real.sin (δ / 2) := by
        linarith only [hA, hs2]
      have hD : κ * δ ^ 2 / 4 ≤ κ * δ ^ 2 := by
        have h6 : (0:ℝ) ≤ κ * δ ^ 2 := mul_nonneg hκ (sq_nonneg δ)
        linarith only [h6]
      linarith only [hlo, hD]
    · linarith only [hkey2]
  · intro i k
    have hWk : (Vᵀ * F) i k = ∑ m : Fin 3, V m i * F m k := hW i k
    have hd : (if i = k then (1:ℝ) else 0) = ∑ m : Fin 3, V m i * V m k := by
      have h := m_ortho_col V hV i k
      simpa [dotProduct, Fin.sum_univ_three] using h.symm
    rw [hWk, hd]
    have hsum3 : (∑ m : Fin 3, V m i * F m k) - (∑ m : Fin 3, V m i * V m k)
        = ∑ m : Fin 3, V m i * (F m k - V m k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    rw [hsum3]
    have hb : ∀ m : Fin 3, |V m i * (F m k - V m k)| ≤ κ * δ / 2 := by
      intro m
      rw [abs_mul]
      have h1 : |V m i| ≤ 1 := m_col_norm V hV i m
      have h2 : |F m k - V m k| ≤ κ * δ / 2 := by
        have := hLip m k
        rwa [abs_sub_comm] at this
      have h3 : |F m k - V m k| * |V m i| ≤ κ * δ / 2 := by
        have := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        rwa [mul_one] at this
      rwa [mul_comm] at h3
    have hsumle : |∑ m : Fin 3, V m i * (F m k - V m k)|
        ≤ ∑ m : Fin 3, |V m i * (F m k - V m k)| := Finset.abs_sum_le_sum_abs _ _
    have hthree : (∑ m : Fin 3, |V m i * (F m k - V m k)|) ≤ 3 * (κ * δ / 2) := by
      have hsumle2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun m _ => hb m)
      simp only [Fin.sum_univ_three] at hsumle2 ⊢
      linarith only [hsumle2]
    have hD : 3 * (κ * δ / 2) ≤ 2 * κ * δ := by
      have h6 : (0:ℝ) ≤ κ * δ := mul_nonneg hκ (le_of_lt hδ)
      linarith only [h6]
    linarith only [hsumle, hthree, hD]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have h1 : (Fᵀ * V) * (Vᵀ * F) = Fᵀ * ((V * Vᵀ) * F) := by
      rw [Matrix.mul_assoc]
      congr 1
      exact (Matrix.mul_assoc V Vᵀ F).symm
    rw [h1, hVV, Matrix.one_mul, hFF]


theorem m_bd2 (z f : Fin 3 → ℝ) (hzz : z ⬝ᵥ z = 1) (hff : f ⬝ᵥ f = 1) :
    -1 ≤ z ⬝ᵥ f ∧ z ⬝ᵥ f ≤ 1 := by
  have hzz' : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hzz
  have hff' : f 0 * f 0 + f 1 * f 1 + f 2 * f 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hff
  have hkey : (z 0 - f 0) ^ 2 + (z 1 - f 1) ^ 2 + (z 2 - f 2) ^ 2 = 2 - 2 * (z ⬝ᵥ f) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [hzz', hff']
  have hkey2 : (z 0 + f 0) ^ 2 + (z 1 + f 1) ^ 2 + (z 2 + f 2) ^ 2 = 2 + 2 * (z ⬝ᵥ f) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [hzz', hff']
  exact ⟨by nlinarith only [hkey2, sq_nonneg (z 0 + f 0), sq_nonneg (z 1 + f 1), sq_nonneg (z 2 + f 2)],
    by nlinarith only [hkey, sq_nonneg (z 0 - f 0), sq_nonneg (z 1 - f 1), sq_nonneg (z 2 - f 2)]⟩

theorem m_ctM_bound (L δ s : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : k < ctM L δ s) :
    (k : ℝ) + 1 ≤ (L - s) / δ := by
  have h1 : (k + 1 : ℕ) ≤ ctM L δ s := Nat.succ_le_of_lt hk
  have h2 : (k + 1 : ℕ) ≤ ⌊(L - s) / δ⌋₊ := by
    have e : ctM L δ s = ⌊(L - s) / δ⌋₊ := rfl
    rw [e] at h1
    exact h1
  have h3 := (Nat.le_floor_iff' (Nat.succ_ne_zero k)).mp h2
  have h4 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
  rwa [h4] at h3

theorem m_near2 (a b c t : ℝ) (h : |a - c| ≤ t) (h' : |b - c| ≤ t) : |a - b| ≤ 2 * t := by
  have h1 := abs_sub_le a c b
  have h2 : |c - b| = |b - c| := abs_sub_comm c b
  linarith

theorem m_col_eq (V F : Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → ℝ)
    (h : ∀ i : Fin 3, F i 0 = f i) (j : Fin 3) : (Vᵀ * F) j 0 = (Vᵀ *ᵥ f) j := by
  have h1 : (Vᵀ * F) j 0 = ∑ m : Fin 3, V m j * F m 0 := by
    show (∑ m : Fin 3, Vᵀ j m * F m 0) = _
    exact Finset.sum_congr rfl (fun m _ => rfl)
  have h2 : (Vᵀ *ᵥ f) j = ∑ m : Fin 3, V m j * f m := by
    show (∑ m : Fin 3, Vᵀ j m * f m) = _
    exact Finset.sum_congr rfl (fun m _ => rfl)
  rw [h1, h2]
  exact Finset.sum_congr rfl (fun m _ => by rw [h m])

theorem m_iso (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V * Vᵀ = 1) (c : Fin 3 → ℝ) :
    (Vᵀ *ᵥ c) ⬝ᵥ (Vᵀ *ᵥ c) = c ⬝ᵥ c := by
  have h := Matrix.dotProduct_transpose_mulVec (A := Vᵀ) (x := c) (y := Vᵀ *ᵥ c)
  have h2 : (Vᵀ)ᵀ *ᵥ (Vᵀ *ᵥ c) = c := by
    rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have h3 : (Vᵀ *ᵥ c) ⬝ᵥ (Vᵀ *ᵥ c) = c ⬝ᵥ (Vᵀ)ᵀ *ᵥ (Vᵀ *ᵥ c) := h.symm
  rw [h3, h2]

theorem m_cos_low (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    a ^ 2 / 8 ≤ 1 - Real.cos a := by
  have hx0 : 0 ≤ a / 2 := by linarith
  have hx1 : a / 2 ≤ 1 / 4 := by linarith
  have hsq : (a / 2) * (a / 2) ≤ (1 / 4) * (1 / 4) := mul_le_mul hx1 hx1 hx0 (by linarith)
  have h3 : (a / 2) ^ 3 = (a / 2) * ((a / 2) * (a / 2)) := by ring
  have h4 : (a / 2) ^ 3 ≤ (a / 2) * ((1 / 4) * (1 / 4)) := by
    rw [h3]
    exact mul_le_mul_of_nonneg_left hsq hx0
  have hcube : (a / 2) ^ 3 / 6 ≤ a / 2 / 2 := by nlinarith only [h4, hx0]
  have hsin : a / 2 / 2 ≤ Real.sin (a / 2) := by
    have h := Real.sin_ge_sub_cube hx0
    nlinarith only [h, hcube]
  have hsin0 : 0 ≤ Real.sin (a / 2) := by linarith
  have hsq2 : (a / 2 / 2) ^ 2 ≤ (Real.sin (a / 2)) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ a / 2 / 2), abs_of_nonneg hsin0]
      exact hsin)
  have hid : 1 - Real.cos a = 2 * (Real.sin (a / 2)) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub]
    rw [show (2:ℝ) * (a / 2) = a from by ring]
    ring
  have hfin : a ^ 2 / 8 = 2 * ((a / 2 / 2) ^ 2) := by ring
  rw [hid, hfin]
  exact mul_le_mul_of_nonneg_left hsq2 (by norm_num)

theorem m_opp_core (κ δ : ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) (f1 f2 : Fin 3 → ℝ)
    (hV : V * Vᵀ = 1) (hu1 : f1 ⬝ᵥ f1 = 1) (hu2 : f2 ⬝ᵥ f2 = 1)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 100)
    (hlow : δ - κ * δ ^ 2 ≤ c2gd f1 f2)
    (hd : ∀ j : Fin 3, |(Vᵀ *ᵥ f1) j - (Vᵀ *ᵥ f2) j| ≤ 2 * (κ * δ ^ 2)) : False := by
  have hsub : ∀ j : Fin 3, (Vᵀ *ᵥ (f1 - f2)) j = (Vᵀ *ᵥ f1) j - (Vᵀ *ᵥ f2) j := by
    intro j
    rw [Matrix.mulVec_sub]
    rfl
  have hsq : ∀ j : Fin 3, ((Vᵀ *ᵥ (f1 - f2)) j) ^ 2 ≤ (2 * (κ * δ ^ 2)) ^ 2 := by
    intro j
    have h1 := hd j
    rw [← hsub j] at h1
    have h2 : (0:ℝ) ≤ 2 * (κ * δ ^ 2) := by positivity
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg h2])
  have hsum3 : (∑ j : Fin 3, ((Vᵀ *ᵥ (f1 - f2)) j) ^ 2) ≤ 3 * (2 * (κ * δ ^ 2)) ^ 2 := by
    have h : (∑ j : Fin 3, ((Vᵀ *ᵥ (f1 - f2)) j) ^ 2) ≤ ∑ _j : Fin 3, (2 * (κ * δ ^ 2)) ^ 2 :=
      Finset.sum_le_sum (fun j _ => hsq j)
    simp only [Fin.sum_univ_three] at h ⊢
    linarith
  have hiso : (Vᵀ *ᵥ (f1 - f2)) ⬝ᵥ (Vᵀ *ᵥ (f1 - f2)) = (f1 - f2) ⬝ᵥ (f1 - f2) :=
    m_iso V hV (f1 - f2)
  have hdot : (Vᵀ *ᵥ (f1 - f2)) ⬝ᵥ (Vᵀ *ᵥ (f1 - f2)) = ∑ j : Fin 3, ((Vᵀ *ᵥ (f1 - f2)) j) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have hu1' : f1 0 * f1 0 + f1 1 * f1 1 + f1 2 * f1 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hu1
  have hu2' : f2 0 * f2 0 + f2 1 * f2 1 + f2 2 * f2 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hu2
  have hexp : (f1 - f2) ⬝ᵥ (f1 - f2) = 2 - 2 * (f1 ⬝ᵥ f2) := by
    simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three]
    nlinarith [hu1', hu2']
  have hkey : (f1 - f2) ⬝ᵥ (f1 - f2) ≤ 12 * κ ^ 2 * δ ^ 4 := by
    rw [← hiso, hdot]
    nlinarith only [hsum3]
  have hupper : 2 - 2 * (f1 ⬝ᵥ f2) ≤ 12 * κ ^ 2 * δ ^ 4 := by
    rw [← hexp]
    exact hkey
  have hbd : -1 ≤ f1 ⬝ᵥ f2 ∧ f1 ⬝ᵥ f2 ≤ 1 := m_bd2 f1 f2 hu1 hu2
  have hcos : f1 ⬝ᵥ f2 = Real.cos (c2gd f1 f2) := by
    show f1 ⬝ᵥ f2 = Real.cos (Real.arccos (f1 ⬝ᵥ f2))
    exact (Real.cos_arccos hbd.1 hbd.2).symm
  have hkd2 : 0 ≤ κ * δ ^ 2 := mul_nonneg hκ (sq_nonneg δ)
  have hpos : 0 ≤ δ - κ * δ ^ 2 := by
    have h1 : κ * δ ^ 2 ≤ δ / 100 := by
      have h2 : κ * δ * δ ≤ (1 / 100) * δ := mul_le_mul_of_nonneg_right hκδ (le_of_lt hδ)
      nlinarith only [h2]
    nlinarith only [h1, hδ]
  have hpos' : 0 < δ - κ * δ ^ 2 := by
    have h1 : κ * δ ^ 2 ≤ δ / 100 := by
      have h2 : κ * δ * δ ≤ (1 / 100) * δ := mul_le_mul_of_nonneg_right hκδ (le_of_lt hδ)
      nlinarith only [h2]
    nlinarith only [h1, hδ]
  have ha' : δ - κ * δ ^ 2 ≤ 1 / 2 := by nlinarith only [hδ1, hkd2]
  have hcos' : Real.cos (c2gd f1 f2) ≤ Real.cos (δ - κ * δ ^ 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hpos (Real.arccos_le_pi _) hlow
  have hfcos : f1 ⬝ᵥ f2 ≤ Real.cos (δ - κ * δ ^ 2) := by
    rw [hcos]
    exact hcos'
  have hone : 1 - Real.cos (δ - κ * δ ^ 2) ≤ 6 * κ ^ 2 * δ ^ 4 := by
    nlinarith only [hupper, hfcos]
  have hlow8 : (δ - κ * δ ^ 2) ^ 2 / 8 ≤ 1 - Real.cos (δ - κ * δ ^ 2) :=
    m_cos_low (δ - κ * δ ^ 2) hpos' ha'
  have h2b : (δ - κ * δ ^ 2) ^ 2 / 8 ≤ 6 * κ ^ 2 * δ ^ 4 := le_trans hlow8 hone
  have ha2 : δ / 2 ≤ δ - κ * δ ^ 2 := by
    have h1 : κ * δ * δ ≤ (1 / 100) * δ := mul_le_mul_of_nonneg_right hκδ (le_of_lt hδ)
    nlinarith only [h1, hδ]
  have hb2 : (δ / 2) ^ 2 ≤ (δ - κ * δ ^ 2) ^ 2 := by
    have h1 : 0 ≤ δ / 2 := by linarith
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg h1, abs_of_nonneg hpos])
  have hfin : δ ^ 2 / 32 ≤ 6 * κ ^ 2 * δ ^ 4 := by nlinarith only [h2b, hb2]
  have hκd2 : κ ^ 2 * δ ^ 2 ≤ 1 / 10000 := by
    have h1 : 0 ≤ κ * δ := mul_nonneg hκ (le_of_lt hδ)
    have h2 : (κ * δ) * (κ * δ) ≤ (1 / 100) * (1 / 100) :=
      mul_le_mul hκδ hκδ h1 (by norm_num)
    nlinarith only [h2]
  have h48 : 6 * κ ^ 2 * δ ^ 4 = 6 * (κ ^ 2 * δ ^ 2) * δ ^ 2 := by ring
  have h5 : 6 * (κ ^ 2 * δ ^ 2) * δ ^ 2 ≤ 6 * (1 / 10000) * δ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκd2 (by norm_num)) (sq_nonneg δ)
  have hfin2 : δ ^ 2 / 32 ≤ 6 * (1 / 10000) * δ ^ 2 := by nlinarith only [hfin, h48, h5]
  have hpos2 : 0 < δ ^ 2 := sq_pos_of_ne_zero (ne_of_gt hδ)
  nlinarith only [hfin2, hpos2]

theorem m_pair (κ δ : ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) (f1 f2 : Fin 3 → ℝ)
    (W1 W2 : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V * Vᵀ = 1) (hu1 : f1 ⬝ᵥ f1 = 1) (hu2 : f2 ⬝ᵥ f2 = 1)
    (h1eq : ∀ j : Fin 3, W1 j 0 = (Vᵀ *ᵥ f1) j) (h2eq : ∀ j : Fin 3, W2 j 0 = (Vᵀ *ᵥ f2) j)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 100)
    (hlow : δ - κ * δ ^ 2 ≤ c2gd f1 f2)
    (h01 : |W1 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) (h21 : |W1 2 0| ≤ κ * δ ^ 2)
    (h1a : 0 ≤ W1 1 0 → |W1 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (h1b : W1 1 0 < 0 → |W1 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (h02 : |W2 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) (h22 : |W2 2 0| ≤ κ * δ ^ 2)
    (h2a : 0 ≤ W2 1 0 → |W2 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2)
    (h2b : W2 1 0 < 0 → |W2 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2) :
    (|W1 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2 ∧ |W2 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2) ∨
      (|W1 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2 ∧ |W2 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2) := by
  have hdcore : ∀ (c : ℝ), (|W1 1 0 - c| ≤ κ * δ ^ 2) → (|W2 1 0 - c| ≤ κ * δ ^ 2) →
      ∀ j : Fin 3, |(Vᵀ *ᵥ f1) j - (Vᵀ *ᵥ f2) j| ≤ 2 * (κ * δ ^ 2) := by
    intro c hc1 hc2 j
    have e1 := h1eq j
    have e2 := h2eq j
    rw [← e1, ← e2]
    fin_cases j
    · exact m_near2 (W1 0 0) (W2 0 0) (Real.cos (δ / 2)) (κ * δ ^ 2) h01 h02
    · exact m_near2 (W1 1 0) (W2 1 0) c (κ * δ ^ 2) hc1 hc2
    · exact m_near2 (W1 2 0) (W2 2 0) 0 (κ * δ ^ 2) (by simpa using h21) (by simpa using h22)
  by_cases hs1 : 0 ≤ W1 1 0
  · by_cases hs2 : 0 ≤ W2 1 0
    · exact (m_opp_core κ δ V f1 f2 hV hu1 hu2 hκ hδ hδ1 hκδ hlow
        (hdcore (Real.sin (δ / 2)) (h1a hs1) (h2a hs2))).elim
    · exact Or.inl ⟨h1a hs1, h2b (lt_of_not_ge hs2)⟩
  · by_cases hs2 : 0 ≤ W2 1 0
    · exact Or.inr ⟨h1b (lt_of_not_ge hs1), h2a hs2⟩
    · have s1 : |W1 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2 := h1b (lt_of_not_ge hs1)
      have s2 : |W2 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2 := h2b (lt_of_not_ge hs2)
      have t1 : |W1 1 0 - -Real.sin (δ / 2)| ≤ κ * δ ^ 2 := by simpa using s1
      have t2 : |W2 1 0 - -Real.sin (δ / 2)| ≤ κ * δ ^ 2 := by simpa using s2
      exact (m_opp_core κ δ V f1 f2 hV hu1 hu2 hκ hδ hδ1 hκδ hlow
        (hdcore (-Real.sin (δ / 2)) t1 t2)).elim


theorem m_cd_symm (L t u : ℝ) : c2cd L t u = c2cd L u t := by
  show min |t - u| (L - |t - u|) = min |u - t| (L - |u - t|)
  rw [abs_sub_comm t u]

theorem m_gd_symm (x y : Fin 3 → ℝ) : c2gd x y = c2gd y x := by
  show Real.arccos (x ⬝ᵥ y) = Real.arccos (y ⬝ᵥ x)
  rw [dotProduct_comm]

theorem m_cd3 (L δ s : ℝ) (hδ : 0 < δ) (hL : 2 * δ ≤ L) (k : ℕ) :
    c2cd L (s + k * δ) (s + k * δ + δ / 2) = δ / 2 ∧
      c2cd L (s + (k + 1) * δ) (s + k * δ + δ / 2) = δ / 2 ∧
      c2cd L (s + k * δ) (s + (k + 1) * δ) = δ := by
  have h1 : |(s + k * δ) - (s + k * δ + δ / 2)| = δ / 2 := by
    have e : (s + k * δ) - (s + k * δ + δ / 2) = -(δ / 2) := by ring
    rw [e, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ δ / 2)]
  have h2 : |(s + (k + 1) * δ) - (s + k * δ + δ / 2)| = δ / 2 := by
    have e : (s + (k + 1) * δ) - (s + k * δ + δ / 2) = δ / 2 := by ring
    rw [e, abs_of_nonneg (by linarith : (0:ℝ) ≤ δ / 2)]
  have h3 : |(s + k * δ) - (s + (k + 1) * δ)| = δ := by
    have e : (s + k * δ) - (s + (k + 1) * δ) = -δ := by ring
    rw [e, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ δ)]
  refine ⟨?_, ?_, ?_⟩
  · show min |(s + k * δ) - (s + k * δ + δ / 2)| (L - |(s + k * δ) - (s + k * δ + δ / 2)|) = δ / 2
    rw [h1]
    exact min_eq_left (by linarith)
  · show min |(s + (k + 1) * δ) - (s + k * δ + δ / 2)| (L - |(s + (k + 1) * δ) - (s + k * δ + δ / 2)|) = δ / 2
    rw [h2]
    exact min_eq_left (by linarith)
  · show min |(s + k * δ) - (s + (k + 1) * δ)| (L - |(s + k * δ) - (s + (k + 1) * δ)|) = δ
    rw [h3]
    exact min_eq_left (by linarith)

theorem m_gd_est (κ r δ L : ℝ) (g : ℝ → Fin 3 → ℝ) (s : ℝ) (k : ℕ)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hL : 2 * δ ≤ L) (hr : δ ≤ r)
    (har : ∀ t u : ℝ, 0 ≤ t → t ≤ L → 0 ≤ u → u ≤ L →
      c2gd (g t) (g u) ≤ c2cd L t u ∧
        (c2cd L t u ≤ r → c2cd L t u ≤ c2gd (g t) (g u) + κ * c2cd L t u ^ 2))
    (ht1 : 0 ≤ s + k * δ) (ht1' : s + k * δ ≤ L) (ht2' : s + (k + 1) * δ ≤ L) :
    (δ / 2 - κ * δ ^ 2 / 4 ≤ c2gd (g (s + k * δ + δ / 2)) (g (s + k * δ)) ∧
      c2gd (g (s + k * δ + δ / 2)) (g (s + k * δ)) ≤ δ / 2) ∧
    (δ / 2 - κ * δ ^ 2 / 4 ≤ c2gd (g (s + k * δ + δ / 2)) (g (s + (k + 1) * δ)) ∧
      c2gd (g (s + k * δ + δ / 2)) (g (s + (k + 1) * δ)) ≤ δ / 2) ∧
    δ - κ * δ ^ 2 ≤ c2gd (g (s + k * δ)) (g (s + (k + 1) * δ)) := by
  have hcd := m_cd3 L δ s hδ hL k
  have hz0 : 0 ≤ s + k * δ + δ / 2 := by linarith
  have hz1 : s + k * δ + δ / 2 ≤ L := by linarith
  have ht2 : 0 ≤ s + (k + 1) * δ := by linarith
  have hδ2 : δ / 2 ≤ r := by linarith
  have hA := har (s + k * δ) (s + k * δ + δ / 2) ht1 ht1' hz0 hz1
  have hAcd : c2cd L (s + k * δ) (s + k * δ + δ / 2) = δ / 2 := hcd.1
  rw [hAcd] at hA
  have hgdA : c2gd (g (s + k * δ)) (g (s + k * δ + δ / 2)) ≤ δ / 2 := hA.1
  have hloA : δ / 2 - κ * δ ^ 2 / 4 ≤ c2gd (g (s + k * δ)) (g (s + k * δ + δ / 2)) := by
    have h := hA.2 (by linarith [hδ2])
    nlinarith only [h]
  have hB := har (s + (k + 1) * δ) (s + k * δ + δ / 2) ht2 ht2' hz0 hz1
  have hBcd : c2cd L (s + (k + 1) * δ) (s + k * δ + δ / 2) = δ / 2 := hcd.2.1
  rw [hBcd] at hB
  have hgdB : c2gd (g (s + (k + 1) * δ)) (g (s + k * δ + δ / 2)) ≤ δ / 2 := hB.1
  have hloB : δ / 2 - κ * δ ^ 2 / 4 ≤ c2gd (g (s + (k + 1) * δ)) (g (s + k * δ + δ / 2)) := by
    have h := hB.2 (by linarith [hδ2])
    nlinarith only [h]
  have hC := har (s + k * δ) (s + (k + 1) * δ) ht1 ht1' ht2 ht2'
  have hCcd : c2cd L (s + k * δ) (s + (k + 1) * δ) = δ := hcd.2.2
  have hloC : δ - κ * δ ^ 2 ≤ c2gd (g (s + k * δ)) (g (s + (k + 1) * δ)) := by
    rw [hCcd] at hC
    have h := hC.2 (by linarith [hr])
    nlinarith only [h]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hloC⟩
  · rw [m_gd_symm]
    exact hloA
  · rw [m_gd_symm]
    exact hgdA
  · rw [m_gd_symm]
    exact hloB
  · rw [m_gd_symm]
    exact hgdB

theorem m_weaken (κ δ a : ℝ) (hκ : 0 ≤ κ) (h : a ≤ κ * δ ^ 2) : a ≤ 2 * κ * δ ^ 2 := by
  have h2 : κ * δ ^ 2 ≤ 2 * κ * δ ^ 2 := by nlinarith [mul_nonneg hκ (sq_nonneg δ)]
  linarith

theorem m_foot (κ r δ : ℝ) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (Z : Set (Fin 3 → ℝ))
    (z f : Fin 3 → ℝ)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 100) (hr : δ / 2 ≤ r)
    (hSO : ∀ w ∈ Z, U w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hcol : ∀ w ∈ Z, ∀ i : Fin 3, U w i 0 = w i)
    (hfr : ∀ w ∈ Z, ∀ v ∈ Z, c2gd w v ≤ r →
        (∀ i kk : Fin 3, |U w i kk - U v i kk| ≤ κ * c2gd w v) ∧
          |∑ i, v i * U w i 2| ≤ κ * c2gd w v ^ 2)
    (hzz : z ∈ Z) (hff : f ∈ Z)
    (hψ : δ / 2 - κ * δ ^ 2 / 4 ≤ c2gd z f) (hψ' : c2gd z f ≤ δ / 2) :
    (|((U z)ᵀ * U f) 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) ∧
      (|((U z)ᵀ * U f) 2 0| ≤ κ * δ ^ 2) ∧
      ((0 ≤ ((U z)ᵀ * U f) 1 0 → |((U z)ᵀ * U f) 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2) ∧
        (((U z)ᵀ * U f) 1 0 < 0 → |((U z)ᵀ * U f) 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2)) ∧
      (∀ i kk : Fin 3, |((U z)ᵀ * U f) i kk - (if i = kk then (1:ℝ) else 0)| ≤ 2 * κ * δ) ∧
        ((U z)ᵀ * U f)ᵀ * ((U z)ᵀ * U f) = 1 := by
  have hgd : c2gd z f ≤ r := le_trans hψ' hr
  have hfrz := hfr z hzz f hff hgd
  have hLip : ∀ i kk : Fin 3, |U z i kk - U f i kk| ≤ κ * δ / 2 := by
    intro i kk
    have h1 := hfrz.1 i kk
    have h2 : κ * c2gd z f ≤ κ * δ / 2 := by
      have h3 := mul_le_mul_of_nonneg_left hψ' hκ
      nlinarith only [h3]
    linarith
  have heq : |∑ i : Fin 3, f i * (U z) i 2| ≤ κ * (δ / 2) ^ 2 := by
    have h1 := hfrz.2
    have h2 : κ * c2gd z f ^ 2 ≤ κ * (δ / 2) ^ 2 := by
      have h3 : c2gd z f * c2gd z f ≤ (δ / 2) * (δ / 2) :=
        mul_le_mul hψ' hψ' (Real.arccos_nonneg (z ⬝ᵥ f)) (by linarith)
      have h4 : κ * (c2gd z f * c2gd z f) ≤ κ * ((δ / 2) * (δ / 2)) :=
        mul_le_mul_of_nonneg_left h3 hκ
      nlinarith only [h4]
    linarith
  exact m_W_master κ δ (U z) (U f) z f (hSO z hzz) (hSO f hff) (hcol z hzz) (hcol f hff)
    hLip hψ hψ' heq hκ hδ hδ1 hκδ

theorem m_pair2 (κ δ : ℝ) (V F1 F2 : Matrix (Fin 3) (Fin 3) ℝ) (f1 f2 : Fin 3 → ℝ)
    (hV : V * Vᵀ = 1) (hu1 : f1 ⬝ᵥ f1 = 1) (hu2 : f2 ⬝ᵥ f2 = 1)
    (h1eq : ∀ j : Fin 3, (Vᵀ * F1) j 0 = (Vᵀ *ᵥ f1) j) (h2eq : ∀ j : Fin 3, (Vᵀ * F2) j 0 = (Vᵀ *ᵥ f2) j)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : κ * δ ≤ 1 / 100)
    (hlow : δ - κ * δ ^ 2 ≤ c2gd f1 f2)
    (g1 : (|((V)ᵀ * F1) 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) ∧
        (|((V)ᵀ * F1) 2 0| ≤ κ * δ ^ 2) ∧
        ((0 ≤ ((V)ᵀ * F1) 1 0 → |((V)ᵀ * F1) 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2) ∧
          (((V)ᵀ * F1) 1 0 < 0 → |((V)ᵀ * F1) 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2)))
    (g2 : (|((V)ᵀ * F2) 0 0 - Real.cos (δ / 2)| ≤ κ * δ ^ 2) ∧
        (|((V)ᵀ * F2) 2 0| ≤ κ * δ ^ 2) ∧
        ((0 ≤ ((V)ᵀ * F2) 1 0 → |((V)ᵀ * F2) 1 0 - Real.sin (δ / 2)| ≤ κ * δ ^ 2) ∧
          (((V)ᵀ * F2) 1 0 < 0 → |((V)ᵀ * F2) 1 0 + Real.sin (δ / 2)| ≤ κ * δ ^ 2))) :
    (|((V)ᵀ * F1) 1 0 - Real.sin (δ / 2)| ≤ 2 * κ * δ ^ 2 ∧
      |((V)ᵀ * F2) 1 0 + Real.sin (δ / 2)| ≤ 2 * κ * δ ^ 2) ∨
    (|((V)ᵀ * F1) 1 0 + Real.sin (δ / 2)| ≤ 2 * κ * δ ^ 2 ∧
      |((V)ᵀ * F2) 1 0 - Real.sin (δ / 2)| ≤ 2 * κ * δ ^ 2) := by
  have hp := m_pair κ δ V f1 f2 (Vᵀ * F1) (Vᵀ * F2) hV hu1 hu2 h1eq h2eq hκ hδ hδ1 hκδ hlow
    g1.1 g1.2.1 g1.2.2.1 g1.2.2.2 g2.1 g2.2.1 g2.2.2.1 g2.2.2.2
  rcases hp with h | h
  · exact Or.inl ⟨m_weaken κ δ _ hκ h.1, m_weaken κ δ _ hκ h.2⟩
  · exact Or.inr ⟨m_weaken κ δ _ hκ h.1, m_weaken κ δ _ hκ h.2⟩

theorem m_assemble (κ δ : ℝ) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Fin 3 → ℝ)
    (s : ℝ) (k : ℕ) (V F1 F2 : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V = U (g (s + k * δ + δ / 2))) (hcolV : ∀ i : Fin 3, V i 0 = g (s + k * δ + δ / 2) i)
    (hVV : V * Vᵀ = 1) (hVmem : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF1 : F1 = U (g (s + k * δ))) (hF2 : F2 = U (g (s + (k + 1) * δ)))
    (hW1 : ∀ i kk : Fin 3, |(Vᵀ * F1) i kk - (if i = kk then (1:ℝ) else 0)| ≤ 2 * κ * δ)
    (hW2 : ∀ i kk : Fin 3, |(Vᵀ * F2) i kk - (if i = kk then (1:ℝ) else 0)| ≤ 2 * κ * δ)
    (ho1 : (Vᵀ * F1)ᵀ * (Vᵀ * F1) = 1) (ho2 : (Vᵀ * F2)ᵀ * (Vᵀ * F2) = 1)
    (h01 : |(Vᵀ * F1) 0 0 - Real.cos (δ / 2)| ≤ 2 * κ * δ ^ 2)
    (h02 : |(Vᵀ * F1) 2 0| ≤ 2 * κ * δ ^ 2)
    (h03 : |(Vᵀ * F2) 0 0 - Real.cos (δ / 2)| ≤ 2 * κ * δ ^ 2)
    (h04 : |(Vᵀ * F2) 2 0| ≤ 2 * κ * δ ^ 2)
    (hpair : (|(Vᵀ * F1) 1 0 - Real.sin (δ / 2)| ≤ 2 * κ * δ ^ 2 ∧
        |(Vᵀ * F2) 1 0 + Real.sin (δ / 2)| ≤ 2 * κ * δ ^ 2) ∨
      (|(Vᵀ * F1) 1 0 + Real.sin (δ / 2)| ≤ 2 * κ * δ ^ 2 ∧
        |(Vᵀ * F2) 1 0 - Real.sin (δ / 2)| ≤ 2 * κ * δ ^ 2))
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκδ : 2 * κ * δ ≤ 1 / 2)
    (hκδ2 : 2 * κ * δ ^ 2 ≤ 1 / 1000) :
    SphereLib.Slepian.regionArea
        (symmDiff (SphereLib.Slepian.rotCell δ 1 V ∪ SphereLib.Slepian.rotCell δ (-1) V)
          (ctCell U g δ s k)) ≤ 4000 * (1 + 2 * κ) * δ ^ 3 := by
  have hct : ctCell U g δ s k =
      {p : ℝ × ℝ | m_cell δ (Vᵀ * F1) (Vᵀ * F2) (Vᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2)} :=
    m_ctcell_eq δ U g s k V (Vᵀ * F1) (Vᵀ * F2) hV hcolV hVV
      (by rw [hF1]) (by rw [hF2])
  rw [hct]
  exact m_master_apply (2 * κ) δ V (Vᵀ * F1) (Vᵀ * F2) hVmem hW1 hW2 ho1 ho2
    h01 h02 h03 h04 hpair (mul_nonneg (by norm_num) hκ) hδ hδ1 hκδ hκδ2

theorem m_cell_bound (κ r δ : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (Z : Set (Fin 3 → ℝ)) (s : Fin n → ℝ)
    (j : Fin n) (k : ℕ)
    (hκ : 0 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20) (hκδ : κ * δ ≤ 1 / 100) (hr : δ ≤ r)
    (h2δ : 2 * δ ≤ len j) (hs0 : 0 ≤ s j)
    (hSO : ∀ w ∈ Z, U w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hcol : ∀ w ∈ Z, ∀ i : Fin 3, U w i 0 = w i)
    (hfr : ∀ w ∈ Z, ∀ v ∈ Z, c2gd w v ≤ r →
        (∀ i kk : Fin 3, |U w i kk - U v i kk| ≤ κ * c2gd w v) ∧
          |∑ i, v i * U w i 2| ≤ κ * c2gd w v ^ 2)
    (hin : ∀ t : ℝ, 0 ≤ t → t ≤ len j → γ j t ∈ Z)
    (har : ∀ t u : ℝ, 0 ≤ t → t ≤ len j → 0 ≤ u → u ≤ len j →
        c2gd (γ j t) (γ j u) ≤ c2cd (len j) t u ∧
          (c2cd (len j) t u ≤ r → c2cd (len j) t u ≤ c2gd (γ j t) (γ j u) + κ * c2cd (len j) t u ^ 2))
    (hk : k < ctM (len j) δ (s j)) :
    SphereLib.Slepian.regionArea
        (symmDiff
          (SphereLib.Slepian.rotCell δ 1 (U (γ j (s j + k * δ + δ / 2))) ∪
            SphereLib.Slepian.rotCell δ (-1) (U (γ j (s j + k * δ + δ / 2))))
          (ctCell U (γ j) δ (s j) k)) ≤ 4000 * (1 + 2 * κ) * δ ^ 3 := by
  have hlt : (k : ℝ) + 1 ≤ (len j - s j) / δ := m_ctM_bound (len j) δ (s j) hδ0 k hk
  have hkδ : ((k : ℝ) + 1) * δ ≤ len j - s j := (le_div_iff₀ hδ0).mp hlt
  have hkn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hδ0)
  have ht1r : 0 ≤ s j + k * δ := by nlinarith [hs0, hkn]
  have ht1r' : s j + k * δ ≤ len j := by nlinarith [hkδ, le_of_lt hδ0]
  have ht2r' : s j + (k + 1) * δ ≤ len j := by nlinarith [hkδ]
  have hz0 : 0 ≤ s j + k * δ + δ / 2 := by nlinarith [ht1r, le_of_lt hδ0]
  have hz1 : s j + k * δ + δ / 2 ≤ len j := by nlinarith [ht2r', le_of_lt hδ0]
  have hzZ : γ j (s j + k * δ + δ / 2) ∈ Z := hin _ hz0 hz1
  have hf1Z : γ j (s j + k * δ) ∈ Z := hin _ ht1r ht1r'
  have hf2Z : γ j (s j + (k + 1) * δ) ∈ Z := hin _ (by nlinarith [ht1r, le_of_lt hδ0]) ht2r'
  have hgd := m_gd_est κ r δ (len j) (γ j) (s j) k hκ hδ0 h2δ hr har ht1r ht1r' ht2r'
  have hfoot1 := m_foot κ r δ U Z (γ j (s j + k * δ + δ / 2)) (γ j (s j + k * δ))
    hκ hδ0 (by linarith) hκδ (by linarith) hSO hcol hfr hzZ hf1Z hgd.1.1 hgd.1.2
  have hfoot2 := m_foot κ r δ U Z (γ j (s j + k * δ + δ / 2)) (γ j (s j + (k + 1) * δ))
    hκ hδ0 (by linarith) hκδ (by linarith) hSO hcol hfr hzZ hf2Z hgd.2.1.1 hgd.2.1.2
  have hu1 : γ j (s j + k * δ) ⬝ᵥ γ j (s j + k * δ) = 1 := by
    have h := m_unit_of_col (U (γ j (s j + k * δ))) (hSO _ hf1Z) (0 : Fin 3)
    have e : (fun i => U (γ j (s j + k * δ)) i 0) = γ j (s j + k * δ) := funext (hcol _ hf1Z)
    rw [e] at h
    exact h
  have hu2 : γ j (s j + (k + 1) * δ) ⬝ᵥ γ j (s j + (k + 1) * δ) = 1 := by
    have h := m_unit_of_col (U (γ j (s j + (k + 1) * δ))) (hSO _ hf2Z) (0 : Fin 3)
    have e : (fun i => U (γ j (s j + (k + 1) * δ)) i 0) = γ j (s j + (k + 1) * δ) :=
      funext (hcol _ hf2Z)
    rw [e] at h
    exact h
  have hAz : U (γ j (s j + k * δ + δ / 2)) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := hSO _ hzZ
  have hVV : U (γ j (s j + k * δ + δ / 2)) * (U (γ j (s j + k * δ + δ / 2)))ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      ((Matrix.mem_specialOrthogonalGroup_iff (A := U (γ j (s j + k * δ + δ / 2)))).mp hAz).1
  have hcolA : ∀ i : Fin 3, U (γ j (s j + k * δ + δ / 2)) i 0 = γ j (s j + k * δ + δ / 2) i :=
    hcol _ hzZ
  have hW1eq : ∀ i : Fin 3,
      ((U (γ j (s j + k * δ + δ / 2)))ᵀ * U (γ j (s j + k * δ))) i 0 =
        ((U (γ j (s j + k * δ + δ / 2)))ᵀ *ᵥ γ j (s j + k * δ)) i :=
    fun i => m_col_eq _ _ _ (hcol _ hf1Z) i
  have hW2eq : ∀ i : Fin 3,
      ((U (γ j (s j + k * δ + δ / 2)))ᵀ * U (γ j (s j + (k + 1) * δ))) i 0 =
        ((U (γ j (s j + k * δ + δ / 2)))ᵀ *ᵥ γ j (s j + (k + 1) * δ)) i :=
    fun i => m_col_eq _ _ _ (hcol _ hf2Z) i
  have hp := m_pair2 κ δ (U (γ j (s j + k * δ + δ / 2)))
      (U (γ j (s j + k * δ))) (U (γ j (s j + (k + 1) * δ)))
      (γ j (s j + k * δ)) (γ j (s j + (k + 1) * δ))
      hVV hu1 hu2 hW1eq hW2eq hκ hδ0 (by linarith) hκδ hgd.2.2
      ⟨hfoot1.1, hfoot1.2.1, hfoot1.2.2.1⟩ ⟨hfoot2.1, hfoot2.2.1, hfoot2.2.2.1⟩
  have hκδ2' : 2 * κ * δ ^ 2 ≤ 1 / 1000 := by
    have h1 : κ * δ * δ ≤ (1 / 100) * δ := mul_le_mul_of_nonneg_right hκδ (le_of_lt hδ0)
    nlinarith only [h1, hδ1]
  refine m_assemble κ δ U (γ j) (s j) k (U (γ j (s j + k * δ + δ / 2)))
    (U (γ j (s j + k * δ))) (U (γ j (s j + (k + 1) * δ)))
    rfl hcolA hVV hAz rfl rfl
    hfoot1.2.2.2.1 hfoot2.2.2.2.1 hfoot1.2.2.2.2 hfoot2.2.2.2.2
    (m_weaken κ δ _ hκ hfoot1.1) (m_weaken κ δ _ hκ hfoot1.2.1)
    (m_weaken κ δ _ hκ hfoot2.1) (m_weaken κ δ _ hκ hfoot2.2.1)
    hp hκ hδ0 (by linarith) (by nlinarith [hκδ]) hκδ2'

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
  MeasurableSet Ω → 0 ≤ κ → 0 < r → 0 < ρ → c2ArcSystem Z P κ r n γ len → c2FrameOK Z U κ r →
    c2MaskOK Ω Z U K ρ → c2Separates Ω Z →
    ∃ τ B : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ → ∀ s : Fin n → ℝ,
      ctShiftOK n γ len δ s → ctMaskOK U n γ len δ s B := by
  intro Ω Z P κ r K ρ n γ len U hΩ hκ0 hr hρ harc hframe hmask hsep
  rcases harc with ⟨hlen, hP, hloop, hin, hcover, harc2, hfar⟩
  rcases hframe with ⟨hSO, hcol, hfr⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 0, by norm_num, ?_⟩
    intro δ hδ0 hδt s hs j k hk
    exact absurd j.2 (Nat.not_lt_zero _)
  · have hne' : ((Finset.univ : Finset (Fin n)).image len).Nonempty :=
      ⟨len ⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_image_of_mem len (Finset.mem_univ _)⟩
    set Lmin : ℝ := ((Finset.univ : Finset (Fin n)).image len).min' hne' with hLmin
    have hLmin_pos : 0 < Lmin := by
      have hmem := Finset.min'_mem _ hne'
      rw [← hLmin] at hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
      rw [← ha]
      exact hlen a
    have hLmin_le : ∀ j : Fin n, Lmin ≤ len j := by
      intro j
      rw [hLmin]
      exact Finset.min'_le _ (len j) (Finset.mem_image_of_mem len (Finset.mem_univ j))
    have h1 : (0:ℝ) < 1 / (1000 * (1 + κ)) := div_pos (by norm_num) (by positivity)
    have h2 : 0 < Lmin / 2 := by linarith
    have h3 : (0:ℝ) < 1 / 20 := by norm_num
    refine ⟨min r (min (1 / 20) (min (Lmin / 2) (1 / (1000 * (1 + κ))))), 4000 * (1 + 2 * κ), ?_, ?_⟩
    · exact lt_min_iff.mpr ⟨hr, lt_min_iff.mpr ⟨h3, lt_min_iff.mpr ⟨h2, h1⟩⟩⟩
    · intro δ hδ0 hδt s hs
      have hA : δ < r := lt_of_lt_of_le hδt (min_le_left _ _)
      have hB : δ < 1 / 20 := lt_of_lt_of_le hδt (le_trans (min_le_right _ _) (min_le_left _ _))
      have hC : δ < Lmin / 2 := lt_of_lt_of_le hδt
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hD : δ < 1 / (1000 * (1 + κ)) := lt_of_lt_of_le hδt
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hκδ : κ * δ ≤ 1 / 100 := by
        have g1 : κ * δ ≤ κ / (1000 * (1 + κ)) := by
          have g2 := mul_le_mul_of_nonneg_left (le_of_lt hD) hκ0
          rwa [mul_one_div] at g2
        have g2 : κ / (1000 * (1 + κ)) ≤ 1 / 1000 := by
          have g2a : (0:ℝ) < 1 + κ := by linarith
          have g2b : κ / (1 + κ) ≤ 1 := (div_le_iff₀ g2a).mpr (by linarith)
          have g2c : (κ / (1 + κ)) / 1000 = κ / (1000 * (1 + κ)) := by
            rw [div_div, mul_comm (1 + κ) 1000]
          rw [← g2c]
          exact div_le_div_of_nonneg_right g2b (by norm_num)
        linarith
      intro j k hk
      have h2δ : 2 * δ ≤ len j := by
        have := hLmin_le j
        linarith
      exact m_cell_bound κ r δ n γ len U Z s j k hκ0 hδ0 (le_of_lt hB) hκδ (le_of_lt hA)
        h2δ (hs j).1 hSO hcol hfr (hin j) (harc2 j) hk



end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_mask
