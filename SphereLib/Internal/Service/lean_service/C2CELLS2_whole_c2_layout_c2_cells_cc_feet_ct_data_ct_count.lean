import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_count of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_count

theorem ctM_point_bounds (L δ s : ℝ) (hδ : 0 < δ)
    (hs : 0 ≤ s ∧ s < δ ∧ s ≤ L) :
    L / δ - 2 < (ctM L δ s : ℝ) ∧ (ctM L δ s : ℝ) ≤ L / δ := by
  have hq0 : 0 ≤ (L - s) / δ := div_nonneg (sub_nonneg.mpr hs.2.2) hδ.le
  have hfloorlo := SphereLib.Slepian.CapPlungeLaw.floor_nat_lt_add_one ((L - s) / δ)
  have hfloorhi := SphereLib.Slepian.CapPlungeLaw.floor_nat_le ((L - s) / δ) hq0
  have hsdiv : s / δ < 1 := (div_lt_one hδ).2 hs.2.1
  have hqlo : L / δ - 1 < (L - s) / δ := by
    rw [sub_div]
    linarith
  have hqhi : (L - s) / δ ≤ L / δ :=
    div_le_div_of_nonneg_right (sub_le_self L hs.1) hδ.le
  constructor
  · change L / δ - 2 < (Nat.floor ((L - s) / δ) : ℝ)
    linarith
  · change (Nat.floor ((L - s) / δ) : ℝ) ≤ L / δ
    exact hfloorhi.trans hqhi

theorem main (n : ℕ) (len s : Fin n → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hs : ∀ j, 0 ≤ s j ∧ s j < δ ∧ s j ≤ len j) :
    |((∑ j, ctM (len j) δ (s j) : ℕ) : ℝ) - (∑ j, len j) / δ| ≤ 2 * n ∧
    ((∑ j, (ctM (len j) δ (s j) + 1) : ℕ) : ℝ) ≤ ((∑ j, len j) + n) / δ := by
  have hlow : ∀ j : Fin n, len j / δ - 2 < (ctM (len j) δ (s j) : ℝ) := by
    intro j
    exact (ctM_point_bounds (len j) δ (s j) hδ (hs j)).1
  have hhigh : ∀ j : Fin n, (ctM (len j) δ (s j) : ℝ) ≤ len j / δ := by
    intro j
    exact (ctM_point_bounds (len j) δ (s j) hδ (hs j)).2
  have hsumlow : (∑ j : Fin n, (len j / δ - 2)) ≤
      ((∑ j : Fin n, ctM (len j) δ (s j) : ℕ) : ℝ) := by
    calc
      (∑ j : Fin n, (len j / δ - 2)) ≤ ∑ j : Fin n, (ctM (len j) δ (s j) : ℝ) :=
        Finset.sum_le_sum (fun j _ => (hlow j).le)
      _ = ((∑ j : Fin n, ctM (len j) δ (s j) : ℕ) : ℝ) := by simp
  have hsumhigh : ((∑ j : Fin n, ctM (len j) δ (s j) : ℕ) : ℝ) ≤
      (∑ j : Fin n, len j / δ) := by
    calc
      ((∑ j : Fin n, ctM (len j) δ (s j) : ℕ) : ℝ) =
          ∑ j : Fin n, (ctM (len j) δ (s j) : ℝ) := by simp
      _ ≤ ∑ j : Fin n, len j / δ := Finset.sum_le_sum (fun j _ => hhigh j)
  have hsumlow' : (∑ j : Fin n, len j) / δ - 2 * n ≤
      ((∑ j : Fin n, ctM (len j) δ (s j) : ℕ) : ℝ) := by
    have hdiv : (∑ j : Fin n, len j / δ) = (∑ j : Fin n, len j) / δ := by
      rw [Finset.sum_div]
    have hconst : (∑ j : Fin n, (2 : ℝ)) = 2 * n := by
      calc
        (∑ j : Fin n, (2 : ℝ)) = (n : ℝ) * 2 := by simp
        _ = 2 * n := by ring
    have h := hsumlow
    rw [Finset.sum_sub_distrib, hdiv, hconst] at h
    linarith
  have hsumhigh' : ((∑ j : Fin n, ctM (len j) δ (s j) : ℕ) : ℝ) ≤
      (∑ j : Fin n, len j) / δ := by
    simpa [Finset.sum_div] using hsumhigh
  have hfirst : |((∑ j : Fin n, ctM (len j) δ (s j) : ℕ) : ℝ) -
      (∑ j : Fin n, len j) / δ| ≤ 2 * n := by
    rw [abs_le]
    constructor <;> linarith [hsumlow', hsumhigh']
  have hsumplus :
      ((∑ j : Fin n, (ctM (len j) δ (s j) + 1) : ℕ) : ℝ) =
        ((∑ j : Fin n, ctM (len j) δ (s j) : ℕ) : ℝ) + n := by
    simp [Nat.cast_sum, Finset.sum_add_distrib]
  have hn : (n : ℝ) ≤ (n : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hδ1)]
  constructor
  · simpa using hfirst
  · rw [hsumplus]
    calc
      ((∑ j : Fin n, ctM (len j) δ (s j) : ℕ) : ℝ) + n ≤
          (∑ j : Fin n, len j) / δ + n := by linarith [hsumhigh']
      _ ≤ (∑ j : Fin n, len j) / δ + (n : ℝ) / δ := by linarith [hn]
      _ = ((∑ j : Fin n, len j) + n) / δ := by rw [add_div]


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_count
