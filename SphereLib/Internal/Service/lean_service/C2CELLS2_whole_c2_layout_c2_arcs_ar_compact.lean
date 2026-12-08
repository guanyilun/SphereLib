import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_compact of blueprint C2CELLS2_whole_c2_layout_c2_arcs -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact

-- C2CELLS2_whole_c2_layout_c2_arcs_ar_compact:
--   ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → IsCompact {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}
-- Strategy: the zero set of f on the unit sphere is a closed subset of the
-- compact closed box {x | ∀ i, x i ∈ [-1,1]}, hence compact.

lemma ar_dot_self_cont : Continuous (fun x : Fin 3 → ℝ => x ⬝ᵥ x) :=
  Continuous.dotProduct continuous_id continuous_id

lemma ar_dot_self_eq_sum (x : Fin 3 → ℝ) : x ⬝ᵥ x = ∑ j : Fin 3, x j * x j :=
  rfl

lemma ar_coord_abs_le_one {x : Fin 3 → ℝ} (h : x ⬝ᵥ x = 1) (i : Fin 3) : |x i| ≤ 1 := by
  have hle : x i * x i ≤ ∑ j : Fin 3, x j * x j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h1 : x i * x i ≤ 1 := by
    rw [← ar_dot_self_eq_sum x, h] at hle
    exact hle
  rw [abs_le_one_iff_mul_self_le_one]
  exact h1

lemma ar_mem_box {x : Fin 3 → ℝ} (h : x ⬝ᵥ x = 1) :
    x ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1) := by
  refine Set.mem_pi.mpr ?_
  intro i _
  have hi : |x i| ≤ 1 := ar_coord_abs_le_one h i
  exact Set.mem_Icc.mpr ⟨(abs_le.mp hi).1, (abs_le.mp hi).2⟩

lemma ar_box_compact : IsCompact (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

lemma ar_set_closed (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    IsClosed {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} :=
  IsClosed.inter
    (isClosed_eq ar_dot_self_cont (continuous_const : Continuous fun _ : Fin 3 → ℝ => (1:ℝ)))
    (isClosed_eq hf (continuous_const : Continuous fun _ : Fin 3 → ℝ => (0:ℝ)))

theorem main :
    ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f →
      IsCompact {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} := by
  intro f hf
  refine IsCompact.of_isClosed_subset ar_box_compact (ar_set_closed f hf) ?_
  intro x hx
  exact ar_mem_box hx.1


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact
