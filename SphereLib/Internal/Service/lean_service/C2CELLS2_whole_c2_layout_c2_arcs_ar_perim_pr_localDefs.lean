import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs

/-- The standing hypotheses on `f`: `C²`, first and second derivatives bounded by `B` and `A` on unit vectors, and a
tangential derivative at least `l > 0` at every zero on the sphere. -/
def prHyp (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ 0 < l ∧
  (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
    |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) ∧
  (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)

/-- The local coarea statement at `z`: for weights supported within `η` of `z`, the smoothed perimeter integral
tends to the loop integral. -/
def prLocalAt (f : (Fin 3 → ℝ) → ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ) (z : Fin 3 → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ →
    (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0) →
    Filter.Tendsto (fun ε : ℝ => prI f χ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (prL n γ len χ))


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
