import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.ArcSystemDefs
import SphereLib.Internal.Region.C2DomainCellCondition.PerimeterDefs
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.ArcSystemDefs
open SphereLib.Internal.Region.C2DomainCellCondition.PerimeterDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.LocalPerimeterDefs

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


end SphereLib.Internal.Region.C2DomainCellCondition.LocalPerimeterDefs
