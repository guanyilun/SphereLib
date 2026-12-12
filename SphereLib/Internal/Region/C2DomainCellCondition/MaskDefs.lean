import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_mask -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.MaskDefs

/-- The length of the tangential gradient of `f` at `x`. -/
noncomputable def c2Gs (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((c2Grad f x - (c2Grad f x ⬝ᵥ x) • x) ⬝ᵥ (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x))


end SphereLib.Internal.Region.C2DomainCellCondition.MaskDefs
