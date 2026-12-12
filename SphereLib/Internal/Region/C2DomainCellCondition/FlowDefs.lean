import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.ArcSystemDefs
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.ArcSystemDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_flow -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.FlowDefs

noncomputable def c2T (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  c2Grad f x - (c2Grad f x ⬝ᵥ x) • x

noncomputable def c2X (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  crossProduct (c2Nrm f x) x


end SphereLib.Internal.Region.C2DomainCellCondition.FlowDefs
